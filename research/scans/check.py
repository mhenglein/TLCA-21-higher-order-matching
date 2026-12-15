#!/usr/bin/env python3
"""Check the single-equation reduction independently of the main Lean build."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PIN = "c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0"
ARCHIVE = "https://codeload.github.com/agent-tsukada/hom-lean/tar.gz/" + PIN
UPSTREAM = "a4fab24b3238a6d777e44f407b83247a0595a607baa7142dcf390007c9dad635"
ADAPTED = "074992defb1c58fea627c55d3080d15f5fc869de10643cafc02a928b7296439c"
VERSION = "4.36.0"
REVISION = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
TOOLCHAIN = "leanprover/lean4:v" + VERSION
TOP = ["ScanLimitEstimate"]
CORE = {"propext", "Quot.sound", "Classical.choice"}
REPORT = HERE / "verified.json"


def require(check, message):
    if not check:
        raise SystemExit(message)


def run(args, directory, env):
    proc = subprocess.run(args, cwd=directory, env=env, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    require(proc.returncode == 0, proc.stdout + "\nFailed at " + " ".join(map(str, args)))
    return proc.stdout


def digest(sources):
    rows = (f"{n} {sha256(sources[n]).hexdigest()}\n" for n in sorted(sources))
    return sha256("".join(rows).encode()).hexdigest()


def unpack(archive, folder):
    # Verify all source bytes before writing any of them. Ignore scripts, object
    # files and auxiliary material. The digest covers paths relative to the root.
    sources = {}
    with tarfile.open(archive, "r:gz") as src:
        for entry in src:
            if not entry.isfile() or not entry.name.endswith(".lean"):
                continue
            key = "/".join(entry.name.split("/")[1:])
            require(re.fullmatch(r"(?:\w+/)*\w+\.lean", key) and key not in sources,
                    "Unexpected archive path " + key)
            sources[key] = src.extractfile(entry).read()
    require(digest(sources) == UPSTREAM, "Upstream Lean sources differ from the audited snapshot")
    # Lean 4.36 parses the right operand of ▸ directly, without a null node.
    # Adapt the verified ASCII macro in the temporary copy only.
    notation = sources["AsciiNotation.lean"]
    old = b"mkNullNode #[e.raw]"
    require(notation.count(old) == 1, "Unexpected substIn notation")
    sources["AsciiNotation.lean"] = notation.replace(old, b"e.raw")
    # In atPos_eq only, avoid the new route through order and Classical.choice.
    alphabet = sources["Computability/Alphabet.lean"]
    theorem = b"theorem atPos_eq"
    require(alphabet.count(theorem) == 1, "Unexpected atPos_eq declaration")
    sources["Computability/Alphabet.lean"] = alphabet.replace(
        theorem, b"attribute [local instance high] instLawfulBEq in\n" + theorem)
    require(digest(sources) == ADAPTED, "Unexpected adapted source digest")
    for name, data in sources.items():
        path = folder / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)


def plan(external):
    # Import only the required local modules. In particular Reduction and Reentry
    # must come from hom-lean. Never combine the two projects' full search paths.
    projects = {"external": external, "formal": ROOT / "formal", "bridge": HERE}
    done = {}
    visiting = set()

    def visit(module, family):
        if module.split(".")[0] in ("Init", "Lean", "Std"):
            return
        rel = module.replace(".", "/") + ".lean"
        # ScanJoin also belongs to the core build on the research branch.
        # Normalize both placements to the same logical source in the audit.
        if family == "bridge" and not (HERE / rel).is_file() and module != "ScanJoin":
            family = "formal" if module in {"Search", "Whole", "TraceCutGroup", "TraceCutSuite", "Probes", "LimitTest"} else "external"
        src = projects[family]
        if module == "ScanJoin" and not (src / rel).is_file():
            src = projects["formal"]
        require(module not in visiting, "Cycle through " + module)
        if module in done:
            require(done[module][0] == family, "Conflicting origins for " + module)
            return
        visiting.add(module)
        path = src / rel
        text = path.read_text()
        for dep in re.findall(r"^import ([.\w]+)", text, re.M):
            visit(dep, family)
        visiting.remove(module)
        done[module] = (family, src, rel)

    for name in TOP:
        visit(name, "bridge")
    bridge = {name for name in done if done[name][0] == "bridge"}
    require(bridge == {p.stem for p in HERE.glob("*.lean")} | {"ScanJoin"}, "Unverified bridge sources")
    return done


def declarations(sources):
    names = []
    for module, data in sources.items():
        if not module.startswith("bridge/"):
            continue
        text = data.decode()
        require(not re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|opaque|partial|"
                              r"native_decide|implemented_by|extern|run_tac|run_cmd)\b",
                              re.sub(r"/-.*?-/", "", text, flags=re.S)), module)
        stack = []
        for line in text.splitlines():
            if line.startswith("namespace "):
                stack.append(line.split()[1])
            elif line.startswith("end "):
                require(stack.pop() == line.split()[1], module)
            elif line.startswith("theorem "):
                names.append(".".join(stack + [line.split()[1]]))
        require(not stack, "Unclosed namespace in " + module)
    require(names and len(set(names)) == len(names), "Invalid audit index")
    return sorted(names)

def source_files(order):
    return {f"{group}/{rel}": (root / rel).read_bytes()
            for group, root, rel in order.values()}


def audit(order, folder, env):
    sources = source_files(order)
    names = declarations(sources)
    review = folder / "Review.lean"
    review.write_text("".join("import " + name + "\n" for name in TOP)
                      + "".join("#print axioms " + name + "\n" for name in names))
    out = run(["lean", "-j1", "-M", "1600", "-DwarningAsError=true", review.name], folder, env)
    found = {}
    for name, ax in re.findall(r"'([^']+)' (?:does not depend on any axioms|"
                               r"depends on axioms: \[([^\]]*)\])", out):
        deps = sorted(x.strip() for x in ax.split(",") if x.strip())
        require(name not in found and set(deps) <= CORE, f"Unexpected dependencies {name}: {deps}")
        found[name] = deps
    require(set(names) == set(found), "Incomplete audit")
    print(f"Audited {len(names)} theorems", flush=True)
    return {
        "lean": run(["lean", "--version"], folder, env).strip().split(",")[0].split()[-1],
        "upstream": "https://github.com/agent-tsukada/hom-lean",
        "revision": PIN, "upstream_lean_sha256": UPSTREAM,
        "imported_sources_sha256": digest(sources),
        "modules": {group: [m for m, (g, _, _) in order.items() if g == group]
                    for group in ("external", "formal", "bridge")},
        "axioms": found,
    }


def replay(checker, module, obj, env):
    log = run([checker, "--fresh", "-v", module], obj, env).strip()
    require(log == f"replaying {module} with --fresh", log)
    print(log, flush=True)


def verify(args, directory):
    ext, obj = directory / "source", directory / "obj"
    obj.mkdir()
    archive = args.archive
    if archive is None:
        archive = directory / "upstream.tar.gz"
        subprocess.run(["curl", "-fLsS", "--retry", "2", ARCHIVE, "-o", archive], check=True)
    unpack(archive, ext)
    order = plan(ext)
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=str(obj),
               ELAN_TOOLCHAIN=TOOLCHAIN, TMPDIR=str(directory))
    version = run(["lean", "--version"], directory, env)
    require(f"version {VERSION}," in version and REVISION in version, version)
    print(version.strip(), flush=True)
    for i, (name, (family, src, rel)) in enumerate(order.items(), 1):
        dest = obj / Path(rel).with_suffix(".olean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        run(["lean", "-j1", "-M", "1250", "-DwarningAsError=true", "-o", dest, rel], src, env)
        if i % 25 == 0 or family == "bridge":
            print(f"Checked {i}/{len(order)} through {name}", flush=True)
    report = audit(order, directory, env)
    env["LEAN_SYSROOT"] = run(["lean", "--print-prefix"], directory, env).strip()
    checker = Path(env["LEAN_SYSROOT"]) / "bin/leanchecker"
    for module in TOP:
        replay(checker, module, obj, env)
    report["fresh_replay"] = TOP
    if args.record:
        REPORT.write_text(json.dumps(report, indent=2) + "\n")
    else:
        require(report == json.loads(REPORT.read_text()), "Report differs from verified.json")
    print("PASS")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, help="local hom-lean source tar.gz for offline replay")
    parser.add_argument("--record", action="store_true", help="update the verification record")
    work = ROOT / "work"
    work.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=work, prefix="scans-") as tmp:
        verify(parser.parse_args(), Path(tmp))
