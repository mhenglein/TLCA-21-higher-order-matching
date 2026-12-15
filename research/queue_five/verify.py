"""Build the new queue modules from source, one thread, private output."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import os
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parents[1] / "formal"
QUEUE = HERE.parent / "undecidability"
NAMESPACE = "Matching.Adversary.Five"
CORE = {"propext", "Quot.sound", "Classical.choice"}
REVISION = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def inputs(target):
    paths, names = {}, []
    visiting = set()

    def add(module):
        if module == "Init" or module in paths:
            return
        require(module not in visiting, f"Cycle at {module}")
        visiting.add(module)
        options = [d / (module + ".lean") for d in (HERE, FORMAL, QUEUE)]
        found = [p for p in options if p.is_file()]
        require(len(found) == 1, f"Missing or ambiguous module {module}")
        file = found[0]
        code = re.sub(r"/-.*?-/", "", file.read_text(), flags=re.S)
        code = re.sub(r"--.*", "", code)
        require(not re.search(r"\b(sorry|admit|sorryAx|axiom|unsafe|native_decide|"
                              r"implemented_by|extern|opaque|partial|run_tac)\b", code),
                f"Unexpected declaration or tactic in {module}")
        for dep in re.findall(r"^import (\w+)\s*$", code, re.M):
            add(dep)
        if file.parent == HERE:
            require(re.findall(r"^namespace (\S+)", code, re.M) == [NAMESPACE], module)
            names.extend(NAMESPACE + "." + n for n in
                         re.findall(r"^theorem (\S+)", code, re.M))
        visiting.remove(module)
        paths[module] = (file, file.read_bytes())

    add(target)
    require(names and len(names) == len(set(names)), "Empty or duplicate theorem list")
    return paths, names


def main():
    parser = ArgumentParser()
    parser.add_argument("target", nargs="?", default="QFPair")
    parser.add_argument("--edit", action="store_true",
                        help="Fresh compilation and axiom checks only, skip kernel replay")
    args = parser.parse_args()
    require(re.fullmatch(r"QF[A-Za-z]+", args.target), "Use a queue-five module name")
    paths, names = inputs(args.target)
    with tempfile.TemporaryDirectory(dir=HERE) as d:
        cwd = Path(d)
        env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=d, TMPDIR=d)
        env.pop("LEAN_SYSROOT", None)

        def run(*command, folder=cwd):
            p = subprocess.run(command, cwd=folder, env=env, text=True,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            require(p.returncode == 0, p.stdout)
            return p.stdout.strip()

        binary = Path(run("lean", "--print-prefix", folder=FORMAL)) / "bin"
        lean = [binary / "lean", "-j1", "-DwarningAsError=true"]
        version = run(binary / "lean", "--version")
        require(REVISION in version and "version 4.33.1," in version, version)
        print(version, flush=True)
        digest = sha256()
        for key, (src, data) in paths.items():
            digest.update(key.encode() + b"\0" + sha256(data).digest())
            (cwd / src.name).write_bytes(data)
            log = run(*lean, "-o", key + ".olean", src.name)
            require(not log, log)
        print("modules", len(paths), "source digest", digest.hexdigest(), flush=True)
        (cwd / "Replay.lean").write_text("import " + args.target + "\n")
        require(not run(*lean, "-o", "Replay.olean", "Replay.lean"), "Replay compile log")
        (cwd / "Audit.lean").write_text(
            "import Replay\n" + "".join("#print axioms " + n + "\n" for n in names))
        audited, axioms = set(), set()
        for line in run(*lean, "Audit.lean").splitlines():
            match = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|"
                                 r"depends on axioms: \[([^\]]*)\])", line)
            require(match, line)
            name, used = match.groups()
            require(name not in audited, name)
            audited.add(name)
            if used:
                axioms.update(used.split(", "))
        require(audited == set(names) and axioms <= CORE, (set(names) ^ audited, axioms))
        print("local theorem audits", len(audited), sorted(axioms), flush=True)
        if not args.edit:
            log = run(binary / "leanchecker", "--fresh", "-v", "Replay")
            require(log == "replaying Replay with --fresh", log)
            print(log, flush=True)
        else:
            print("kernel replay SKIPPED", flush=True)
        require(all(p.read_bytes() == s for p, s in paths.values()), "Source changed")
        print(args.target, "PASS")


if __name__ == "__main__":
    main()
