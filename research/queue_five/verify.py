"""Build the new queue modules from source, one thread, private output."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import json
import os
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parents[1] / "formal"
QUEUE = HERE.parent / "undecidability"
NAMESPACE = "Matching.Adversary.Five"
CORE = {"propext", "Quot.sound", "Classical.choice"}
REVISION = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"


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
            theorem_lines = re.findall(r"^.*\b(?:theorem|lemma)\b.*$", code, re.M)
            for line in theorem_lines:
                match = re.match(r"^(?:@\[.*?\] )?(?:theorem|lemma) (\S+) ", line)
                require(match, f"Review theorem declaration in {module}: {line}")
                names.append(NAMESPACE + "." + match[1])
        visiting.remove(module)
        paths[module] = (file, file.read_bytes())

    add(target)
    if target == "QFControls":
        expected = {p.stem for p in HERE.glob("QF*.lean")}
        actual = {k for k, (p, _) in paths.items() if p.parent == HERE}
        require(actual == expected, f"Review module coverage: {actual ^ expected}")
    require(names and len(names) == len(set(names)), "Empty or duplicate theorem list")
    return paths, names


def check_examples(cwd, env, lean):
    folder = HERE.parents[1] / "experiments" / "queue_five"
    with (cwd / "recover.log").open("w+b") as stream:
        p = subprocess.run([*lean, "--run", folder / "Recover.lean"], cwd=cwd, env=env,
                           stdout=stream, stderr=subprocess.STDOUT)
        stream.seek(0)
        results = stream.read(3200).decode(errors="replace")
        require(p.returncode == 0 and results.count(" PASS") == 21, results)
        print(results, end="", flush=True)
    for case in ("empty", "immediate", "unreachable", "nonzero", "wrong", "pair"):
        path = cwd / (case + ".bits")
        with path.open("wb") as out:
            p = subprocess.run([*lean, "--run", folder / "Emit.lean", case],
                               cwd=cwd, env=env, stdout=out)
        if p.returncode:
            raise SystemExit(path.read_text()[:1600])
        subprocess.run([sys.executable, "-B", folder / "check_bits.py", path],
                       cwd=cwd, env=env, check=True)


def main():
    parser = ArgumentParser()
    parser.add_argument("target", nargs="?", default="QFControls")
    parser.add_argument("--edit", action="store_true",
                        help="Fresh compilation and axiom checks only, skip kernel replay")
    parser.add_argument("--examples", action="store_true",
                        help="Run the recovery controls and decode six public instances")
    args = parser.parse_args()
    require(not args.examples or (__debug__ and not os.environ.get("PYTHONOPTIMIZE")),
            "Do not disable Python assertions when checking the examples")
    require(not args.examples or args.target == "QFControls", "Examples need QFControls")
    require(re.fullmatch(r"QF[A-Za-z]+", args.target), "Use a queue-five module name")
    paths, names = inputs(args.target)
    with tempfile.TemporaryDirectory(dir=HERE) as d:
        cwd = Path(d)
        env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=d, TMPDIR=d)
        env.pop("LEAN_SYSROOT", None)

        def run(*command, folder=cwd):
            p = subprocess.run(command, cwd=folder, env=env, text=True,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            require(p.returncode == 0, p.stdout[:3500])
            return p.stdout.strip()

        binary = Path(run("lean", "--print-prefix", folder=FORMAL)) / "bin"
        lean = [binary / "lean", "-j1", "-DwarningAsError=true"]
        version = run(binary / "lean", "--version")
        require(REVISION in version and "version 4.36.0," in version, version)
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
        audited, axioms = {}, set()
        for line in run(*lean, "Audit.lean").splitlines():
            match = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|"
                                 r"depends on axioms: \[([^\]]*)\])", line)
            require(match, line)
            name, used = match.groups()
            require(name not in audited, name)
            audited[name] = sorted(used.split(", ")) if used else []
            axioms.update(audited[name])
        require(set(audited) == set(names) and axioms <= CORE, (set(names) ^ set(audited), axioms))
        expected = json.loads((HERE / "axioms.json").read_text())
        if args.target != "QFControls":
            expected = {n: expected[n] for n in names}
        drift = [n for n in sorted(expected.keys() | audited.keys())
                 if n not in expected or n not in audited or expected[n] != audited[n]]
        require(not drift, f"Review axiom changes for {drift}")
        print("exact local theorem audits", len(audited), sorted(axioms), flush=True)
        if not args.edit:
            log = run(binary / "leanchecker", "--fresh", "-v", "Replay")
            require(log == "replaying Replay with --fresh", log)
            print(log, flush=True)
        else:
            print("kernel replay SKIPPED", flush=True)
        if args.examples:
            check_examples(cwd, env, lean)
        require(inputs(args.target) == (paths, names), "Source changed")
        print(args.target, "PASS")


if __name__ == "__main__":
    main()
