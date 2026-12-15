#!/usr/bin/env python3
"""Serial, fresh build of the scoped decision proof and its examples."""
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parents[1] / "formal"
COMMIT = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
ROOT = "OnceChecks"


def sources():
    paths = {}
    seen = set()

    def visit(name):
        if name == "Init" or name in paths:
            return
        if name in seen:
            raise ValueError("cyclic import " + name)
        seen.add(name)
        path = (HERE if name.startswith("Once") else FORMAL) / (name + ".lean")
        for dep in re.findall(r"^import (\w+)", path.read_text(), re.M):
            visit(dep)
        paths[name] = path

    visit(ROOT)
    if not set(HERE.glob("*.lean")).issubset(paths.values()):
        raise ValueError("unchecked local module")
    return paths


def digest(paths):
    data = "".join(f"{name} {hashlib.sha256(p.read_bytes()).hexdigest()}\n"
                   for name, p in sorted(paths.items()))
    return hashlib.sha256(data.encode()).hexdigest()


def audit(paths):
    # Use the same theorem indexing convention as scripts/check.py.
    names = []
    for path in paths.values():
        text = path.read_text()
        if re.search(r"\b(sorry|admit|sorryAx|axiom|unsafe|native_decide|implemented_by|"
                     r"extern|opaque|partial|run_tac|run_cmd)\b",
                     re.sub(r"/-.*?-/", "", text, flags=re.S)):
            raise ValueError("inspect declarations in " + str(path))
        stack = []
        for line in text.splitlines():
            if line.startswith("namespace "):
                stack.append(line.split()[1])
            elif line.startswith("end "):
                if stack.pop() != line.split()[1]:
                    raise ValueError(line)
            elif line.startswith("theorem "):
                names.append(".".join(stack + [line.split()[1]]))
        if stack:
            raise ValueError(path)
    if len(set(names)) != len(names) or "Matching.OnceFive.solve_iff" not in names:
        raise ValueError("unexpected theorem list")
    return names


def verify(build):
    env = dict(os.environ, LEAN_PATH=str(build), LEAN_NUM_THREADS="1", TMPDIR=str(build))

    def run(cmd, cwd=build):
        p = subprocess.run(cmd, cwd=cwd, env=env, text=True, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT)
        if p.returncode:
            raise SystemExit(f"{cmd} failed\n{p.stdout}")
        return p.stdout.strip()

    prefix = Path(run(["lean", "--print-prefix"], FORMAL))
    env["LEAN_SYSROOT"] = str(prefix)
    lean = prefix / "bin/lean"
    version = run([lean, "--version"])
    if COMMIT not in version or "version 4.36.0," not in version:
        raise ValueError(version)
    print(version, flush=True)
    paths = sources()
    initial = digest(paths)
    names = audit(paths)
    print(f"{len(paths)} modules, source digest {initial}", flush=True)
    flags = [lean, "-j1", "-DwarningAsError=true"]
    for name, path in paths.items():
        run([*flags, "-o", build / (name + ".olean"), path.name], path.parent)
    print("Lean elaboration PASS", flush=True)
    (build / "Audit.lean").write_text(f"import {ROOT}\n" +
                                     "".join(f"#print axioms {n}\n" for n in names))
    log = run([*flags, "Audit.lean"])
    entries = re.findall(r"'([^']+)' (?:does not depend on any axioms|"
                         r"depends on axioms: \[([^\]]*)\])", log)
    if sorted(n for n, _ in entries) != sorted(names):
        raise ValueError("incomplete audit")
    used = {x.strip() for _, ax in entries for x in ax.split(",") if x.strip()}
    if used - {"propext", "Classical.choice", "Quot.sound"}:
        raise ValueError(used)
    local = sum(n.startswith("Matching.OnceFive.") for n in names)
    print(f"{len(names)} theorem audits PASS, {local} local, {sorted(used)}", flush=True)
    replay = run([prefix / "bin/leanchecker", "--fresh", "-v", ROOT])
    if replay != f"replaying {ROOT} with --fresh":
        raise ValueError(replay)
    if paths != sources() or initial != digest(paths):
        raise ValueError("sources changed")
    print(replay, "PASS")


if __name__ == "__main__":
    folder = HERE / ".build"
    folder.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=folder, prefix="fresh-") as tmp:
        verify(Path(tmp))
