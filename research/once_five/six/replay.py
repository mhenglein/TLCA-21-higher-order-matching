#!/usr/bin/env python3
"""Serial fresh build and optional second-kernel check of both order bounds."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import verify
import second_kernel

TOP = "SixChecks"
REQUIRED = {
    "Matching.OnceSix.solve_iff", "Matching.OnceSix.open_iff", "Matching.OnceSix.both_counts",
    "Matching.OnceSix.essential", "Matching.OnceSix.bounded", "Matching.OnceSix.one_tuple",
    "Matching.OnceSix.Tests.positive", "Matching.OnceSix.Tests.negative",
    "Matching.OnceSix.Tests.hidden", "Matching.OnceSix.Tests.orders",
    "Matching.OnceSix.Tests.verdicts", "Matching.OnceSix.Tests.spare_case",
}


def sources():
    paths = {}
    active = set()

    def add(name):
        if name == "Init" or name in paths:
            return
        if name in active:
            raise ValueError("cyclic import " + name)
        active.add(name)
        matches = [p for root in [HERE, HERE.parent, verify.FORMAL]
                   if (p := root / (name + ".lean")).is_file()]
        if len(matches) != 1:
            raise ValueError(f"ambiguous or missing module {name}: {matches}")
        path = matches[0]
        for dep in re.findall(r"^import (\w+)", path.read_text(), re.M):
            add(dep)
        paths[name] = path

    add(TOP)
    if not set(HERE.glob("*.lean")).union(verify.sources().values()).issubset(paths.values()):
        raise ValueError("unchecked module")
    return paths


def replay(tmp, args):
    obj = tmp / "obj"
    obj.mkdir()
    env = dict(os.environ, LEAN_PATH=str(obj), LEAN_NUM_THREADS="1", RAYON_NUM_THREADS="1",
               TMPDIR=str(tmp))
    env.pop("LEAN_SYSROOT", None)

    def run(cmd, cwd=obj):
        p = subprocess.run(cmd, cwd=cwd, env=env, text=True, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT)
        if p.returncode:
            raise SystemExit(f"{cmd} failed\n{p.stdout}")
        return p.stdout.strip()

    prefix = Path(run(["lean", "--print-prefix"], verify.FORMAL))
    env["LEAN_SYSROOT"] = str(prefix)
    lean = prefix / "bin/lean"
    version = run([lean, "--version"])
    if verify.COMMIT not in version or "version 4.33.1," not in version:
        raise ValueError(version)
    print(version, flush=True)
    paths = sources()
    initial = verify.digest(paths)
    names = verify.audit(paths)
    if not REQUIRED <= set(names):
        raise ValueError("Missing theorems " + str(REQUIRED - set(names)))
    print(f"{len(paths)} modules, source digest {initial}", flush=True)
    flags = [lean, "-j1", "-DwarningAsError=true"]
    for name, path in paths.items():
        run([*flags, "-o", obj / (name + ".olean"), path.name], path.parent)
    print("Lean elaboration PASS", flush=True)
    (obj / "Audit.lean").write_text(f"import {TOP}\n" +
                                   "".join(f"#print axioms {n}\n" for n in names))
    log = run([*flags, "Audit.lean"])
    entries = re.findall(r"'([^']+)' (?:does not depend on any axioms|"
                         r"depends on axioms: \[([^\]]*)\])", log)
    if sorted(n for n, _ in entries) != sorted(names):
        raise ValueError("incomplete audit")
    used = {x.strip() for _, ax in entries for x in ax.split(",") if x.strip()}
    if used != {"propext", "Classical.choice", "Quot.sound"}:
        raise ValueError(used)
    local = sum(n.startswith("Matching.OnceSix.") for n in names)
    print(f"{len(names)} theorem audits PASS, {local} in OnceSix, {sorted(used)}", flush=True)
    log = run([prefix / "bin/leanchecker", "--fresh", "-v", TOP])
    if log != f"replaying {TOP} with --fresh":
        raise ValueError(log)
    print(log, "PASS", flush=True)
    if args.checker:
        second_kernel.check_exported(tmp, obj, args.checker.resolve(), args.exporter,
                                     paths, TOP, names)
    else:
        print("Second kernel NOT RUN. Use --checker with a Lean 4.36.0 prefix.")
    if paths != sources() or initial != verify.digest(paths):
        raise ValueError("sources changed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checker", type=Path, help="Lean 4.36.0 prefix for export and Nanoda")
    parser.add_argument("--exporter", type=Path, help="offline pinned lean4export tar.gz")
    folder = HERE.parent / ".build"
    folder.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=folder, prefix="six-") as work:
        replay(Path(work), parser.parse_args())
