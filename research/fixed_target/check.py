#!/usr/bin/env python3
"""Build the fixed-target results in isolation, audit axioms and replay the kernel."""

import argparse
import importlib.util
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import lean_build

SPEC = importlib.util.spec_from_file_location("scans", HERE.parent / "scans" / "check.py")
scans = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(scans)
TOP = ["FixedSingle", "FixedObserveFinite", "FixedBranchMatch"]


def plan(external):
    # Reuse the audited resolution of upstream imports. The scan transfer and
    # the local library have overlapping module names, including Reduction.
    sources = scans.plan(external)
    order = {}
    visiting = set()

    def visit(name, local=False):
        if name.split(".")[0] in ("Init", "Lean", "Std"):
            return
        rel = name.replace(".", "/") + ".lean"
        if not local and name in sources:
            family, folder, rel = sources[name]
            if family == "bridge":
                family = "scans"
        elif name.startswith("Fixed"):
            family, folder = "fixed", HERE
        elif name.startswith("Adv"):
            family, folder = "queue", HERE.parent / "undecidability"
        else:
            family, folder = "formal", ROOT / "formal"
        entry = (family, folder, rel)
        if name in order:
            scans.require(order[name] == entry, "Conflicting origins for " + name)
            return
        scans.require(name not in visiting, "Import cycle at " + name)
        visiting.add(name)
        for dep in re.findall(r"^import ([.\w]+)", (folder / rel).read_text(), re.M):
            visit(dep, family in ("queue", "formal"))
        visiting.remove(name)
        order[name] = entry

    for name in TOP:
        visit(name)
    scans.require({k for k in order if order[k][0] == "fixed"} ==
                  {p.stem for p in HERE.glob("*.lean")}, "Unverified fixed-target files")
    return order


def verify(directory, args):
    archive = args.archive
    external, obj = directory / "src", directory / "obj"
    obj.mkdir()
    if archive is None:
        archive = directory / "upstream.tar.gz"
        subprocess.run(["curl", "-fsSL", "--retry", "2", scans.ARCHIVE, "-o", archive], check=True)
    scans.unpack(archive, external)
    order = plan(external)
    before = scans.digest(scans.source_files(order))
    env = dict(os.environ, LEAN_PATH=str(obj), ELAN_TOOLCHAIN=scans.TOOLCHAIN,
               TMPDIR=str(directory), LEAN_NUM_THREADS="2")
    run = scans.run
    version = run(["lean", "--version"], directory, env)
    scans.require("version 4.34.1," in version, version)
    print(version.strip(), flush=True)
    flags = {}
    for name, (family, _, _) in order.items():
        opts = ["-j2", "-M", "1450"]
        if family != "external":
            opts.append("-DwarningAsError=true")
        if family in ("formal", "queue"):
            opts.append("-Dlinter.deprecated=false")
        flags[name] = tuple(opts)
    paths = {name: src / rel for name, (_, src, rel) in order.items()}
    lean_build.compile_all(paths, obj, "lean", version, lambda cmd, cwd: run(cmd, cwd, env),
                           args, flags=flags, cache_group="fixed-target")

    # Audit every theorem here against the scan checker's core allowlist.
    # The checks include transitive dependencies in the imported proofs.
    audited = {k: ("bridge", root, rel) for k, (f, root, rel) in order.items() if f == "fixed"}
    scan_roots = scans.TOP
    try:
        scans.TOP = TOP
        scans.audit(audited, directory, env)
    finally:
        scans.TOP = scan_roots
    if not args.edit:
        # Import all roots together so the shared foundations are replayed once.
        replay = obj / "FixedReplay.lean"
        replay.write_text("".join(f"import {name}\n" for name in TOP))
        run(["lean", "-j2", "-DwarningAsError=true", "-o", "FixedReplay.olean", replay.name], obj, env)
        prefix = run(["lean", "--print-prefix"], directory, env).strip()
        env["LEAN_SYSROOT"] = prefix
        log = run([Path(prefix) / "bin/leanchecker", "--fresh", "-v", "FixedReplay"], obj, env).strip()
        scans.require(log == "replaying FixedReplay with --fresh", log)
        print(log, flush=True)
    scans.require(plan(external) == order and scans.digest(scans.source_files(order)) == before,
                  "Sources changed during verification")
    print("Imported source digest", before, flush=True)
    print("Edit check passed. Fresh replay skipped." if args.edit else "PASS")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, help="offline copy of the pinned hom-lean tar.gz")
    lean_build.options(parser)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="fixed-") as folder:
        verify(Path(folder).resolve(), args)
