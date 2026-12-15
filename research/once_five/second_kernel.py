#!/usr/bin/env python3
"""Build the one-occurrence proof from source, export it, and check with Nanoda."""
import argparse
from pathlib import Path
import sys
import tempfile

import verify

sys.path.insert(0, str(verify.HERE.parent / "scans"))
import check_export as export
from check import CORE, require


def check_exported(obj, checker, source_paths, top, roots):
    """Use the same serial build for axiom replay, export and kernel checks."""
    initial = verify.digest(source_paths)
    env, binary = export.toolchain(obj, checker)
    export.check_export(obj, binary, env, [top], roots, CORE)
    require(initial == verify.digest(source_paths), "Sources changed during export")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checker", type=Path, required=True, help="Lean 4.36.0 prefix")
    args = parser.parse_args()
    folder = verify.HERE / ".build"
    folder.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=folder, prefix="kernel-") as work:
        tmp = Path(work)
        obj = tmp / "obj"
        obj.mkdir()
        paths = verify.sources()
        initial = verify.digest(paths)
        verify.verify(obj)
        check_exported(obj, args.checker.resolve(), paths, verify.ROOT, verify.audit(paths))
        require(paths == verify.sources() and initial == verify.digest(paths), "Sources changed")


if __name__ == "__main__":
    main()
