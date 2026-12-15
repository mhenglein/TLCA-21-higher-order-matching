#!/usr/bin/env python3
"""Build the one-occurrence proof from source, export it, and check with Nanoda."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import verify

sys.path.insert(0, str(verify.HERE.parent / "scans"))
import check_export as export  # pinned upstream exporter and inventory reader
from check import CORE, require, run


def check_exported(tmp, obj, checker, archive, source_paths, top, roots):
    """Use the same serial build for axiom replay, export and kernel checks."""
    initial = verify.digest(source_paths)
    source = export.get_archive(archive, export.EXPORT_SRC, tmp / "export.tar.gz")
    tool = tmp / "exporter"
    export.exporter(source, tool)
    export.VERSION, export.REVISION = "4.33.1", verify.COMMIT
    env, compiler = export.toolchain(export.VERSION, export.REVISION, obj)
    env2 = dict(env, LEAN_SYSROOT=str(checker), ELAN_TOOLCHAIN="leanprover/lean4:v4.36.0",
                PATH=str(checker / "bin") + os.pathsep + os.environ["PATH"])
    binary = checker / "bin"
    info = run([binary / "lean", "--version"], obj, env2)
    require(export.CHECKER_REV in info and "version 4.36.0," in info, info)
    print(info.strip(), flush=True)
    print("Exporter", export.EXPORTER, flush=True)
    for name in ["leanchecker", "nanoda_bin"]:
        print(name, "SHA256", sha256((binary / name).read_bytes()).hexdigest(), flush=True)
    run([compiler / "lean", "-j1", "-o", obj / "Export.olean", "Export.lean"], tool, env)
    proof = tmp / "proof.ndjson"
    with proof.open("wb") as out:
        subprocess.run([compiler / "lean", "-j1", "--run", "Main.lean", top, "--", *roots],
                       cwd=tool, env=env, stdout=out, check=True)
    count = export.inventory(proof, roots, CORE)
    result = run([binary / "leanchecker", "--from-export", proof], obj, env2)
    print(result.strip(), flush=True)
    require("Lean default kernel accepts the solution" in result, "Lean rejection")
    policy = tmp / "nanoda.json"
    policy.write_text(json.dumps({
        "use_stdin": True, "permitted_axioms": sorted(CORE),
        "unpermitted_axiom_hard_error": True, "nat_extension": True,
        "string_extension": True, "pp_to_stdout": True, "print_success_message": True
    }))
    with proof.open("rb") as stream:
        proc = subprocess.run([binary / "nanoda_bin", policy], cwd=obj, env=env2, stdin=stream,
                              stdout=subprocess.PIPE, text=True, check=True)
    print(proc.stdout.strip(), flush=True)
    require(re.search(f"^Checked {count} declarations with no errors$", proc.stdout, re.M),
            "Nanoda acceptance missing")
    require(initial == verify.digest(source_paths), "Sources changed during export")
    print("Second kernel PASS", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checker", type=Path, required=True, help="Lean 4.36.0 prefix")
    parser.add_argument("--exporter", type=Path, help="offline pinned lean4export tar.gz")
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
        check_exported(tmp, obj, args.checker.resolve(), args.exporter,
                       paths, verify.ROOT, verify.audit(paths))
        require(paths == verify.sources() and initial == verify.digest(paths), "Sources changed")


if __name__ == "__main__":
    main()
