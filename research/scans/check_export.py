#!/usr/bin/env python3
"""Export the pinned Lean 4.36.0 proof for checking by Lean and Nanoda."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

import check
from check import VERSION, REVISION


def get_archive(path, url, dest):
    if path is not None:
        return path
    subprocess.run(["curl", "-fLsS", "--retry", "2", url, "-o", dest], check=True)
    return dest


def toolchain(obj, root=None):
    env = dict(os.environ, LEAN_PATH=str(obj), LEAN_NUM_THREADS="1", RAYON_NUM_THREADS="1",
               ELAN_TOOLCHAIN=check.TOOLCHAIN, TMPDIR=str(obj.parent))
    env.pop("LEAN_SYSROOT", None)
    if root is None:
        root = Path(check.run(["lean", "--print-prefix"], obj, env).strip())
    env.update(LEAN_SYSROOT=str(root), PATH=str(root / "bin") + os.pathsep + env["PATH"])
    info = check.run([root / "bin/lean", "--version"], obj, env)
    check.require(REVISION in info and f"version {VERSION}," in info, info)
    print(info.strip(), flush=True)
    return env, root / "bin"


def inventory(proof, expected, permitted):
    """Resolve each requested theorem name and count declarations, including mutual families."""
    names = {0: ""}
    missing = set(expected)
    axioms = set()
    count = 0
    digest = sha256()
    with proof.open("rb") as stream:
        header = next(stream)
        digest.update(header)
        meta = json.loads(header)["meta"]
        check.require(meta["lean"] == {"version": VERSION, "githash": REVISION}, meta)
        check.require(meta["format"]["version"] == "3.1.0", meta)
        for line in stream:
            digest.update(line)
            if not line.startswith((b'{"in":', b'{"axiom":', b'{"thm":', b'{"def":',
                                    b'{"quot":', b'{"opaque":', b'{"inductive":')):
                continue
            entry = json.loads(line)
            if "in" in entry:
                part = entry.get("str", entry.get("num"))
                prefix = names[part["pre"]]
                tail = part["str"] if "str" in part else str(part["i"])
                names[entry["in"]] = (prefix + "." if prefix else "") + tail
            elif "inductive" in entry:
                count += sum(len(entry["inductive"][k]) for k in ("types", "ctors", "recs"))
            else:
                count += 1
                if "axiom" in entry:
                    axioms.add(names[entry["axiom"]["name"]])
                elif "thm" in entry:
                    missing.discard(names[entry["thm"]["name"]])
    check.require(not missing, f"Missing theorems: {sorted(missing)}")
    check.require(axioms == permitted <= check.CORE, f"Unexpected axiom set: {sorted(axioms)}")
    print(f"Found {len(expected)} roots in {count} declarations, axioms {sorted(axioms)}", flush=True)
    print("Export SHA256", digest.hexdigest(), flush=True)
    return count


def check_export(obj, binary, env, top, names, permitted):
    """Export from the compiled objects and check the same bytes with both kernels."""
    tmp = obj.parent
    for name in ("leanexport", "leanchecker", "nanoda_bin"):
        print(name, "SHA256", sha256((binary / name).read_bytes()).hexdigest(), flush=True)
    proof = tmp / "proof.ndjson"
    with proof.open("wb") as out:
        subprocess.run([binary / "leanexport", *top, "--", *names], cwd=obj, env=env,
                       stdout=out, check=True)
    count = inventory(proof, names, permitted)
    result = check.run([binary / "leanchecker", "--from-export", proof], obj, env)
    print(result.strip(), flush=True)
    check.require("Lean default kernel accepts the solution" in result, "Lean rejection")
    policy = tmp / "nanoda.json"
    policy.write_text(json.dumps({
        "use_stdin": True,
        "permitted_axioms": sorted(check.CORE),
        "unpermitted_axiom_hard_error": True,
        "nat_extension": True,
        "string_extension": True,
        "pp_to_stdout": True,
        "print_success_message": True
    }))
    with proof.open("rb") as stream:
        proc = subprocess.run([binary / "nanoda_bin", policy], cwd=obj, env=env,
                              stdin=stream, stdout=subprocess.PIPE, text=True, check=True)
    print(proc.stdout.strip(), flush=True)
    check.require(re.search(f"^Checked {count} declarations with no errors$", proc.stdout, re.M),
                  "Nanoda acceptance missing")
    print("Second kernel PASS", flush=True)


def verify(args, tmp, extend=None):
    archive = get_archive(args.archive, check.ARCHIVE, tmp / "upstream.tar.gz")
    external, obj = tmp / "source", tmp / "obj"
    check.unpack(archive, external)
    obj.mkdir()
    order = check.plan(external)
    sources = check.source_files(order)
    names = check.declarations(sources)
    report = json.loads(check.REPORT.read_text())
    check.require(check.digest(sources) == report["imported_sources_sha256"], "Wrong sources")
    check.require(names == sorted(report["axioms"]), "Theorem list differs from verified.json")
    top = check.TOP
    if extend is not None:
        order, top, names = extend(order, tmp)
    selected = check.source_files(order)
    env, binary = toolchain(obj)
    for i, (name, (family, folder, rel)) in enumerate(order.items(), 1):
        dest = obj / Path(rel).with_suffix(".olean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        check.run([binary / "lean", "-j1", "-M", "1250", "-DwarningAsError=true", "-o", dest, rel], folder, env)
        if i % 25 == 0 or i == len(order):
            print(f"Checked {i}/{len(order)} through {name}", flush=True)
    check_export(obj, binary, env, top, names, set().union(*report["axioms"].values()))
    check.require(check.source_files(order) == selected, "Sources changed")
    check.require(check.source_files(check.plan(external)) == sources, "Scan import list changed")
    print("PASS")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, help="local hom-lean source tar.gz for offline replay")
    work = check.ROOT / "work"
    work.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=work, prefix="scans-export-") as tmp:
        verify(parser.parse_args(), Path(tmp))
