#!/usr/bin/env python3
"""Export the pinned Lean 4.34.1 proof for checking by Lean and Nanoda."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import tarfile
import tempfile

import check

VERSION = "4.34.1"
REVISION = "5045d0056413266e57c625dcd7c365b10e377c52"
CHECKER_REV = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
EXPORTER = "076e8e57707e813375e8f9da8bf989799ace9680"
EXPORT_SRC = "https://codeload.github.com/leanprover/lean4export/tar.gz/" + EXPORTER
EXPORT_FILES = {
    "Export.lean": "6e9f24262253678960b05b8392a1774a3cbf36b21ed2fc1b834906659b8ca95a",
    "Main.lean": "bd8e350903f1382b25fe767f9086dd9882000f01085f7046ea06545e7848842a",
}


def get_archive(path, url, dest):
    if path is not None:
        return path
    subprocess.run(["curl", "-fLsS", "--retry", "2", url, "-o", dest], check=True)
    return dest


def exporter(archive, folder):
    folder.mkdir()
    with tarfile.open(archive, "r:gz") as src:
        for name, expected in EXPORT_FILES.items():
            data = src.extractfile(f"lean4export-{EXPORTER}/{name}").read()
            check.require(sha256(data).hexdigest() == expected, "Exporter source mismatch " + name)
            (folder / name).write_bytes(data)


def toolchain(version, revision, obj):
    env = dict(os.environ, LEAN_PATH=str(obj), LEAN_NUM_THREADS="1", RAYON_NUM_THREADS="1",
               ELAN_TOOLCHAIN="leanprover/lean4:v" + version, TMPDIR=str(obj.parent))
    env.pop("LEAN_SYSROOT", None)
    root = Path(check.run(["lean", "--print-prefix"], obj, env).strip())
    env.update(LEAN_SYSROOT=str(root), PATH=str(root / "bin") + os.pathsep + env["PATH"])
    info = check.run([root / "bin/lean", "--version"], obj, env)
    check.require(revision in info and f"version {version}," in info, info)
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


def verify(args, tmp, extend=None):
    archive = get_archive(args.archive, check.ARCHIVE, tmp / "upstream.tar.gz")
    src = get_archive(args.exporter, EXPORT_SRC, tmp / "exporter.tar.gz")
    external, obj, tool = tmp / "source", tmp / "obj", tmp / "exporter"
    check.unpack(archive, external)
    exporter(src, tool)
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
    env, compiler = toolchain(VERSION, REVISION, obj)
    other, binary = toolchain("4.36.0", CHECKER_REV, obj)
    for i, (name, (family, folder, rel)) in enumerate(order.items(), 1):
        dest = obj / Path(rel).with_suffix(".olean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        opts = ["-DwarningAsError=true"] if family != "external" else []
        if family in ("formal", "queue"):
            opts.append("-Dlinter.deprecated=false")
        check.run([compiler / "lean", "-j1", "-M", "1250", *opts, "-o", dest, rel], folder, env)
        if i % 25 == 0 or i == len(order):
            print(f"Checked {i}/{len(order)} through {name}", flush=True)
    check.run([compiler / "lean", "-j1", "-M", "1350", "-o", obj / "Export.olean",
               "Export.lean"], tool, env)
    proof = tmp / "proof.ndjson"
    with proof.open("wb") as out:
        subprocess.run([compiler / "lean", "-j1", "-M", "3950", "--run", "Main.lean",
                        *top, "--", *names], cwd=tool, env=env, stdout=out, check=True)
    count = inventory(proof, names, set().union(*report["axioms"].values()))
    result = check.run([binary / "leanchecker", "--from-export", proof], obj, other)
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
        proc = subprocess.run([binary / "nanoda_bin", policy], cwd=obj, env=other,
                              stdin=stream, stdout=subprocess.PIPE, text=True, check=True)
    print(proc.stdout.strip(), flush=True)
    check.require(re.search(f"^Checked {count} declarations with no errors$", proc.stdout, re.M),
                  "Nanoda acceptance missing")
    check.require(check.source_files(order) == selected, "Sources changed")
    check.require(check.source_files(check.plan(external)) == sources, "Scan import list changed")
    print("PASS")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, help="local hom-lean source tar.gz for offline replay")
    parser.add_argument("--exporter", type=Path, help="local lean4export tar.gz for offline replay")
    work = check.ROOT / "work"
    work.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=work, prefix="scans-export-") as tmp:
        verify(parser.parse_args(), Path(tmp))
