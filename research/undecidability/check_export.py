#!/usr/bin/env python3
"""Rebuild with the Lean 4.36.0 distribution and check one export in two kernels."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from check import CORE, lean_build, parse_options, require, sources


VERSION = "4.36.0"
REVISION = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"


def check_inventory(proof, expected):
    """Resolve exported names and require a theorem declaration for every requested name."""
    names = {0: ""}
    theorems, axioms = set(), set()
    digest = hashlib.sha256()
    with proof.open("rb") as stream:
        header = stream.readline()
        digest.update(header)
        meta = json.loads(header)["meta"]
        require(meta["lean"] == {"version": VERSION, "githash": REVISION}, meta)
        require(meta["format"]["version"] == "3.1.0", meta)
        print(meta, flush=True)
        for data in stream:
            digest.update(data)
            if not any(field in data for field in (b'"in":', b'"thm":', b'"axiom":')):
                continue
            row = json.loads(data)
            if "in" in row:
                part = row["str"] if "str" in row else row["num"]
                tail = part["str"] if "str" in part else str(part["i"])
                parent = names[part["pre"]]
                names[row["in"]] = f"{parent}.{tail}" if parent else tail
            if "thm" in row:
                theorems.add(names[row["thm"]["name"]])
            if "axiom" in row:
                axioms.add(names[row["axiom"]["name"]])
    missing = set(expected) - theorems
    require(not missing, f"Missing exported theorems: {sorted(missing)}")
    require(axioms <= CORE, f"Unexpected axioms: {axioms - CORE}")
    print(f"Found all {len(expected)} requested theorems. Axioms: {sorted(axioms)}", flush=True)
    print("Export SHA256", digest.hexdigest(), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bin", type=Path, help="Lean 4.36.0 bin directory")
    args = parse_options(parser, fresh_only=True)
    binary = args.bin.resolve()
    paths, names = sources(args.target)

    def digest():
        return {k: hashlib.sha256(p.read_bytes()).digest() for k, p in paths.items()}

    before = digest()
    with TemporaryDirectory(prefix="tlca21-export-") as tmp:
        folder = Path(tmp)
        env = dict(os.environ, LEAN_PATH=tmp, TMPDIR=tmp, LEAN_SYSROOT=str(binary.parent),
                   LEAN_NUM_THREADS="2", PATH=str(binary) + os.pathsep + os.environ["PATH"])

        def run(tool, *args, cwd=folder, **kwargs):
            process = subprocess.run([binary / tool, *args], cwd=cwd, env=env,
                                     text=True, stdout=subprocess.PIPE,
                                     **kwargs)
            require(process.returncode == 0, f"{tool} {args} failed\n{process.stdout}")
            return process.stdout.strip()

        version = run("lean", "--version")
        require("version " + VERSION + "," in version and REVISION in version, version)
        print(version, flush=True)
        warnings = {}

        def compile_one(cmd, cwd):
            log = run(*cmd, cwd=cwd, stderr=subprocess.STDOUT)
            # The repository's pinned Lean uses the older conditional lemma names.
            lines = [line for line in log.splitlines() if "warning:" in line]
            for line in lines:
                require("has been deprecated: Use" in line, line)
            warnings[cmd[-1]] = len(lines)
            return ""

        lean_build.compile_all(paths, folder, binary / "lean", version, compile_one, args,
                               flags=("-j2",))
        print(f"Built {len(paths)} modules with {sum(warnings.values())} deprecation warnings",
              flush=True)

        aggregate = folder / "ExportAll.lean"
        aggregate.write_text("".join(f"import {module}\n" for module in paths))
        run("lean", "-j2", "-o", "ExportAll.olean", aggregate.name)
        proof = folder / "proof.ndjson"
        with proof.open("wb") as out:
            subprocess.run([binary / "leanexport", "ExportAll", "--", *names],
                           cwd=folder, env=env, check=True, stdout=out)
        check_inventory(proof, names)
        kernel = run("leanchecker", "--from-export", proof)
        print(kernel, flush=True)
        require("Lean default kernel accepts the solution" in kernel, "Lean rejected export")
        policy = folder / "nanoda.json"
        policy.write_text(json.dumps({
            "use_stdin": True,
            "permitted_axioms": sorted(CORE),
            "unpermitted_axiom_hard_error": True,
            "nat_extension": True,
            "string_extension": True,
            "pp_to_stdout": True,
            "print_success_message": True
        }))
        with proof.open("rb") as stream:
            nano = run("nanoda_bin", policy, stdin=stream)
        print(nano, flush=True)
        require(re.search(r"^Checked [1-9][0-9]* declarations with no errors$", nano, re.M),
                "Nanoda acceptance missing")
        require(before == digest() and sources(args.target) == (paths, names), "Sources changed")
    print("PASS")


if __name__ == "__main__":
    main()
