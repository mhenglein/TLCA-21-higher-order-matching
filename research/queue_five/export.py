"""Single-threaded Lean and Nanoda replay of one freshly exported proof."""
from argparse import ArgumentParser
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

from verify import CORE, HERE, QUEUE, inputs, require

# Read only the project's inventory check, without invoking its build driver.
sys.path.insert(0, str(QUEUE))
from check_export import REVISION, VERSION, check_inventory

TARGET = "QFControls"


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bin", type=Path, help="Lean 4.36.0 bin directory with Nanoda")
    binary = parser.parse_args().bin.resolve()
    paths, names = inputs(TARGET)
    require(VERSION == "4.36.0" and REVISION == "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9",
            "Review the export format for the new toolchain")
    with TemporaryDirectory(dir=HERE) as d:
        cwd = Path(d)
        env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=d, TMPDIR=d,
                   LEAN_SYSROOT=str(binary.parent), PATH=str(binary) + os.pathsep + os.environ["PATH"])

        def run(tool, *cmd, stdin=None):
            p = subprocess.run([binary / tool, *cmd], cwd=cwd, env=env,
                               stdin=stdin, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                               text=True)
            require(p.returncode == 0, f"{tool} failed\n{p.stdout[:4000]}")
            return p.stdout.strip()

        version = run("lean", "--version")
        require(f"version {VERSION}," in version and REVISION in version, version)
        print(version, flush=True)
        warnings = 0
        for module, (src, data) in paths.items():
            (cwd / src.name).write_bytes(data)
            log = run("lean", "-j1", "-o", module + ".olean", src.name)
            for line in log.splitlines():
                if "warning:" in line:
                    require("has been deprecated: Use" in line, line)
                    warnings += 1
        print("compiled", len(paths), "modules, deprecation warnings", warnings, flush=True)
        proof = cwd / "proof.ndjson"
        with proof.open("wb") as stream:
            subprocess.run([binary / "leanexport", TARGET, "--", *names], cwd=cwd,
                           env=env, stdout=stream, check=True)
        check_inventory(proof, names)
        log = run("leanchecker", "--from-export", proof)
        require("Lean default kernel accepts the solution" in log, log[:800])
        print(log[:800], flush=True)
        settings = cwd / "nanoda.json"
        settings.write_text(json.dumps({
            "use_stdin": True, "permitted_axioms": sorted(CORE),
            "unpermitted_axiom_hard_error": True, "num_threads": 1,
            "nat_extension": True, "string_extension": True,
            "pp_to_stdout": True, "print_success_message": True
        }))
        with proof.open("rb") as stream:
            log = run("nanoda_bin", settings, stdin=stream)
        require(re.search(r"^Checked [1-9][0-9]* declarations with no errors$", log, re.M),
                log[:800])
        print(log[:800], flush=True)
        require(inputs(TARGET) == (paths, names), "Source changed")
    print("Export PASS")


if __name__ == "__main__":
    main()
