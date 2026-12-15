#!/usr/bin/env python3
"""Run a named proof and its controls from clean sources, without a cache."""

import argparse
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]


def queue_five():
    if not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
        raise SystemExit("Python assertions must be enabled")
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    env.pop("LEAN_SYSROOT", None)
    env.pop("LEAN_PATH", None)
    prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT, env=env,
                                     text=True).strip()
    binary = Path(prefix).resolve() / "bin"
    for tool in ("lean", "leanchecker", "leanexport", "nanoda_bin"):
        if not (binary / tool).is_file():
            raise SystemExit(f"Lean 4.36.0 with {tool} is required")

    def check(script, *args):
        print(f"\nRunning {script}", flush=True)
        subprocess.run([sys.executable, "-B", script, *args], cwd=ROOT, env=env, check=True)

    print("Python", sys.version.split()[0], flush=True)
    check("research/queue_five/verify.py", "--examples")
    check("research/queue_five/export.py", binary)
    check("research/queue_five/check.py")
    for name in ("open_word", "queue_rows", "adversary", "sweep", "baseline", "five",
                 "controls", "cuts"):
        check(f"experiments/queue_five/{name}.py")
    print("Order-five queue proof and controls PASS", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("proof", choices=["queue-five"])
    parser.parse_args()
    queue_five()
