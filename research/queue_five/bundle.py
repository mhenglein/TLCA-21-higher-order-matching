#!/usr/bin/env python3
"""Build or check an offline source archive of the order-five paper and proof."""

import argparse
from hashlib import sha256
from io import BytesIO
from pathlib import Path
from zipfile import ZipFile, ZipInfo

from verify import HERE, inputs

ROOT = HERE.parents[1]
OUTPUT = ROOT / "paper" / "queue-five-source.zip"
PREFIX = "TLCA-21-queue-five/"
BUILD = """Fifth-order matching by binary queues
TLCA 21 research project

Run from the directory containing this file. The paper is standalone LaTeX,
including its bibliography. The compiler and TeX resources are not vendored.

Build the reading copy with Tectonic 0.17.0 and Python 3.12
    python3 -B scripts/paper.py --only queue-five

The output is paper/queue-five.pdf. Add --offline if TeX resources are cached.

For the proof, put the Lean 4.36.0 release on PATH. Its bin directory must
include lean, leanchecker, leanexport and nanoda_bin. No Lake project or
external theorem library is needed. Keep Python assertions enabled.

    python3 -B scripts/reproduce.py queue-five

This replays the 66-module proof, checks 413 local theorem axiom sets, tests
six printed inputs, rebuilds and checks a fresh export in Lean and Nanoda,
then runs finite comparisons and the separate closed-register controls.
The central declarations are in research/queue_five/QFMachine.lean.
This archive includes only the source for these checks and the paper.
For historical notes and the other proof families see
https://github.com/mhenglein/TLCA-21-higher-order-matching
"""

# Explicit non-proof inputs. Never package an entire checkout, cache or log folder.
EXTRAS = (
    "LICENSE", "CITATION.cff", "lean-toolchain", "formal/lean-toolchain",
    "paper/queue-five.tex", "scripts/lean_build.py", "scripts/paper.py",
    "scripts/reproduce.py", "research/undecidability/check.py",
    "research/undecidability/check_export.py",
)
LOCAL = ("verify.py", "check.py", "export.py", "axioms.json", "Closed.lean", "bundle.py")
CONTROLS = (
    "Emit.lean", "Recover.lean", "adversary.py", "baseline.py", "check_bits.py",
    "controls.py", "cuts.py", "equation.py", "five.py", "open_word.py", "queue_rows.py",
    "readback.py", "stlc.py", "sweep.py",
)


def archive():
    modules, _ = inputs("QFControls")
    data = {f.relative_to(ROOT).as_posix(): src for f, src in modules.values()}
    for path in [*(ROOT / s for s in EXTRAS), *(HERE / s for s in LOCAL),
                 *(ROOT / "experiments/queue_five" / s for s in CONTROLS)]:
        data[path.relative_to(ROOT).as_posix()] = path.read_bytes()
    data["BUILD.txt"] = BUILD.encode()
    data["SHA256SUMS"] = "".join(f"{sha256(data[k]).hexdigest()}  {k}\n"
                                 for k in sorted(data)).encode()
    # Fixed metadata and stored entries give the same bytes across zlib versions.
    buffer = BytesIO()
    with ZipFile(buffer, "w") as z:
        for name, content in sorted(data.items()):
            entry = ZipInfo(PREFIX + name)
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            z.writestr(entry, content)
    return buffer.getvalue()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", action="store_true", help="compare against source, byte for byte")
    result = parser.parse_args()
    content = archive()
    if result.verify:
        if content != OUTPUT.read_bytes():
            raise SystemExit("The source bundle differs from the current inputs")
    else:
        OUTPUT.write_bytes(content)
    print("Verified" if result.verify else "Built", OUTPUT.name, sha256(content).hexdigest())
