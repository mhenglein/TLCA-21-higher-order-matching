#!/usr/bin/env python3
"""Build the papers, each from its own editable source in a fresh directory."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
PAPERS = ("matching", "queue-five", "paper", "audit")
PIN = "Tectonic 0.17.0"


def main():
    flags = argparse.ArgumentParser(description=__doc__)
    flags.add_argument("--offline", action="store_true", help="use cached TeX resources only")
    flags.add_argument("--verify", action="store_true", help="compare PDFs byte for byte")
    flags.add_argument("--only", choices=PAPERS, help="build or check just one paper")
    args = flags.parse_args()
    exe = shutil.which("tectonic")
    if not exe:
        raise SystemExit(PIN + " is required")
    version = subprocess.check_output([exe, "--version"], text=True, timeout=15).strip()
    if version != PIN:
        raise SystemExit(f"Expected {PIN}. Found {version}")
    (ROOT / "work").mkdir(exist_ok=True)
    for name in (args.only,) if args.only else PAPERS:
        build(exe, args, ROOT / "paper" / (name + ".tex"))


def build(exe, args, source):
    pdf = source.with_suffix(".pdf")
    with tempfile.TemporaryDirectory(dir=ROOT / "work", prefix="typeset-") as folder:
        tmp = Path(folder)
        shutil.copyfile(source, tmp / source.name)
        env = dict(os.environ, TMPDIR=folder, SOURCE_DATE_EPOCH="1797120000",
                   TZ="UTC", RAYON_NUM_THREADS="1")
        cmd = [exe, "--untrusted", "-Z", "deterministic-mode", "--keep-logs", "--reruns", "2"]
        if args.offline:
            cmd.append("--only-cached")
        subprocess.run(cmd + [source.name], cwd=tmp, env=env, timeout=150, check=True)
        log = (tmp / source.with_suffix(".log").name).read_text(errors="replace")
        issues = [line for line in log.splitlines() if any(key in line for key in
                  ("Overfull", "Missing character:", "undefined references",
                   "LaTeX Warning:", "Package hyperref Warning:"))]
        if issues:
            raise SystemExit("\n".join(issues[:20]))
        result = tmp / pdf.name
        if args.verify:
            if result.read_bytes() != pdf.read_bytes():
                raise SystemExit(f"{pdf.name} differs from this clean build")
            print(f"Clean build matches paper/{pdf.name}")
        else:
            result.replace(pdf)
            print(f"Built paper/{pdf.name}")


if __name__ == "__main__":
    main()
