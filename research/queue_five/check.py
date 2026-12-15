"""Check just the closed-register lemmas with the project's Lean version."""
from pathlib import Path
import os
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parents[1] / "formal"
SOURCE = HERE / "Closed.lean"
VERSION = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
CORE = {"propext", "Classical.choice", "Quot.sound"}


def require(test, message):
    if not test:
        raise SystemExit(message)


def main():
    source = SOURCE.read_text()
    require(not re.search(r"\b(sorry|admit|axiom|unsafe)\b", source), "Unexpected shortcut")
    names = {"QueueFive." + x for x in re.findall(r"^theorem (\S+)", source, re.M)}
    require({"QueueFive.probe_recovers", "QueueFive.one_site"} <= names, "Missing theorem")
    with tempfile.TemporaryDirectory(dir=HERE) as d:
        folder = Path(d)
        env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=d, TMPDIR=d)
        env.pop("LEAN_SYSROOT", None)

        def run(*args, cwd=folder):
            return subprocess.check_output(args, env=env, cwd=cwd, text=True).strip()

        binary = Path(run("lean", "--print-prefix", cwd=FORMAL)) / "bin"
        lean = [binary / "lean", "-j1", "-DwarningAsError=true"]
        version = run(binary / "lean", "--version")
        require("version 4.33.1," in version and VERSION in version, version)
        print(version, flush=True)
        (folder / SOURCE.name).write_text(source)
        (folder / "Replay.lean").write_text("import Closed\n")
        for module in ("Closed", "Replay"):
            output = run(*lean, "-o", module + ".olean", module + ".lean")
            require(not output, output)
        (folder / "Audit.lean").write_text(
            "import Replay\n" + "".join("#print axioms " + n + "\n" for n in sorted(names)))
        audited = set()
        axioms = set()
        for line in run(*lean, "Audit.lean").splitlines():
            match = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|"
                                 r"depends on axioms: \[([^\]]*)\])", line)
            require(match, line)
            name, used = match.groups()
            require(name not in audited, line)
            audited.add(name)
            if used:
                axioms.update(used.split(", "))
        require(audited == names and axioms <= CORE, (audited ^ names, axioms))
        print("audited", len(audited), "theorems, axioms", sorted(axioms), flush=True)
        log = run(binary / "leanchecker", "--fresh", "-v", "Replay")
        require(log == "replaying Replay with --fresh", log)
        require(SOURCE.read_text() == source, "Source changed during check")
        print(log, "PASS")


if __name__ == "__main__":
    main()
