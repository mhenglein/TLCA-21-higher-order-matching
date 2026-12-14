#!/usr/bin/env python3
"""Targeted, sequential Lean check. Uses no global inventory or build output."""

from pathlib import Path
from tempfile import TemporaryDirectory
from collections import Counter
import os
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "formal"
WORK = ROOT / "work"
MODULES = ["Syntax", "Semantics", "Normal"] + [
    "StirlingBound" + name for name in (
        "Tables", "Calls", "Count", "Sizes", "Arithmetic", "Terms", "Witness",
        "Syntax", "Environments", "Lower", "Beta", "Parameters", "Game", "Termination", "",
    )
]
FORBIDDEN = re.compile(
    r"\b(sorry|admit|sorryAx|axiom|unsafe|native_decide|implemented_by|"
    r"extern|opaque|partial|run_tac)\b"
)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def check(ok, message):
    if not ok:
        raise SystemExit(message)


def declarations():
    paths = {p.stem for p in SRC.glob("StirlingBound*.lean")}
    check(paths == set(MODULES[3:]), "Unexpected module inventory")
    names = []
    seen = {"Init"}
    for module in MODULES:
        source = (SRC / (module + ".lean")).read_text()
        code = re.sub(r"/-.*?-/", "", source, flags=re.S)
        check(not FORBIDDEN.search(code), f"Unaudited declaration or tactic in {module}")
        imports = re.findall(r"^import (\w+)$", code, re.M)
        check(imports and set(imports) <= seen, f"Check imports of {module}")
        seen.add(module)
        if module.startswith("StirlingBound"):
            namespace, = re.findall(r"^namespace ([\w.]+)$", code, re.M)
            names.extend(namespace + "." + n for n in re.findall(r"^theorem (\S+)", code, re.M))
    check(names and len(names) == len(set(names)), "Empty or duplicate theorem list")
    return names


def main():
    names = declarations()
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(prefix="stirling-", dir=WORK) as tmp:
        folder = Path(tmp)
        env = dict(os.environ, LEAN_PATH=tmp, LEAN_NUM_THREADS="1", TMPDIR=tmp)
        env.pop("LEAN_SYSROOT", None)

        def run(*cmd, cwd=SRC):
            proc = subprocess.run(cmd, cwd=cwd, env=env, text=True, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT)
            check(proc.returncode == 0, f"{cmd} exited {proc.returncode}\n{proc.stdout}")
            return proc.stdout.strip()

        version = run("lean", "--version")
        check("version 4.33.1," in version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version,
              f"Unexpected Lean version {version}")
        print(version, flush=True)
        checker = Path(run("lean", "--print-prefix")) / "bin" / "leanchecker"
        lean = ["lean", "-j1", "-DwarningAsError=true"]
        for module in MODULES:
            result = run(*lean, "-o", folder / (module + ".olean"), module + ".lean")
            check(not result, result)
            print("checked", module, flush=True)
        audit = folder / "Audit.lean"
        audit.write_text("import StirlingBound\n" + "".join("#print axioms " + n + "\n" for n in names))
        lines = run(*lean, audit.name, cwd=folder).splitlines()
        found = {}
        for line in lines:
            match = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|"
                                 r"depends on axioms: \[([^\]]*)\])", line)
            check(match, line)
            name, axioms = match.groups()
            used = tuple(sorted(axioms.split(", "))) if axioms else ()
            check(set(used) <= ALLOWED and name not in found, line)
            found[name] = used
        check(set(names) == set(found), f"Incomplete axiom audit {set(names) ^ set(found)}")
        for group, count in sorted(Counter(found.values()).items()):
            print("theorems", count, group, flush=True)
        print("audited", len(found), "new theorems", flush=True)
        for name in names:
            if name.rsplit(".", 1)[-1] in {"order_seven_counterexample", "positive_counterexample",
                                            "printed_fails", "positive_fails",
                                            "seven_any_count", "nine_any_count", "play_count"}:
                print(name, found[name], flush=True)
        replay = run(checker, "--fresh", "-v", "StirlingBound", cwd=folder)
        check(replay == "replaying StirlingBound with --fresh", replay)
        print(replay)
        print("PASS")


if __name__ == "__main__":
    main()
