#!/usr/bin/env python3
"""Check the independent queue results and their Lean dependencies."""

import argparse
from collections import Counter
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parents[1] / "formal"
sys.path.insert(1, str(FORMAL.parent / "scripts"))
import lean_build

REVISION = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
CORE = {"propext", "Quot.sound", "Classical.choice"}
FORBIDDEN = re.compile(r"\b(sorry|admit|sorryAx|axiom|unsafe|native_decide|"
                       r"implemented_by|extern|opaque|partial|run_tac)\b")


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def declarations(code, module):
    namespace = None
    for line in code.splitlines():
        if line.startswith("namespace "):
            name = line.split()[1]
            require(not namespace and (name == "Matching.Adversary" or
                                       name.startswith("Matching.Adversary.")), module)
            namespace = name
        elif line.startswith("end "):
            require(namespace == line.split()[1], "Namespace mismatch in " + module)
            namespace = None
        elif line.startswith("theorem "):
            require(namespace, "Theorem outside namespace in " + module)
            yield namespace + "." + line.split()[1]
    require(not namespace, "Unclosed namespace in " + module)


TARGETS = {
    "diagonal": ("AdvTape", "Run.Compiler.undecidable", "Machine argument for any exact printer"),
    "direct": ("AdvDirectMachine", "Run.Seven.undecidable", "One atom at order seven"),
    "numeral": ("AdvNumeralMachine", "Run.Number.undecidable", "One call with a numeral target"),
    "once": ("AdvMarkerMachine", "Run.Marked.one_atom_once", "One head call at order nine"),
    "factor": ("AdvFactor", "Factor.Same.factor", "Limits of low-order encodings"),
    "register": ("AdvFactorMask", "Factor.exact_order", "Exact order of a guarded register test"),
    "selector": ("AdvSelector", "Selector.hidden_iff", "Exact order for hiding a sensitivity bit"),
    "bypass": ("AdvSelectorQueue", "Bypass.counterexample", "Failure of the lower register interface"),
    "proof": ("AdvPackMachine", "Run.Packed.undecidable", "Continuation proof at order eight"),
}


def sources(target=None):
    paths, names, visiting = {}, [], set()

    def add(module):
        if module == "Init" or module in paths:
            return
        require(module not in visiting, "Import cycle at " + module)
        visiting.add(module)
        files = [p for p in (HERE / (module + ".lean"), FORMAL / (module + ".lean"))
                 if p.is_file()]
        require(len(files) == 1, "Missing or ambiguous module " + module)
        path = files[0]
        code = re.sub(r"/-.*?-/", "", path.read_text(), flags=re.S)
        require(not FORBIDDEN.search(code), "Unaudited declaration or tactic in " + module)
        for dep in lean_build.imports(code):
            add(dep)
        if path.parent == HERE:
            names.extend(declarations(code, module))
        visiting.remove(module)
        paths[module] = path

    if target:
        module, theorem, _ = TARGETS[target]
        add(module)
        require("Matching.Adversary." + theorem in names, "Missing " + theorem)
    else:
        for source in sorted(HERE.glob("*.lean")):
            add(source.stem)
    require(names and len(names) == len(set(names)), "Empty or duplicate theorem list")
    return paths, names


def parse_options(parser, *, fresh_only=False):
    group = parser.add_mutually_exclusive_group()
    for name, (_, _, description) in TARGETS.items():
        group.add_argument("--" + name, dest="target", action="store_const", const=name,
                           help=description + " and its imports")
    lean_build.options(parser, fresh_only=fresh_only)
    args = parser.parse_args()
    print(TARGETS[args.target][2] if args.target else "All queue results and experiments", flush=True)
    return args


def main():
    args = parse_options(argparse.ArgumentParser(description=__doc__))
    paths, names = sources(args.target)

    def digest():
        return {k: hashlib.sha256(p.read_bytes()).digest() for k, p in paths.items()}

    before = digest()
    with TemporaryDirectory(prefix="tlca21-adversary-") as tmp:
        folder = Path(tmp)
        env = dict(os.environ, LEAN_PATH=tmp, TMPDIR=tmp)
        env.pop("LEAN_SYSROOT", None)

        def run(*cmd, cwd=folder):
            process = subprocess.run(cmd, cwd=cwd, env=env, text=True,
                                     stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            require(process.returncode == 0, f"{cmd} failed\n{process.stdout}")
            return process.stdout.strip()

        binary = Path(run("lean", "--print-prefix", cwd=FORMAL)) / "bin"
        lean = [binary / "lean", "-j1", "-DwarningAsError=true"]
        version = run(binary / "lean", "--version")
        require("version 4.36.0," in version and REVISION in version, version)
        print(version, flush=True)
        lean_build.compile_all(paths, folder, binary / "lean", version,
                               lambda cmd, cwd: run(*cmd, cwd=cwd), args)

        replay = folder / "Replay.lean"
        replay.write_text("".join(f"import {module}\n" for module in paths))
        require(not run(*lean, "-o", "Replay.olean", replay.name), "Unexpected compiler output")
        audit = folder / "Audit.lean"
        audit.write_text("import Replay\n" + "".join(f"#print axioms {n}\n" for n in names))
        found = {}
        for line in run(*lean, audit.name).splitlines():
            match = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|"
                                 r"depends on axioms: \[([^\]]*)\])", line)
            require(match, line)
            name, axioms = match.groups()
            used = tuple(sorted(axioms.split(", "))) if axioms else ()
            require(name not in found and set(used) <= CORE, line)
            found[name] = used
        require(set(names) == set(found), "Incomplete audit " + str(set(names) ^ set(found)))
        for used, count in sorted(Counter(found.values()).items()):
            print(count, "theorems", used, flush=True)
        print("audited", len(names), "new theorems", flush=True)
        if not args.edit:
            log = run(binary / "leanchecker", "--fresh", "-v", "Replay")
            require(log == "replaying Replay with --fresh", log)
            print(log, flush=True)
        require(before == digest() and sources(args.target) == (paths, names), "Sources changed during replay")
    print("Edit check passed. Fresh replay skipped." if args.edit else "PASS")


if __name__ == "__main__":
    main()
