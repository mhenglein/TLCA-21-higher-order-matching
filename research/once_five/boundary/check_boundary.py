#!/usr/bin/env python3
"""Check the rigid extension alone, or both endpoints with C208, in a fresh directory."""
import argparse
from collections import Counter
from hashlib import sha256
import importlib.util
from pathlib import Path
import re
import sys
import tempfile

HERE = Path(__file__).resolve().parent
HOME = HERE.parent
sys.path.insert(0, str(HOME))
sys.path.insert(0, str(HOME.parent / "scans"))
import verify
import check as scans
import check_export as export

BASE_TOP = "NormalInput"
JOINT_TOP = "PrintedOrder"
JOINT_FILES = {"ExactOrder", JOINT_TOP}
EXAMPLES = HERE / "examples" / "Runtime.lean"
REQUIRED = {
    "Matching.OnceSix.Rigid.Sites.few_sites",
    "Matching.OnceSix.Rigid.solve_iff", "Matching.OnceSix.Rigid.open_iff",
    "Matching.OnceSix.Rigid.both_counts", "Matching.OnceSix.Rigid.bounded_solution",
    "Matching.OnceSix.Rigid.Tests.verdict", "Matching.OnceSix.Rigid.Tests.below_hits",
    "Matching.OnceSix.Boundary.exact_top", "Matching.OnceSix.Boundary.same_answer",
    "Matching.OnceSix.solve_iff", "Matching.OnceFive.solve_iff"
}
JOINT = {
    "Matching.OnceSix.Boundary.printed_threshold", "Matching.OnceSix.Boundary.printed",
    "Matching.OnceSix.Boundary.threshold", "Matching.OnceSix.Boundary.long_reduction",
    "Matching.Fixed.Once.bits", "Matching.Fixed.Once.undecidable",
    "Matching.Fixed.Once.restricted", "Matching.Fixed.Once.reduction"
}


def fixed_plan(hom):
    # Obtain the repository's verified disambiguation of shared module names.
    spec = importlib.util.spec_from_file_location("fixed", HOME.parent / "fixed_target/check.py")
    fixed = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(fixed)
    return fixed.plan(hom)


def plan(hom):
    dirs = [HOME, HOME / "six", HOME / "rigid", HERE]
    local = {}
    for folder in dirs:
        for path in folder.glob("*.lean"):
            if path.stem in JOINT_FILES and not hom:
                continue
            scans.require(path.stem not in local, f"Duplicate module {path.stem}")
            local[path.stem] = ("local", HOME, str(path.relative_to(HOME)))
    resolved = fixed_plan(hom) if hom else {}
    order, visiting = {}, set()

    def visit(name):
        if name.split(".")[0] in ("Init", "Lean", "Std") or name in order:
            return
        scans.require(name not in visiting, "Cyclic import " + name)
        visiting.add(name)
        if name in local:
            scans.require(name not in resolved, "Local module collision " + name)
            group, root, rel = local[name]
        elif name in resolved:
            group, root, rel = resolved[name]
        else:
            group, root, rel = "formal", verify.FORMAL, name + ".lean"
        for dep in re.findall(r"^import ([.\w]+)", (root / rel).read_text(), re.M):
            visit(dep)
        order[name] = (group, root, rel)

    visit(JOINT_TOP if hom else BASE_TOP)
    scans.require(set(local) <= set(order), "A local Lean file is outside the import closure")
    for name, path in verify.sources().items():
        _, folder, relative = order[name]
        scans.require((folder / relative).resolve() == path.resolve(), "Conflicting import " + name)
    return order


def indexed(order, joint):
    # Print every theorem of the original proof, the new files and FixedOnce.
    # Kernel replay covers the entire import closure, including the dependencies.
    targets = set(verify.sources()) | {k for k, (g, _, _) in order.items() if g == "local"}
    if joint:
        targets.add("FixedOnce")
    names = verify.audit({k: root / rel for k, (_, root, rel) in order.items() if k in targets})
    scans.require(REQUIRED.union(JOINT if joint else set()) <= set(names), "Missing root theorem")
    return names


def build(order, obj, compiler, env):
    for i, (name, (group, root, rel)) in enumerate(order.items(), 1):
        out = obj / (name.replace(".", "/") + ".olean")
        out.parent.mkdir(exist_ok=True, parents=True)
        src = root / rel
        # Local filenames coincide with module names despite the source subdirectories.
        scans.run([compiler, "-j1", "-M", "1700", "-DwarningAsError=true", "-o", out,
                   src.name if group == "local" else rel],
                  src.parent if group == "local" else root, env)
        if i % 40 == 0 or i == len(order):
            print(f"Built {i}/{len(order)} through {name}", flush=True)


def audit_and_replay(top, obj, binary, env, names):
    (obj / "Audit.lean").write_text(f"import {top}\n" +
                                   "".join(f"#print axioms {n}\n" for n in names))
    log = scans.run([binary / "lean", "-j1", "-DwarningAsError=true", "Audit.lean"], obj, env)
    entries = re.findall(r"'([^']+)' (?:does not depend on any axioms|"
                         r"depends on axioms: \[([^\]]*)\])", log)
    scans.require(sorted(n for n, _ in entries) == sorted(names), "Incomplete theorem audit")
    used = {x.strip() for _, ax in entries for x in ax.split(",") if x.strip()}
    scans.require(used == scans.CORE, sorted(used))
    print(f"{len(names)} theorem audits PASS, {sorted(used)}", flush=True)
    log = scans.run([binary / "leanchecker", "--fresh", "-v", top], obj, env).strip()
    scans.require(log == f"replaying {top} with --fresh", log)
    print(log, "PASS", flush=True)


def check_all(tmp, args):
    obj = tmp / "obj"
    obj.mkdir()
    if args.joint:
        hom = tmp / "hom"
        archive = export.get_archive(args.archive, scans.ARCHIVE, tmp / "hom.tar.gz")
        scans.unpack(archive, hom)
        print("hom-lean", scans.PIN, scans.UPSTREAM, flush=True)
    else:
        hom = None
    top = JOINT_TOP if args.joint else BASE_TOP
    env, binary = export.toolchain(obj, args.compiler.resolve())
    order = plan(hom)
    initial = scans.digest(scans.source_files(order))
    print(dict(Counter(g for g, _, _ in order.values())), "SHA256", initial, flush=True)
    names = indexed(order, args.joint)
    examples = sha256(EXAMPLES.read_bytes()).hexdigest()
    build(order, obj, binary / "lean", env)
    # Run finite #guard tests separately. They cannot contribute to any proof.
    scans.run([binary / "lean", "-j1", "-M", "680", "-DwarningAsError=true",
               EXAMPLES.name], EXAMPLES.parent, env)
    scans.require(sha256(EXAMPLES.read_bytes()).hexdigest() == examples, "Examples changed")
    print("Finite runtime examples PASS, SHA256", examples, flush=True)
    audit_and_replay(top, obj, binary, env, names)
    if args.checker:
        env, binary = export.toolchain(obj, args.checker.resolve())
        export.check_export(obj, binary, env, [top], names, scans.CORE)
    else:
        print("Second kernel NOT RUN")
    scans.require(order == plan(hom) and scans.digest(scans.source_files(order)) == initial,
                  "Sources changed")
    print("PASS")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--joint", action="store_true", help="include C208 and both proofs of the threshold")
    parser.add_argument("--compiler", type=Path, required=True,
                        help="Lean 4.36.0 prefix")
    parser.add_argument("--checker", type=Path, help="Lean 4.36.0 prefix for export and Nanoda")
    parser.add_argument("--archive", type=Path, help="offline hom-lean tar.gz")
    folder = HOME / ".build"
    folder.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=folder, prefix="bound-") as work:
        check_all(Path(work), parser.parse_args())
