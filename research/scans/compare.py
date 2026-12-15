#!/usr/bin/env python3
"""Read the pinned queue proof from Git and check both languages in a single environment."""

import argparse
from io import BytesIO
from pathlib import Path
import re
import subprocess
import tarfile
import tempfile

import check
from check import require
import check_export

QUEUE = "ad4242ea9c71656c25efb9353bbbca4f6e6cd0c1"
DIGEST = "d9e74b140d4ad90ef232ff0c0e6cc87cade7a87a811d336ed6a5a4342470fd7c"
COMPILED = "82b1da18fb1873e12a88e3dca2a1e32a422d7a05e878f9b9decddb731d7a4ac0"
AREA = "research/undecidability"
COMMON = check.HERE / "common"
ROOTS = [
    "Matching.Scan.fifth_undecidable",
    "Matching.Scan.Limit.never_stops",
    "Matching.Scan.Limit.no_machine_assured",
    "Matching.Scan.Limit.no_realization_full",
    "Matching.Scan.Limit.hard_full",
    "Matching.Scan.Limit.no_tape_bound",
    "Matching.Adversary.Run.machine_diagonal",
    "Matching.Adversary.Run.undecidable",
    "Matching.Adversary.Run.pure_undecidable",
    "Matching.Adversary.Run.open_undecidable",
    "Matching.Adversary.Run.negative_unrecognizable",
    "Matching.Adversary.Run.language_undecidable",
]


def queue_plan(folder):
    # Use the other proof's sources only. Do not run another branch's scripts.
    archive = subprocess.check_output(["git", "archive", "--format=tar", QUEUE, AREA], cwd=check.ROOT)
    candidates = {}
    with tarfile.open(fileobj=BytesIO(archive), mode="r:") as files:
        for member in files:
            match = re.fullmatch(AREA + r"/(\w+)\.lean", member.name)
            if member.isfile() and match:
                candidates[match[1]] = files.extractfile(member).read()

    modules, sources, visiting = {}, {}, set()
    formal = check.ROOT / "formal"

    def visit(name):
        if name == "Init" or name in modules:
            return
        require(name not in visiting, "Import cycle: " + name)
        visiting.add(name)
        rel = name + ".lean"
        local = (formal / rel).is_file()
        require(local != (name in candidates), "Missing or ambiguous " + name)
        data = (formal / rel).read_bytes() if local else candidates[name]
        sources[("formal" if local else AREA) + "/" + rel] = data
        for item in re.findall(r"^import (.+)$", data.decode(), re.M):
            require(re.fullmatch(r"\w+", item), "Unexpected import " + item)
            visit(item)
        visiting.remove(name)
        modules[name] = ("formal", formal, rel) if local else ("queue", folder, rel)

    visit("AdvUndecidable")
    require(check.digest(sources) == DIGEST, "Queue proof or formal imports changed")
    # Adapt only the four old lemma names in the verified historical copy.
    aliases = {b"if_pos": b"ite_eq_left", b"if_neg": b"ite_eq_right",
               b"if_true": b"ite_true", b"if_false": b"ite_false"}
    replaced = 0
    folder.mkdir()
    for name, (group, _, rel) in modules.items():
        if group == "queue":
            data, n = re.subn(rb"\bif_(?:pos|neg|true|false)\b",
                              lambda m: aliases[m[0]], candidates[name])
            replaced += n
            (folder / rel).write_bytes(data)
    require(replaced == 33, f"Unexpected historical alias count: {replaced}")
    require(check.digest(check.source_files(modules)) == COMPILED, "Adapted imports changed")
    return modules


def combine(scans, tmp):
    queue = queue_plan(tmp / "queue")
    overlap = scans.keys() & queue.keys()
    for name in overlap:
        require(scans[name] == queue[name] and scans[name][0] == "formal", "Conflict: " + name)
    order = {**scans, **queue}
    module = "SameProblem"
    require(module not in order, "Conflicting module")
    order[module] = ("common", COMMON, module + ".lean")
    extra = check.declarations({"bridge/SameProblem.lean": (COMMON / "SameProblem.lean").read_bytes()})
    print(f"{len(scans)} scan imports and {len(queue)} queue imports share {len(overlap)} modules",
          flush=True)
    return order, [module], ROOTS + extra


def replay(tmp):
    """Check the selected dependencies in Lean and replay the joint import closure."""
    obj = tmp / "obj"
    env, binary = check_export.toolchain(obj)
    names = ROOTS + check.declarations({"bridge/SameProblem.lean":
                                      (COMMON / "SameProblem.lean").read_bytes()})
    audit = tmp / "ReviewBoth.lean"
    audit.write_text("import SameProblem\n" + "".join("#print axioms " + n + "\n" for n in names))
    log = check.run([binary / "lean", "-j1", "-M", "1800", "-DwarningAsError=true",
                     audit.name], tmp, env)
    found = {}
    for name, ax in re.findall(r"'([^']+)' (?:does not depend on any axioms|"
                               r"depends on axioms: \[([^\]]*)\])", log):
        deps = sorted(x.strip() for x in ax.split(",") if x.strip())
        require(name not in found and set(deps) <= check.CORE, "Unexpected dependency " + name)
        found[name] = deps
    require(set(names) == set(found), "Incomplete joint audit")
    print(log.strip(), flush=True)
    check.replay(binary / "leanchecker", "SameProblem", obj, env)
    print("Joint replay passed", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, help="local hom-lean source tar.gz for offline replay")
    work = check.ROOT / "work"
    work.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=work, prefix="scans-common-") as tmp:
        check_export.verify(parser.parse_args(), Path(tmp), combine)
        replay(Path(tmp))
