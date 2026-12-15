"""Read dependency closures from the kernel environment and cross-check #print."""
from collections import Counter
import json
import os
from pathlib import Path
import re
import subprocess
import sys

here = Path(__file__).resolve().parent
work = Path(sys.argv[1]).resolve()
roots = (here / "roots.txt").read_text().splitlines()
tool = Path(sys.argv[2]).resolve()
env = dict(PATH=f"{tool}/bin:/usr/bin:/bin", LEAN_SYSROOT=str(tool),
           LEAN_PATH=str(work / "obj"), LEAN_NUM_THREADS="1", TMPDIR=str(work), HOME=str(work))
lean = [tool / "bin/lean", "-j1", "-M", "2500"]
names = {"propext", "Classical.choice", "Quot.sound"}
src = work / "Readout.lean"
src.write_text("import Theorem16\nimport ScanMachine\n" +
               "".join("#check " + r + "\n#print axioms " + r + "\n" for r in roots))
with (work / "readout").open("w") as out:
    subprocess.run(lean + [src.name], env=env, cwd=work, check=True, stdout=out)
printed = {r: set(x.strip() for x in xs.split(",") if x.strip())
           for r, xs in re.findall(r"'([^']+)' (?:does not depend on any axioms|"
                                   r"depends on axioms: \[([^\]]*)\])", (work / "readout").read_text())}
with (work / "graph").open("w") as out:
    subprocess.run(lean + ["--run", here / "Closure.lean", *roots], env=env,
                   cwd=work, check=True, stdout=out)
graph = {}
for line in (work / "graph").read_text().splitlines():
    name, mod, kind, *deps = json.loads(line)
    if name in graph:
        raise ValueError(name)
    graph[name] = (mod, kind, deps)
print("Union", len(graph), Counter(v[1] for v in graph.values()))
results = {}
for root in roots:
    todo = [root]
    seen = set()
    while todo:
        n = todo.pop()
        if n not in seen:
            seen.add(n)
            todo.extend(graph[n][2])
    by_kind = lambda k: sorted(n for n in seen if graph[n][1] == k)
    axs = by_kind("axiom")
    if graph[root][1] != "thm" or set(axs) != printed[root] or not set(axs) <= names:
        raise ValueError((root, axs, printed.get(root)))
    results[root] = {"declarations": len(seen), "axioms": axs, "opaque": by_kind("opaque"),
                     "other_roots_used": sorted((seen & set(roots)) - {root})}
    print(root, len(seen), axs, by_kind("opaque"))
(work / "closures.json").write_text(json.dumps(results, indent=2, ensure_ascii=False) + "\n")
