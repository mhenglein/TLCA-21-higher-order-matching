"""Recheck selected closures with two checkers on the identical NDJSON stream."""
from collections import Counter
import hashlib
import json
from pathlib import Path
import subprocess as sp
import sys

here = Path(__file__).resolve().parent
work, tool, exp, other = [Path(x).resolve() for x in sys.argv[1:]]
roots = (here / "roots.txt").read_text().splitlines()
proof = work / "selected.ndjson"
sha = hashlib.sha256
for filename, expected in [
    ("Export.lean", "6e9f24262253678960b05b8392a1774a3cbf36b21ed2fc1b834906659b8ca95a"),
    ("Main.lean", "bd8e350903f1382b25fe767f9086dd9882000f01085f7046ea06545e7848842a"),
]:
    if sha((exp / filename).read_bytes()).hexdigest() != expected:
        raise ValueError(filename)


def env(prefix):
    return dict(PATH=f"{prefix}/bin:/usr/bin:/bin", LEAN_SYSROOT=str(prefix),
                LEAN_PATH=str(work / "obj"), LEAN_NUM_THREADS="1", RAYON_NUM_THREADS="1",
                HOME=str(work), TMPDIR=str(work))


lean = [tool / "bin/lean", "-j1", "-M", "3950"]
sp.run([*lean, "-o", work / "obj/Export.olean", "Export.lean"], cwd=exp, env=env(tool), check=True)
with proof.open("wb") as out:
    sp.run([*lean, "--run", "Main.lean", "Theorem16", "ScanMachine", "--", *roots],
           cwd=exp, env=env(tool), stdout=out, check=True)
names, thms, axs, opaques = {0: ""}, set(), set(), set()
exported = {}
digest = sha()
with proof.open("rb") as data:
    header = next(data)
    digest.update(header)
    meta = json.loads(header)["meta"]
    print(meta, flush=True)
    if meta["lean"] != {"version": "4.34.1", "githash": "5045d0056413266e57c625dcd7c365b10e377c52"}:
        raise ValueError("wrong compiler")
    if meta["format"]["version"] != "3.1.0":
        raise ValueError("wrong format")
    for line in data:
        digest.update(line)
        if not line.startswith((b'{"in":', b'{"axiom":', b'{"thm":', b'{"def":',
                                b'{"quot":', b'{"opaque":', b'{"inductive":')):
            continue
        row = json.loads(line)
        if "in" in row:
            p = row.get("str", row.get("num"))
            tail = p["str"] if "str" in p else str(p["i"])
            names[row["in"]] = ".".join(filter(None, [names[p["pre"]], tail]))
        elif "inductive" in row:
            for key in ("types", "ctors", "recs"):
                for entry in row["inductive"][key]:
                    exported[names[entry["name"]]] = key
        else:
            kind = next(iter(row))
            exported[names[row[kind]["name"]]] = kind
            for tag, acc in [("thm", thms), ("axiom", axs), ("opaque", opaques)]:
                if tag in row:
                    acc.add(names[row[tag]["name"]])
count = len(exported)
with (work / "graph").open() as stream:
    # Name.toString adds guillemets around escaped components.
    reachable = {json.loads(line)[0].replace("«", "").replace("»", "") for line in stream}
extra = Counter(exported[n] for n in exported.keys() - reachable)
print("reachable", len(reachable), "additional", extra, flush=True)
if reachable - exported.keys() or set(extra) - {"recs", "quot"}:
    raise ValueError("export differs from closure walk")
allowed = {"propext", "Quot.sound", "Classical.choice"}
print("declarations", count, "SHA256", digest.hexdigest(), "axioms", sorted(axs),
      "opaque", sorted(opaques), "missing", set(roots) - thms, flush=True)
if set(roots) - thms or axs != allowed or opaques != {"String.Internal.append"}:
    raise ValueError("inventory")
version = sp.check_output([other / "bin/lean", "--version"], env=env(other), text=True)
print(version, flush=True)
if "version 4.36.0," not in version or "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" not in version:
    raise ValueError("wrong additional checker release")
resp = sp.check_output([other / "bin/leanchecker", "--from-export", proof],
                       env=env(other), cwd=work, text=True)
print(resp, flush=True)
if "Lean default kernel accepts the solution" not in resp:
    raise ValueError("kernel")
policy = work / "nanoda.json"
policy.write_text(json.dumps(dict(use_stdin=True, permitted_axioms=sorted(allowed),
    unpermitted_axiom_hard_error=True, nat_extension=True, string_extension=True,
    pp_to_stdout=True, print_success_message=True)))
with proof.open("rb") as data:
    msg = sp.check_output([other / "bin/nanoda_bin", policy], env=env(other), cwd=work,
                          stdin=data, text=True)
print(msg, flush=True)
if f"Checked {count} declarations with no errors" not in msg.splitlines():
    raise ValueError("Nanoda")
