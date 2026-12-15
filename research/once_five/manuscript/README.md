# Checking the matching guide

[The paper](../../../paper/matching.pdf) • [Standalone source](../../../paper/matching.tex) • [Lean statements](Guide.lean)

## What the table means

[The five rows](Guide.lean#L74) use the printed pure targets over one atom. This
includes both the short identity and every positive Church numeral.
A variable body gives a decision at every order. For an application
through target order three, the first undecidable unknown orders
are five with unrestricted occurrences and seven with one occurrence.
[An argument referring to an outer binder](Guide.lean#L65) gives the
same pair at any target order.

For each column the [solver](Guide.lean#L31) accepts the exact input
predicate used in the corresponding reduction. The unrestricted case uses
the repository's [fourth-order algorithm](../../../formal/Fourth.lean).
With one occurrence, use the [single-occurrence algorithm](../rigid/RigidSix.lean#L61).
It needs only the count after normalization. The negative results
come from Takeshi Tsukada's reduction via the
[fixed-target constructions](../../fixed_target/README.md).
The decision statements give Boolean functions on typed syntax.
The impossibility statements quantify over tape machines.

For [the closed argument in J](Guide.lean#L81), the same solvers
apply through four and six respectively. The reductions give six
and eight. These checks leave five and seven unresolved.

## The worked example

[The two calls](Guide.lean#L92) give Church one. The term under the
inner call uses the outer argument `q`. Lean checks conversion, both
occurrence counts, the orders and the absence of constants. Replacing
the outer `f` in the supplied argument by the identity erases the only
dependence on `f`. [No substitution works](Guide.lean#L116) in that case.
Interpret `f` first as the constant-zero function and then as the
constant-one function. The right side changes and the left stays fixed.

## Replay

The [boundary check](../boundary/README.md#checks) remains the shorter
way to verify the main theorem. The following additional check combines
its import plan with the [fixed-target plan](../../fixed_target/check.py).
It compiles the union of both plans and replays the imports of
`Guide` in a fresh kernel. The export covers the boundary roots
and the nine companion theorems. All shared modules must agree on
their source before compilation.

Run from the repository root with Python 3.12. Put Lean 4.36.0 on
PATH. For an offline run, export `HOM` pointing to the
pinned hom-lean archive described in the boundary check.

```sh
export L36="$(lean --print-prefix)"
python3.12 -B - <<'PY'
from pathlib import Path
import os, sys, tempfile
sys.path.insert(0, "research/once_five/boundary")
import check_boundary as b

compiler = Path(os.environ["L36"]).resolve()
archive = Path(os.environ["HOM"]).resolve() if "HOM" in os.environ else None
base = b.HOME / ".build"
base.mkdir(exist_ok=True)
with tempfile.TemporaryDirectory(dir=base, prefix="guide-") as work:
    tmp = Path(work)
    hom, obj = tmp / "hom", tmp / "obj"
    obj.mkdir()
    src = b.export.get_archive(archive, b.scans.ARCHIVE, tmp / "hom.tgz")
    b.scans.unpack(src, hom)
    joint, fixed = b.plan(hom), b.fixed_plan(hom)
    for name in joint.keys() & fixed.keys():
        b.scans.require(joint[name] == fixed[name], name)
    order = joint | fixed
    order["Guide"] = ("local", b.HOME, "manuscript/Guide.lean")
    digest = b.scans.digest(b.scans.source_files(order))
    print("Build input", len(order), digest, flush=True)
    env, binary = b.export.toolchain(obj, compiler)
    names = b.indexed(order, True)
    b.scans.require("Matching.Guide.rows" in names and
                    "Matching.PaperExample.computes" in names, "Missing checks")
    b.build(order, obj, binary / "lean", env)
    b.audit_and_replay("Guide", obj, binary, env, names)
    b.export.check_export(obj, binary, env, ["Guide"], names, b.scans.CORE)
    b.scans.require(b.scans.digest(b.scans.source_files(order)) == digest, "Source drift")
    print("PASS")
PY
```

### Lean 4.36 replay

A clean build compiled 293 modules, audited 504 theorems and replayed
`Guide` in a fresh kernel. Lean and Nanoda accepted the same 9,175
declarations. Both checks used the same elaboration and exporter.

* Imported sources SHA256
  `5912c1b7124f5c34c3cb019aae76212b5c87feb51734f6d1b4e7e6f517498f8f`.
* Export SHA256 on arm64 macOS
  `bd71836c383308bcd52beb7cc81aa29acc8702bc9c47ba10eaef5b565295a0cf`.
