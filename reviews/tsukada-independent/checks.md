# Checks and limits

Read the [verdict and argument](README.md) first. This records the checks on
15 December 2026. All source and object paths were private to this audit.
There were no proof edits. I used a fresh clone of upstream for reads,
a separate archive and a private build directory outside both repositories.

## Identity and build

| Input | Observed value |
| --- | --- |
| Project base | `2383660b3492d17202fb7bb29f25ed88eeb00b0e` |
| Upstream HEAD, clone and [project pin](../../research/scans/check.py#L16) | `c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0` |
| Upstream Git tree | `8cd7350cd95ab4733dafb0b4270a44123462f26840ca7a8ede7afa29e93d21f4` |
| 175 upstream Lean paths and bytes | `a4fab24b3238a6d777e44f407b83247a0595a607baa7142dcf390007c9dad635` |
| 195 paths with audit source prefixes | `d39d0b19c02939b7f839095ab824190fe266d26d8af04935eca1e161a79d6dd1` |
| Upstream TeX | `8113323e8d264512a4016189ce3d25f8e383f4258b66c0a24b90865a61213d37` |
| [Lean 4.34.1](https://github.com/leanprover/lean4/releases/tag/v4.34.1) Darwin arm64 release archive | `65f22a4f047738ec742667b3247e836a86ebf06eabc12655c3dee00637e37866` |
| Compiler and fresh checker release | `5045d0056413266e57c625dcd7c365b10e377c52` |

I checked HEAD with Git and the GitHub commit endpoint. The clone reported
SHA-256 objects and passed `git fsck --full`. [build.py](../../experiments/tsukada-independent/build.py)
reads Git blobs and compares their raw bytes both with the checkout and
with each corresponding regular file in the archive. It checks the pin
against the base commit's [metadata](../../research/scans/verified.json).
The digest is SHA-256 of sorted lines, each relative path followed by a
space, the lowercase SHA-256 of its bytes and a newline. The second
digest adds hom/, formal/ or scans/ and covers a different module set
from the project's wider scan check.

I inspected the upstream build script, the project's scan and export
scripts, and the compiler's replay code. I used a separate import walk
and direct compiler calls. The build copied only verified source bytes
into an initially empty tree. Its object search path contained only the
new output directory plus the compiler's own libraries. This avoids
collisions such as the two projects' Reduction modules. Compilation was
serial, with `-j1 -M 1600` and `LEAN_NUM_THREADS=1`. Only the seven
formal modules used `-Dlinter.deprecated=false`.

**Build PASS.** 175 upstream, seven formal and 13 scan modules. No
warning or error in the compile log. The upstream collector also reported
8,856 logical declarations in its 174 imports. This last figure is
supplemental evidence. It excludes the collector itself.

**Error log.** Before extraction finished, trying to inspect the checker's
options failed to load `libInit_shared.dylib`. After extraction, invoking
`leanchecker --help` without setting the new sysroot tried to open the
default Lean 4.33.1 Lake library and reported `incompatible header`.
This version treats flags without a module as a default replay request.
The explicit 4.34.1 sysroot, PATH and object directory below resolved it.
Neither attempt checked a theorem. No mathematical failure was reproduced.

## Kernel and dependency checks

* **Fresh replay PASS** for `Theorem16` (139 source modules),
  `ScanMachine` (123, including 20 local files) and the aggregate
  `Axioms` (all 175 upstream modules). Each new checker process
  runs `mkEmptyEnvironment` and replays imported declarations through
  the Lean kernel. Module counts exclude the compiler libraries.
* **Dependency walk PASS.** [Closure.lean](../../experiments/tsukada-independent/Closure.lean)
  traverses types, values including opaque bodies, and inductive links
  via `ConstantInfo.getUsedConstantsAsSet` in the kernel environment.
  [closures.py](../../experiments/tsukada-independent/closures.py)
  takes transitive closure independently for each [root](../../experiments/tsukada-independent/roots.txt).
  The exact sets agree with all 41 fresh `#print axioms` results.
  [closures.json](closures.json) records sizes including each root,
  axioms, opaque declarations and which other selected roots occur
  anywhere below it. These are declaration counts, not proof steps.

| Root | Reachable declarations |
| --- | ---: |
| HOM.PCP.reduction_correct | 4,083 |
| HOM.Manuscript.literal_reduction_correct | 4,391 |
| HOM.Theorem16.reduction | 4,418 |
| HOM.Theorem16.undecidable_on_outputs | 5,827 |
| HOM.Manuscript.literal_undecidable | 5,822 |
| Matching.Scan.reduction | 4,358 |
| Matching.Scan.fifth_undecidable | 6,144 |

Every row above uses exactly `Classical.choice`, `Quot.sound` and
`propext`. Of 41 roots, 36 use those three. Only
`HOM.Surface.Judgment.conversion_exact` and `Matching.Scan`'s
`pair_iff`, `single`, `equivalent` and `fifth` use just `Quot.sound`
and `propext`. The union has 6,989 declarations. The sole opaque one,
`String.Internal.append`, comes from Lean's
`Init/Data/String/Bootstrap.lean`, line 78. One path goes via the list
lookup instance and `mkPanicMessageWithDecl`. Its kernel body depends
on an inhabited default. It is a runtime string primitive, with no
extra axiom. No reachable unsafe or partial declaration was found.

I scanned the sources for placeholders, custom axioms, native proof
shortcuts, unsafe code, custom opaque declarations and compile-time
actions. No `sorry`, `admit`, `native_decide`, reduction axiom or
project-defined axiom appeared. The partial function in TermNotation
builds syntax for a macro. AsciiNotation expands logical notation.
The command in Axioms reports dependencies. The fresh checker skips
unsafe and partial definitions in general. The closure walk above
separately rejects either kind on the selected proof paths.

## Export replay

**PASS.** I compiled `lean4export` with the audited release and exported
the 41 theorem names from Theorem16 and ScanMachine. The version 3.1.0
NDJSON stream had SHA-256
`e497f13ec82d3f775dc51265e7b5cf84e9b1adce7f86ed24f4cc719474615eb5`.
All 41 theorem names and all 6,989 reachable declaration names were
present. The export additionally contains 131 recursors and one quotient
declaration because the exporter emits complete packages. Both checkers
accepted the same 7,121 declarations.

* Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`,
  reported `Lean default kernel accepts the solution` with `--from-export`.
* Nanoda from the same installation reported `Checked 7121 declarations with no errors`.
  Its configuration rejected unlisted axioms, allowed just the three
  above and enabled the natural number and string extensions. The
  `nanoda_bin` binary SHA-256 was
  `85daddc584afe0d8fa28e18d4c566219bc3c8ddd8b0d43b90285a8f5b35faf2c`.
  The additional `leanchecker` binary SHA-256 was
  `30ef5b70a29002c8835d6a44979876daad8c75380b7a95c05720750f403a0092`.

The fresh runs still trust Lean's kernel and primitives. Nanoda provides
a separate implementation on the exported proof. It shares the export
boundary. These runs assume faithful tools, the release libraries and
the three logical axioms. They do not independently verify the compiler
binaries, exporter, machine hardware or the correspondence between the
informal statement and the checked declarations. Only the selected
closures were exported.

## Paper and finite checks

The [first reading](first-reading.md) records both PDF hashes.
I ran the transcription script against a temporary copy of the pinned
TeX. Each of `--print-lean`, `--print-visit` and `--print-chain`
matched the corresponding Lean source byte for byte.
The full `compare_manuscript.py` run also passed for 293 equations on
six tables and all 72 two-label instances of the five constraint forms.
It used the upstream parser and printer, distinct from the independent
decoder below. It reproduced the general visit term, two expanded examples
and seven query constructors. These checks concern the pinned TeX.
They are not an exhaustive comparison with the rendered PDF.

[Fixtures.lean](../../experiments/tsukada-independent/Fixtures.lean)
ran as an ordinary program on the rebuilt modules. It checked malformed
PCP inputs including a missing subtree and empty word, the valid empty
table, typed empty row lists, bad order, wrong head, unbound index,
truncation and both kinds of trailing bits on both formats. It also
checked shifting under a binder, legal η expansion and an illegal
contraction that would capture a variable. For the paper example it
decoded [0,1] and rejected a free variable, a wrong-type candidate
and an ill-typed application.

[finite.py](../../experiments/tsukada-independent/finite.py) independently
parses the two bit streams, checks types and closed arguments, rebuilds
the expected packed trees and evaluates example terms by lazy application.
It constructs the test terms by named binders resolved by scope. The
six pairs of streams have SHA-256
`0b263d48e5da74956696cf37aa6f8828293570fe6c88320a06c36b3c14dcba78`
including line endings. The final fixture run gave identical bytes.

| Tiles | Arity | Rows | Check beyond parsing, typing and packing |
| --- | ---: | ---: | --- |
| Empty | 5 | 42 | Constant one fails only row 1. The table has no index. |
| (0,0) | 9 | 45 | Exactly four of the 720 permutations pass for this six-site word. Each source permits either order of its two offsets. Repeating all four paths also passes. |
| (0,1) | 9 | 45 | The same aligned candidate fails only row 43. Any nonempty index list starts with different bits on the two tracks. |
| (0,00) | 11 | 47 | Negative by length for every nonempty list. No search inference. |
| (0,01),(10,0) | 17 | 52 | Witness for [0,1] passes both representations. |
| (1,1),(1,1) | 13 | 48 | Witness for [1,0,1] passes with duplicate tiles and reuse. |

The reversed visit on (0,0) failed rows 33, 39, 40, 41, 42 and 43.
The permutation check varies only the visit list with six labels fixed.
These computations test the statement and interfaces. They do not
establish general nonexistence or undecidability.

## Commands

Run from this branch with the base commit available. The following uses
the Darwin arm64 archive and checker paths used here. Check the release
digest for your platform if it differs. Use Python 3.13 for the paper
script. I used Python 3.9.6 for the build and dependency walk, and
Python 3.13 for the finite checker and export driver. Use a fresh private
directory for each run.

```sh
set -eu
E="$PWD/experiments/tsukada-independent"
A=$(mktemp -d /tmp/tlca21-recheck.XXXXXX)
pin=c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0
url=https://github.com/agent-tsukada/hom-lean.git
other="$HOME/.local/share/lean/4.36.0"
export LEAN_NUM_THREADS=1 RAYON_NUM_THREADS=1
git ls-remote --symref "$url" HEAD
git clone --depth 1 --no-tags "$url" "$A/upstream"
# If HEAD has moved, fetch the pin and detach in this private clone.
if test "$(git -C "$A/upstream" rev-parse HEAD)" != "$pin"; then
  git -C "$A/upstream" fetch --depth 1 origin "$pin"
  git -C "$A/upstream" checkout --detach "$pin"
fi
git -C "$A/upstream" fsck --full
git -C "$A/upstream" rev-parse HEAD 'HEAD^{tree}'
curl -fsSL "https://codeload.github.com/agent-tsukada/hom-lean/tar.gz/$pin" -o "$A/hom.tar.gz"
curl -fsSL https://github.com/leanprover/lean4/releases/download/v4.34.1/lean-4.34.1-darwin_aarch64.tar.zst -o "$A/lean.tar.zst"
(
  cd "$A"
  echo '65f22a4f047738ec742667b3247e836a86ebf06eabc12655c3dee00637e37866  lean.tar.zst' | LC_ALL=C shasum -a 256 -c -
  mkdir tool
  tar -xf lean.tar.zst --strip-components=1 -C tool
)
python3 "$E/build.py" "$A/upstream" "$A/hom.tar.gz" "$A/tool" "$A/build"
python3 "$E/closures.py" "$A/build" "$A/tool"
cmp "$A/build/closures.json" reviews/tsukada-independent/closures.json
(
  cd "$A/build"
  for mod in Theorem16 ScanMachine Axioms; do
    env -i LEAN_NUM_THREADS=1 LEAN_SYSROOT="$A/tool" LEAN_PATH="$A/build/obj" \
      PATH="$A/tool/bin:/usr/bin:/bin" HOME="$A/build" TMPDIR="$A/build" \
      "$A/tool/bin/leanchecker" --fresh -v "$mod"
  done
)
```

For the external check use the [pinned lean4export](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680).
[recheck.py](../../experiments/tsukada-independent/recheck.py) checks
both Lean source hashes before running the exporter.

```sh
rev=076e8e57707e813375e8f9da8bf989799ace9680
curl -fsSL "https://codeload.github.com/leanprover/lean4export/tar.gz/$rev" -o "$A/export.tar.gz"
mkdir "$A/exp"
for f in Export.lean Main.lean; do
  tar -xOf "$A/export.tar.gz" "lean4export-$rev/$f" > "$A/exp/$f"
done
python3.13 "$E/recheck.py" "$A/build" "$A/tool" "$A/exp" "$other"
```

For the finite tests and the paper comparison, use the same freshly
built modules. The paper script runs on copies outside the clone.

```sh
export LEAN_SYSROOT="$A/tool" LEAN_PATH="$A/build/obj" HOM_BUILD_DIR="$A/build/obj"
export PATH="$A/tool/bin:$PATH" TMPDIR="$A/build" PYTHONDONTWRITEBYTECODE=1
lean -j1 -M 1600 --run "$E/Fixtures.lean" > "$A/samples"
LC_ALL=C shasum -a 256 "$A/samples"
python3.13 "$E/finite.py" "$A/samples"
mkdir "$A/transcript"
git -C "$A/upstream" archive HEAD -- '*.py' 'paper/*.tex' 'Manuscript/*.lean' 'PrintSystem.lean' |
  tar -xf - -C "$A/transcript"
(
  cd "$A/transcript"
  python3.13 compare_manuscript.py --print-lean > "$A/templates"
  python3.13 compare_manuscript.py --print-visit > "$A/visits"
  python3.13 compare_manuscript.py --print-chain > "$A/chain"
  cmp "$A/templates" Manuscript/Templates.lean
  cmp "$A/visits" Manuscript/StructuralRows.lean
  cmp "$A/chain" Manuscript/ChainDisplay.lean
  python3.13 compare_manuscript.py
)
```

**Scope.** While the audit ran, main advanced to
`947cac02b4c1243a24502b100711f39eeb9ccf7e`. Only the top-level README
changed in that comparison. The base checkout has no `research/registry.json` or
`scripts/reproduce.py`. The checks above target the actual proof and
transfer. I did not run the unrelated 4.33.1 library and queue workflows,
regenerate their reports, or audit all later scan extensions.
