# Worker evidence for the order-five equation

These are the historical checks before integration. Use
[the current instructions](integration.md) for Lean 4.36.0 on both
builds and the pinned axiom inventory.

[Verified source f33e42d](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/f33e42d2664c7c6ca26928ed1d968eecb2e30f5e)
on `codex/tlca21-queue-five`, based on
[2383660](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/2383660b3492d17202fb7bb29f25ed88eeb00b0e).
Checks of the order-five proof ran from that clean committed tree
on 15 December 2026. The earlier finite controls have their own
revision below.
No shared build output is used. The commands run in sequence at the
repository root. Use the project pin for `lean` and Python 3.12.5 for
these checks. The alternate export needs the indicated 4.36.0
distribution with `leanexport` and `nanoda_bin`.

```sh
export LEAN_NUM_THREADS=1
python3 -B research/queue_five/verify.py --examples
python3 -B research/queue_five/export.py /path/to/lean-4.36.0/bin
python3 -B experiments/queue_five/open_word.py
python3 -B experiments/queue_five/queue_rows.py
python3 -B experiments/queue_five/adversary.py
python3 -B experiments/queue_five/sweep.py
```

## Ordinary argument

[Result and theorem map](result.md), [equation](protocol.md),
[field proof](fields.md), [references](extraction.md#4-references),
[word proof](word.md) and [printer](machine.md). The earlier
[closed-register obstruction](README.md) is a separate investigation.
Neither its compression claim nor the first tandem-duplication
argument in [extraction](extraction.md) enters the order-five proof.

## Lean

**PASS.** [verify.py](verify.py) built 66 modules from copied source,
using Lean 4.33.1 revision `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`,
`-j1`, warnings as errors and an empty private output directory.
The source digest was
`8a8f693dfc20195ad0e3d2ea44d7256920f8fed4eb968c57d6db48f58bc1cb2e`.
For each module in the script's dependency order the digest reads
the module name, a zero byte, and the binary SHA-256 of the source
into another SHA-256. The root is [QFControls](QFControls.lean).
All 40 `QF*.lean` files are in this closure. The 26 existing modules
are as follows, in dependency order.

```text
AdvQueueMachine AdvRun AdvCompute AdvGraph Syntax Semantics Normal
Generate Support Search AdvCounter AdvTraceWord AdvProbeIterator
AdvGate AdvGateForce AdvRecipe AdvCode AdvQuote AdvLoad AdvTreeMove
AdvTreeEscape AdvTreeState AdvTreeBits AdvRegular AdvMulti AdvTape
```

The source inventory and `#print axioms` cover 413 named local theorem
declarations, including those with attributes. The union of the axiom
sets is `Classical.choice`, `Quot.sound` and `propext`. The count covers explicit source declarations and excludes
automatically generated declarations. The proof dependencies of the exported statements
were checked too.

[QFControls](QFControls.lean) proves impossibility for **all** open
solutions on the empty board, unreachable stop and wrong-bit
controllers. It proves pure solvability for immediate acceptance,
a nonzero accepting start and the forced pair. The proofs use no
depth or search bound. [QFMachine](QFMachine.lean) includes the
tape reduction and diagonal. [QFRecover](QFRecover.lean) covers
arbitrary solutions and the exact log image. [QFStable](QFStable.lean)
proves independence of all further substitutions for an open solution
and an exact test for any given open assignment. No finite example is
a premise of these general theorems.

## Fresh replay

* **PASS** with the pinned `leanchecker --fresh -v Replay` after
  the build above. The root imports `QFControls`. This is a
  separate kernel replay of the import closure.
* **PASS** with [export.py](export.py), a second fresh serial build
  on Lean 4.36.0 revision `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`.
  It gave 65 deprecation warnings. The pinned build gave none.
  `lean4export` 3.1.0 emitted all 413 requested statements with
  their dependencies. The inventory found the same three axioms.
  Export SHA-256 was
  `4f9329e9fcee3076822ec26de484d233b5235b01bb5d1230e1198479cf448090`.
* **PASS** for Lean's default kernel reading that export and for
  Nanoda checking 5,159 declarations in the same stream. Only the
  three named axioms were permitted. The two checks share the
  exporter. Nanoda gives an independent kernel check of the
  selected proof objects. Human review of definitions is separate.

## Executable checks on the printed syntax

**PASS** for all 21 [Lean examples](../../experiments/queue_five/Recover.lean).

* An open solution has a free tag on a mixed branch. Its two
  instances have different normal forms and recover the same log.
  A bare variable fails the open test. It admits two solving
  instances that recover different logs.
* Construction rejects a nonfinal stop, an empty get, a pending put
  and two reversed reads. Immediate acceptance, the forced pair
  and `put 0, put 1, get 0, get 1` round-trip from the action log
  through a closed pure witness of peak five.
* Six substitutions fail. They use a rigid operation, a rigid
  ground result, an unreachable stop, the wrong bit, a skipped
  tag and a captured end with the wrong field.
* Three positive terms use a captured end with the older field,
  a skipped move, and a literal put/get. Their recovered logs are
  empty, empty, and `put 1, get 1`. Each also passes with an open
  redex of peak seven using a parameter with a second atom.

The mixed tag and the positives in the last group use the complete product
in open form. The last three also use the closed product. All closed
examples that give a candidate are checked by individual factors.
The open assignments also use `testOpenRows`.
[QFDelay](QFDelay.lean) proves agreement of the delayed normalizer
with `Matching.nf` for any typed term. It proves that a closed
assignment passes its factor test exactly when it solves the
equation. These executions are finite checks, separate from
the theorem and kernel audits.

**PASS** for [Emit.lean](../../experiments/queue_five/Emit.lean)
and [check_bits.py](../../experiments/queue_five/check_bits.py).
The only output exchanged was one prefix word per controller,
stored with one ASCII 0 or 1 per bit and no newline.
Python decoded the context, types and terms, checked application
types, free variables, every atom, absence of constants, peaks,
the exact target, multiplications and single occurrence per row.
It compared every open row up to beta normalization and binder
renaming to a separate [typed construction](../../experiments/queue_five/equation.py).
Finally it evaluated one candidate per instance against both the
product and its factors. This covers 16,816,154 bits, 302 rows and
924,860 compared normal-form tokens. These are the file hashes.

| Controller | Bits | Rows | Tokens | SHA-256 |
| --- | ---: | ---: | ---: | --- |
| empty | 980503 | 45 | 60636 | `da58e1d97dfb0118bcfd04f23b150ba55234f113942b262c87c1a9f5667c83d2` |
| immediate | 1021159 | 45 | 62744 | `d966175de056eab07030202567c98ab4a8fc62858bec7c0d9812c603e8a6ddfc` |
| unreachable | 2196791 | 49 | 127456 | `b58182fa9affb7fcfb6069914681b3fff71e4e6a72c96f99a94e8b1466683f7c` |
| nonzero | 2196791 | 49 | 127468 | `f60ea1019a65c0af44a4f45622595f208a3ceaf99e7d28e671e58e1a69e37761` |
| wrong | 5210455 | 57 | 273278 | `102b5b1d4438eb99fe2aa1df733b3cbee4e89fc077a02a2713b550425e8c9a8c` |
| pair | 5210455 | 57 | 273278 | `23b893c3851ad09790dcae3996c3cbf6630989b1785f08c05a2d336896f7fe66` |

## Finite checks of the ordinary definitions

* **PASS** for [open_word](../../experiments/queue_five/open_word.py).
  The marker evaluation agreed with the explicit count product for
  all 1,799 reference words of length at most five over each
  alphabet of size zero through four. The only hits were the
  increasing lists containing every name once.
* **PASS** for [queue_rows](../../experiments/queue_five/queue_rows.py).
  The first interface admits a fake unit with no operations.
  The literal tests cover empty, pending, mismatched, duplicated,
  combined and reordered reads. One address with a nontrivial
  unused branch passes. That early interface by itself is unsound.
* **PASS** for [adversary](../../experiments/queue_five/adversary.py).
  In the final protocol the empty-board ground candidate failed
  all 45 rows. The isolated stop missed only the initial state.
  The wrong-bit sequence missed only the written data colour.
  A skipped move and unused malformed arguments can pass.
  A hidden stop, incompatible frame choices, a local tag and a
  repeated tag failed. The [earlier exposed-register controls](checks.md)
  still admit the bypass on all 44 of their rows. Those tests and
  the separate 15-theorem closed-register replay were rerun at
  [124034d](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/124034dd7a0aaf21326e0e6b5d145943225cc813)
  with Python 3.9.6. Their sources are unchanged.
* **PASS** for [sweep](../../experiments/queue_five/sweep.py).
  Direct [syntax inspection](../../experiments/queue_five/readback.py)
  and [typed head reduction](../../experiments/queue_five/stlc.py)
  agreed on structure and on full success. Every success was also
  checked against the product. Structural tests can stop at the
  first failure. The evaluator caps at two ticks for a row and
  three for the product, above the required observations. The
  first three sets enumerate specific families. The last four
  use Python `Random(521215)` in the order shown.

| Candidate family | Cases | Structural successes | Solutions |
| --- | ---: | ---: | ---: |
| Common field words, at most three moves and word length two | 6030 | 485 | 298 |
| Independent earlier frames in a fixed two-move chain | 1296 | 1 | 1 |
| Reference trees in the get | 1014 | 432 | 3 |
| Sampled, one state | 1600 | 225 | 220 |
| Sampled, unreachable | 600 | 85 | 0 |
| Sampled, forced pair | 600 | 90 | 88 |
| Sampled, wrong bit | 600 | 76 | 0 |
| **Total** | **11740** | **1394** | **610** |

## Failed attempts and limits

* The early eager word evaluator, strict normalizer and two
  oversized rejected products gave incomplete runs. The strict
  normalizer reached the 18-second CPU limit. A 60-second retry
  still left the forced rows unfinished. The interpreter reached
  its stack limit on two negative products with the delayed
  evaluator. See [the work log](formal_route.md). No timeout or
  overflow was counted as rejection. The delayed and factor
  theorems justify the replacement checks above.
* An earlier source scan missed five declarations prefixed with
  `@[simp]`. The revised scan checks each theorem line and fails on
  an unrecognized form. All reported final counts use that scan.
  An incremental build at [a609c94](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/a609c943cb352214cd94af29b8eb2912d01804d3)
  missed a name clash with the existing printer. Fresh compilation
  caught it. [124034d](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/124034dd7a0aaf21326e0e6b5d145943225cc813)
  renamed the helper and passed both fresh builds. Adding the open
  stability result at `f33e42d` changed the theorem inventory.
  Both builds, the complete export and the examples were run again.
  All six emitted words retained the same hashes.
* **NOT RUN** for integration on main, whole-repository checks
  and independent human review. No `scripts/reproduce.py` is present
  at the base. All work remains within the two issue directories.
  The proofs make no claim about one occurrence, and none of the
  finite enumerations covers arbitrary replacements.
