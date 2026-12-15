# Replaying the independent order-five queue proof

[Paper](../../paper/queue-five.pdf) · [LaTeX](../../paper/queue-five.tex) · [Source ZIP](../../paper/queue-five-source.zip) · [Theorems](result.md) · [Internal review](../../reviews/queue-five.md) · [Issue 5](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/5)

**Scope.** The [closed and open equivalences](QFEquation.lean#L100)
and [pure equivalence](QFBounds.lean#L86) hold for every finite binary
controller with an initial state. The [printer](QFPrinter.lean#L94)
and [machine argument](QFMachine.lean#L37) rule out a decider.
The [promise](QFBounds.lean#L69) uses a single order-five unknown,
constant-free inputs over one atom and Church two. The
[printed occurrence count](QFOccurrences.lean#L86) grows with the
number of states. There is no restriction on duplication by a
candidate. The one-occurrence problem has a
[separate proof](../once_five/boundary/README.md).

## Reproduce

Use Python 3.12 and the [Lean 4.36.0 release](../../lean-toolchain),
commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The same bin directory must
contain `lean`, `leanchecker`, `leanexport` and `nanoda_bin`.
Leave Python assertions enabled. From the repository root or the
unpacked ZIP run

```sh
lean --version
python3 -B scripts/reproduce.py queue-five
```

The [driver](../../scripts/reproduce.py) builds serially from source
in private temporary directories. The proof needs only Lean's core
and local modules. There is no Lake dependency, downloaded proof or
build cache. The driver includes these steps.

1. [verify.py](verify.py) builds the import closure of [QFControls](QFControls.lean)
   with warnings as errors. It checks every explicit local theorem
   or lemma against [axioms.json](axioms.json), replays imports with
   `leanchecker --fresh` and runs [the examples](../../experiments/queue_five/Recover.lean).
   It prints six public inputs for [a Python decoder](../../experiments/queue_five/check_bits.py)
   to compare against separately constructed equations.
2. [export.py](export.py) builds again and exports the requested
   theorem roots and dependencies. It checks the inventory, then
   gives the same export to `leanchecker --from-export` and Nanoda.
3. [check.py](check.py) checks the separate [closed-register lemmas](Closed.lean).
   Eight Python scripts run the [current](open_checks.md#finite-checks-of-the-ordinary-definitions)
   and [earlier](checks.md#finite-checks) finite controls, including
   [two weakened tests](word.md#two-ways-to-break-the-read-test).
   The failed closed-register approach supplies no premise of the
   new reduction.

For the paper use Tectonic 0.17.0. Its bibliography is inline.
The following commands build the PDF, recreate the ZIP and compare
the archive against the source. Add `--offline` to the paper
command when TeX resources are cached.

```sh
python3 -B scripts/paper.py --only queue-five
python3 -B research/queue_five/bundle.py
python3 -B research/queue_five/bundle.py --verify
```

In a checkout, `python3 -B scripts/paper.py --only queue-five --verify`
compares a clean PDF with the published copy. The archive has fixed
metadata and includes `BUILD.txt` and `SHA256SUMS`. In GitHub Actions,
**Verify Lean proofs** compares the ZIP with the sources and checks
the checkout directly. For a separate replay of order five from an
isolated extraction, run that workflow with the ZIP option enabled.

## Evidence on the combined tree

The [released worker tree](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/5fd747b6ecabfba837c080f3801f2ff7930b7bc5)
was combined with [main](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/e225bdb003e510c7694cd512cb30223c5c45ed89).
The [first integration run](https://github.com/mhenglein/TLCA-21-higher-order-matching/actions/runs/49664109616)
on [5f7f75a25a53bf81e1765d629c52b882011d92ec](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/5f7f75a25a53bf81e1765d629c52b882011d92ec)
passed on 15 December 2026 with Python 3.12 and Lean 4.36.0 on Linux.
It recorded each theorem's axiom set. The
[pinned proof revision](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/3a280d3f05975c90a066ef2f1a9f0a93ce415643)
adds an exact comparison with that inventory and the one-command replay.
It leaves every Lean file unchanged. The
[second clean run](https://github.com/mhenglein/TLCA-21-higher-order-matching/actions/runs/49666731022)
passed on that pinned revision. It checked the 413 exact axiom sets
and reproduced both the source and export hashes below. The earlier
queue, library, examples and dependency tests passed in both runs.

| Check | Evidence |
| --- | --- |
| Compilation | 66 modules, all 40 `QF*.lean` files and [26 local dependencies](open_checks.md#lean). No compiler warnings |
| Axiom audit | 413 declarations. 89 use no axioms, 61 only `propext`, 44 only `Quot.sound`, 123 both, and 96 these two plus `Classical.choice` |
| Fresh kernel | `leanchecker --fresh -v Replay` importing `QFControls` passed |
| Export | Format 3.1.0, all 413 theorem names present. Lean accepted it and Nanoda checked 5,156 declarations |
| Typed examples | 21 passed. The [unbounded negative controls](QFControls.lean#L43) are separate theorems |
| Printed inputs | All [six word hashes](open_checks.md#executable-checks-on-the-printed-syntax) unchanged. 16,816,154 bits, 302 rows and 924,860 compared normal-form tokens |
| Finite checks | All eight passed. 1,799 word tests and 11,740 candidate tests including 610 successes. Local Python 3.12.5 also passed |
| Earlier results | 15 separate closed-register declarations, 1,908 earlier queue declarations and 4,373 exact library checks in 804 modules. Fresh kernel replays passed |

The three decision theorems, the two general solution equivalences,
the pure equivalence and the printer each use exactly
`propext`, `Quot.sound` and `Classical.choice`. The shape and
occurrence theorems use just `propext` and `Quot.sound`.

The source digest is `9a35ac5aba511264a6b415aeec418c5e3fef0e505df2db422781d3357128b53e`.
In dependency order, hash each module name, one zero byte and the
binary SHA-256 of the Lean source into a single SHA-256. The first
Linux export has SHA-256 `ecc1b7a418372a8963c3b226bacf30908657732e3a1743afdc1feee7f4b78bdb`.
The two weakened tests were added after the pinned proof run. They
passed separately with Python 3.12.5 and are in the current replay.
The [worker receipt](open_checks.md) records the prior code,
4.33.1 build and separate 4.36.0 export with deprecations.
Its count of 5,159 declarations refers to that older export.

## Limits

The proof covers arbitrary legal solutions. The finite checks alone
give no completeness claim. The additional kernel checks the exported
objects, sharing the exporter with Lean. Internal AI reviews are
documented separately. No external peer review is claimed.
The word and field tests use open functions. They do not rehabilitate
the [closed-register design](README.md#closed-registers-need-order-four-in-the-direct-queue-protocol).
A further question is how many of the printed rows can be removed
while preserving the same equivalence.
