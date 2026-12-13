# TLCA 21. Higher-order matching with many atoms

[Paweł Urzyczyn’s question](https://tlca.di.unito.it/opltlca/opltlcasu28.html) asks if higher-order matching remains decidable with arbitrarily many base types.

**Partial verification on 13 December 2026.** Lean verifies a terminating decision procedure for inputs meeting an explicit condition on binder types. It covers all unknowns of order at most three with arbitrary constants, and some types at every higher order. For unrestricted matching it verifies every positive answer, with no general stopping rule yet for negative instances.

In a simple test the unknowns must encode one base type into a distinct one and decode it again. The identity is impossible through a one-element intermediate type when the original has two values. Collapsing the atoms makes the identity work. The [worked proof](research/proof.md) starts there.

* [Question and input conventions](research/problem.md)
* [Mathematical proof, examples and remaining step](research/proof.md)
* [Why arbitrary rigid constants are allowed](research/rigid.md)
* [Audit of Stirling, the printed bound and retractions](research/stirling.md)
* [References and search limits](research/sources.md)
* [Current state](STATE.md) and [independent internal review](reviews/2026-12-13.md)

Colin Stirling states the many-atom extension in 2009 and explains it in §6.5 of a longer manuscript. This project separates that attribution from the progress on formal verification. No novelty or open-status claim.

## Reproduce

With Python 3 and the [pinned Lean compiler](formal/lean-toolchain) on PATH, run these commands here.

```sh
python3 -B scripts/check.py
sh scripts/examples.sh
```

The first command runs every required check. The second prints just the executable examples after a clean build. Third-party PDFs are excluded. [Source links](research/sources.md) and [checksums](sources/SHA256SUMS) are provided for reference.

The Lean development imports only `Init` and local modules. The check starts in a new build directory under `work/`, verifies the compiler revision, compiles with warnings as errors, checks the [exact axiom sets](formal/axioms.json) and calls the bundled `leanchecker --fresh` on an aggregate import. [Verification report](results/verification.json). The fresh replay uses Lean's own kernel. It is independent of stale build objects.

The [executable examples](scripts/Smoke.lean) run two tiny decisions with each of two algorithms. Then they print depth-0 to depth-3 searches for a higher-order rigid constant, the two-sort projection, a fresh-probe test, an impossible retraction and its atom-erased counterpart. The final two lines should show the same normal code. Finite function enumeration is intended as a proof of computability. Its full bound is very expensive even for small examples.

## Main declarations

| File | Claim |
| --- | --- |
| [Normal](formal/Normal.lean) | `check_iff` decides syntactic beta-eta conversion. |
| [Search](formal/Search.lean) | `eventually` proves unrestricted positive semidecision. A bounded miss means unknown. |
| [Interpolation](formal/Interpolation.lean) | `canonical_iff` proves the single-unknown reduction. `ignoring` shows why the restriction matters. |
| [FiniteModel](formal/FiniteModel.lean) | `separates` recognizes the target with a finite model. |
| [Decide](formal/Decide.lean) | `solveIn_iff` decides existence inside a finite set of typing judgements. |
| [Binders](formal/Binders.lean) | `height_iff` decides the reduced-alphabet problem for a given lambda-nesting limit. |
| [Rank](formal/Rank.lean) | `solveRanked_iff` and `solveLow_iff` prove coverage under checked mathematical hypotheses. |
| [Rigid](formal/Rigid.lean) | `solveFlexible_iff` and `solveThird_iff` remove the order restriction on all constants. |
| [Stress](formal/Stress.lean) | `unrankable` and `loop_yes` exhibit a solvable problem outside the criterion. `semantic_false_positive` rules out unconstrained function tables as witnesses. |
| [Retraction](formal/Retraction.lean) | `retract_iff` gives the simple retraction reduction under the stated parameter convention. |

The development, tests and notes were produced with Codex. Two other AI agents reviewed the mathematics and the Lean sources separately. [Review notes](reviews/2026-12-13.md) explain the limits of those checks. No external peer review has been obtained.
