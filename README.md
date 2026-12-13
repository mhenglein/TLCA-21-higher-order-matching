# TLCA 21. Higher-order matching with many atoms

[Paweł Urzyczyn’s question](https://tlca.di.unito.it/opltlca/opltlcasu28.html) asks if higher-order matching remains decidable with arbitrarily many base types.

[Working paper (PDF)](paper/paper.pdf) · [Editable LaTeX](paper/paper.tex) · [Checked results](results/verification.json)

**Partial verification on 13 December 2026.** Lean verifies a terminating decision procedure for inputs meeting an explicit condition on binder types. It covers all unknowns of order at most four with arbitrary constants, and some types at every higher order. At unrestricted order, the search eventually finds a witness for every solvable input. We lack a general rule for when to stop on negative inputs.

In a simple test the unknowns must encode one base type into a distinct one and decode it again. The identity is impossible through a one-element intermediate type when the original has two values. Collapsing the atoms makes the identity work. The [worked proof](research/proof.md) starts there.

* [Question and input conventions](research/problem.md)
* [Mathematical proof, examples and remaining step](research/proof.md)
* [Proof through fourth order](research/fourth.md)
* [Finite tests and their limits](research/observations.md)
* [Why arbitrary rigid constants are allowed](research/rigid.md)
* [Audit of Stirling, the printed bound and retractions](research/stirling.md)
* [References and search limits](research/sources.md)
* [Current state](STATE.md) and [independent internal review](reviews/2026-12-13.md)

Vincent Padovani proved fourth-order decidability in 2000. Colin Stirling states the many-atom extension in 2009 and explains it in §6.5 of a longer manuscript. This project separates that attribution from the progress on formal verification. No novelty or open-status claim.

## Build the paper

Install Tectonic 0.17.0 and Python 3. The single LaTeX file includes the bibliography and all local definitions. Run from the repository root.

```sh
python3 -B scripts/paper.py
python3 -B scripts/paper.py --offline --verify
```

The first command builds in a new directory and writes `paper/paper.pdf`. Tectonic may download standard TeX resources. The second uses the local cache and checks a new build byte for byte against the PDF. On a fresh checkout use `python3 -B scripts/paper.py --verify` to compare directly with the published file.

## Reproduce the Lean checks

The paper links to the [verified Lean revision](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/6703f8031ca73c0fa8006dfee11a05852c24df78).

With Python 3 and the [pinned Lean compiler](formal/lean-toolchain) on PATH, run these commands here.

```sh
python3 -B scripts/check.py
sh scripts/examples.sh
```

The first command runs every required check. The second prints just the executable examples after a clean build. Third-party PDFs are excluded. [Source links](research/sources.md) and [checksums](sources/SHA256SUMS) are provided for reference.

The Lean development imports only `Init` and local modules. The check starts in a new build directory under `work/`, verifies the compiler revision, compiles with warnings as errors, checks the [exact axiom sets](formal/axioms.json) and calls the bundled `leanchecker --fresh` on an aggregate import. [Verification report](results/verification.json). The fresh replay uses Lean's own kernel. It is independent of stale build objects.

The [executable examples](scripts/Smoke.lean) run two tiny decisions with each of three algorithms. They test the fourth-order example at depths 0 to 2. Then they print depth-0 to depth-3 searches for a higher-order rigid constant, the two-sort projection, a fresh-probe test, an impossible retraction and its atom-erased counterpart. The two normal codes should agree. The last two lines report four distinct binder IDs and a successful canonical interpolation test. Finite function enumeration is intended as a proof of computability. Its full bound is very expensive even for small examples.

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
| [Expense](formal/Expense.lean) | `within` derives a finite search bound from a bound only on nested function binders. |
| [Fourth](formal/Fourth.lean) | `solveFourth_iff` proves decidability up to order four. `fifth_outside` and `fifth_yes` give the next limit of the criterion. |
| [Obstruction](formal/Obstruction.lean) | `necessary` gives a lower bound for independent function inputs at a fixed target. |
| [Probes](formal/Probes.lean) | `finite_tests` bounds the number of positive tests needed to replace one closed term. |
| [Uniform](formal/Uniform.lean) | `preserve_layer` preserves all successful tests with a single cut. |
| [InterpolationBound](formal/InterpolationBound.lean) | `decision` assumes a computable bound for the finite test lists. This premise remains unproved. |
| [Counting](formal/Counting.lean) and [Levels](formal/Levels.lean) | `unique` and `count_test` check the canonical solution and count distinct binders along its path. |
| [Stress](formal/Stress.lean) | `unrankable` and `loop_yes` exhibit a solvable problem outside the original rank criterion. `semantic_false_positive` rules out unconstrained function tables as witnesses. |
| [Retraction](formal/Retraction.lean) | `retract_iff` gives the simple retraction reduction under the stated parameter convention. |

The development, tests and notes were produced with Codex. Two other AI agents reviewed the mathematics and the Lean sources separately. [Review notes](reviews/2026-12-13.md) explain the limits of those checks. No external peer review has been obtained.
