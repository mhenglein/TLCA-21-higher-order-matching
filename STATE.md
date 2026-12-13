# State on 13 December 2026

The [first GitHub checkpoint](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/e1af8fb8daf21417a08f66f96da215bd6f3a34ec) covers order three. This version covers order four. Work on the unrestricted theorem continues.

## Publication task

For this and every later paper update, keep editable LaTeX and its matching compiled PDF on the public default branch. Include all local build inputs, a reproducible build command and direct README links. Before calling a publication complete, build from clean sources, inspect the PDF and verify the files, links and commit on GitHub. Keep the research status and attribution in sync. Only this project's own material belongs in the repository.

The [working paper](paper/paper.pdf) and [editable source](paper/paper.tex) cover the established bounds, two checks on the interpretation of Stirling's proofs and the remaining steps. The underlying all-order research goal remains active.

## Established in this checkout

* [Input and equality conventions](research/problem.md). Positive simply typed matching, rigid atoms indexed by natural numbers, unlimited typed rigid constants, a closed target and capture-free simultaneous substitution. A pure closed, finite-signature solver would be a different contract.
* [Lean checks](results/verification.json). A clean run checked 39 Lean modules and the exact axioms of 287 named theorems, ran the executable examples and passed the bundled kernel's fresh replay. See [verification script](scripts/check.py). Source digests identify the checked tree.
* [Proof](research/proof.md). Conversion, unrestricted positive semidecision, a target-specific finite model, and termination with soundness and completeness for a fixed set of typing judgements. `height_iff` decides existence of a long solution over the restricted alphabet with a specified lambda height, without bounding application chains in the specification. `solveRanked_iff` discharges coverage if the input types satisfy the atom inequalities. `solveLow_iff` handles unknowns of order at most 3 and input constants of order at most 2.
* [Rigid layer proof](research/rigid.md). `solveFlexible_iff` assumes a supplied rank function satisfying inequalities only for the unknowns. `solveThird_iff` handles unknowns up to order 3 with arbitrary constants. `still_outside` rules out simply applying that theorem to every fourth-order input.
* [Ground-variable proof](research/fourth.md). `solveFourth_iff` handles all unknowns up to order 4 with arbitrary constants. `solveFunctions_iff` works at arbitrary order under a supplied rank condition which counts only function binders.
* [Positive tests](research/observations.md). A bounded number of successful tests controls replacement of an individual solution component. A single cut suffices for all of them. Full independent dependence on function variables can still grow without bound.
* [Counting test](research/stirling.md#counting-variable-occurrences-on-a-path). The canonical solution of a family of interpolation problems is unique. Its level-three occurrences can all have distinct binders.
* `Interpolation.canonical_iff` proves the canonical packing step. `retract_iff` proves the simple retraction equation in the formal parameter convention. [Stirling audit](research/stirling.md) distinguishes the versions, the external probe restriction, simple and polymorphic retractions, and #17.
* [Review](reviews/2026-12-13.md). Independent internal review of the mathematics and Lean, with further review needed after any change to the main result. No external review.

## Missing theorem

Produce an **effective** b : Problem → Nat and a proof of `∀ P, Solvable P → Ground.Affordable P (b P)`, or give another complete decision algorithm. The current `Ground.expense_decision` is an implication. It suffices to count only lambdas binding arrow types. A proof using an abstract bound, classical solvability test, or noncomputable witness selection cannot supply the executable decision requested. The unrestricted statement has not been formally verified here.

The all-order risk is repeated use of variables that can introduce new binders of the same result type. [Fourth.lean](formal/Fourth.lean) exhibits a solvable fifth-order input which fails the current rank criterion. The semantic false positive in [Stress.lean](formal/Stress.lean) also rules out deciding solely by all function assignments in the target model.

## Next work

1. Test a corrected path count using the number of actual introducing occurrences at the preceding level. Distinguish repeated binders from distinct binders with a common ancestor. Bound the contribution of ordinary heads that introduce function binders. They can pass their argument to the result and leave no printed head. The rigid-layer proof cannot charge for this step. Check candidate deletion rules against assignments that both forward and inspect their arguments.
2. Formalize the symmetric game of Stirling's longer manuscript. For the unrestricted route, target only the bound on nesting of the lambda blocks needed by one canonical solution. Check that copying preserves types, binders and canonical shape, and that the extraction remains consistent when plays share subterms. Follow §6.5 for changes of atom and probes. Do not import the numerical bound as an axiom.
3. Keep the failed shortcuts as regression tests. Recheck all source digests and seek a second mathematical and Lean review after deriving coverage.
