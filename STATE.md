# State on 13 December 2026

This checkpoint records a partial verification. Work on the unrestricted theorem continues.

## Established in this checkout

* [Input and equality conventions](research/problem.md). Positive simply typed matching, rigid atoms indexed by natural numbers, unlimited typed rigid constants, a closed target and capture-free simultaneous substitution. A pure closed, finite-signature solver would be a different contract.
* [Lean checks](results/verification.json). A clean run checked 21 Lean modules and the exact axioms of 154 named theorems, ran the executable examples and passed the bundled kernel's fresh replay. See [verification script](scripts/check.py). Source digests identify the checked tree.
* [Proof](research/proof.md). Conversion, unrestricted positive semidecision, a target-specific finite model, and termination with soundness and completeness for a fixed set of typing judgements. `height_iff` decides existence of a long solution over the restricted alphabet with a specified lambda height, without bounding application chains in the specification. `solveRanked_iff` discharges coverage if the input types satisfy the atom inequalities. `solveLow_iff` handles unknowns of order at most 3 and input constants of order at most 2.
* [Rigid layer proof](research/rigid.md). `solveFlexible_iff` assumes a supplied rank function satisfying inequalities only for the unknowns. `solveThird_iff` handles unknowns up to order 3 with arbitrary constants. `still_outside` rules out simply applying that theorem to every fourth-order input.
* `Interpolation.canonical_iff` proves the canonical packing step. `retract_iff` proves the simple retraction equation in the formal parameter convention. [Stirling audit](research/stirling.md) distinguishes the versions, the external probe restriction, simple and polymorphic retractions, and #17.
* [Review](reviews/2026-12-13.md). Independent internal review of the mathematics and Lean, with further review needed after any change to the main result. No external review.

## Missing theorem

Produce an **effective** b : Problem → Nat and a proof of `∀ P, Solvable P → HasHeight P (b P)`, or give another complete decision algorithm. The current `height_decision` is an implication. A proof using an abstract bound, classical solvability test, or noncomputable witness selection cannot supply the executable decision requested. The unrestricted statement has not been formally verified here.

The all-order risk is repeated use of variables that can introduce new binders of the same result type. [Stress.lean](formal/Stress.lean) rules out relying on one numeric rank per atom in general. Its semantic false positive also rules out deciding solely by all function assignments in the target model.

## Next work

1. Bound the contribution of ordinary heads. They can pass their argument to the result and leave no printed head. The rigid-layer proof cannot charge for this step. Check candidate deletion rules against assignments that both forward and inspect their arguments.
2. Formalize the symmetric game of Stirling's longer manuscript. For the unrestricted route, target only the bound on nesting of the lambda blocks needed by one canonical solution. Check that copying preserves types, binders and canonical shape, and that the extraction remains consistent when plays share subterms. Follow §6.5 for changes of atom and probes. Do not import the numerical bound as an axiom.
3. Keep the failed shortcuts as regression tests. Recheck all source digests and seek a second mathematical and Lean review after deriving coverage.
