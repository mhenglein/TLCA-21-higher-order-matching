# TLCA 21. Higher-order matching with many atoms

**[Matching bounds and partial verification (PDF)](paper/paper.pdf)** · [LaTeX](paper/paper.tex) · [Lean proofs](formal) · [Verification report](results/verification.json)

**[Audit of Stirling’s proof (PDF)](paper/audit.pdf)** · [LaTeX](paper/audit.tex) · [Source notes](research/stirling.md)

[Paweł Urzyczyn asked](https://tlca.di.unito.it/opltlca/opltlcasu28.html) whether higher-order matching stays decidable with arbitrarily many base types. [Colin Stirling](https://lmcs.episciences.org/757/pdf#page=3) states that it does. [Vincent Padovani](https://doi.org/10.1017/S0960129500003108) proved fourth-order decidability earlier. We audit Stirling and give a separate Lean proof for the cases below. We make no priority claim.

**Partial verification.** For positive simply typed βη matching, Lean proves termination, soundness and completeness through order four and for [some inputs at every higher order](formal/CellDecision.lean). Atoms have order one. Unknowns share one substitution, the target is closed and each atom has a spare constant. [Exact conventions](research/problem.md).

**Counterexamples on paper.** [The audit, §§9–12](paper/audit.pdf#page=9) gives two solvable equations over one atom. [Stirling’s Theorem 9.11](https://lmcs.episciences.org/757/pdf#page=49) gives a branch bound of 16,777,216 for this input. Every solution needs more than 268,435,456 applied heads on some branch. Our witness uses at most five free functions at any one subterm. A [second example](paper/audit.pdf#page=13) rules out fixing the formula by simply adding the proof’s allowances. Both left arguments are enormous but finite. The [small checks](research/table_check.py) test the construction and arithmetic. These lower bounds have no Lean proof here. **They do not refute decidability.**

**New reduction on paper.** Fix a limit on the number of local functions used at once. If that limit fails on the symbolic tests, take a smallest failure as in [§83](paper/paper.pdf#page=83). Every proper application returning a ground value must use a binder introduced on the way to it. [Propositions 54 and 55](paper/paper.pdf#page=84) show why. This narrows the search for a stopping proof. We still lack a computable sufficient limit.

**Independent bounds.** [Theorem 50](paper/paper.pdf#page=76) bounds the number of ground subterms that use only a component’s original parameters in a smallest answer with ties broken in favour of spare constants. The count excludes spare leaves. [Proposition 53](paper/paper.pdf#page=82) lets us omit functions confined to certain ground subterms from the estimate. We can [control the width](paper/paper.pdf#page=78) of every piece that returns only leaves in the chosen tests. We also bound [how often a path returns to any given width](paper/paper.pdf#page=79).

**New in Lean.** [Symbolic tests](formal/PieceTests.lean) group test cases by the values of the function arguments alone. The proof restores arbitrary ground arguments, including under binders. Lean also checks the replacement step for a test returning a single leaf. The full tree count and width argument are still on paper.

[Proposition 52](paper/paper.pdf#page=80) narrows the remaining difficulty. When two cuts have the same output, an earlier local function can block deletion. In [one example](paper/paper.pdf#page=81) both cuts return the marker, yet deleting the intervening calls changes `F c` to `F(F c)`.

[Theorem 49](paper/paper.pdf#page=72) gives a bound for every long solution, at any order. A call can pass control to another function with access to rigid input symbols turned off. [Lean computes](formal/CallTags.lean) the smallest set of answer positions that must keep access. Its size is at most the number of target heads times the maximum argument depth of the long left term, counting depth zero as one. [One example](formal/CallChecks.lean) attains the bound. Another shows how a restricted call can still produce `F(F d)` through a callback.

The [canonical depth bound](paper/audit.pdf#page=12) in the longer manuscript also fails for the packed family. The [arithmetic discrepancy](research/stirling.md#adding-the-tile-counts) and [binder example](paper/audit.pdf#page=4) are separate from the counterexample. [One fixed-node unfolding run terminates](paper/audit.pdf#page=6). Restarts and extraction still need verification.

**Remaining gap.** We can decide matching at any specified [width](formal/Whole.lean). Width counts the distinct free functions in a subterm. To stop in general we still need a computable sufficient width or another stopping rule. [Sections 70–71](paper/paper.pdf#page=70) reduce this to bounding a sequence of failed identifications at one target position. [The search](formal/Search.lean) eventually finds every positive instance.

The [single-use argument](paper/paper.pdf#page=67) and the [width estimate between permitted heads](paper/paper.pdf#page=75) are on paper. The next step is to bound how many functions a single piece producing an application needs at once. [An example](paper/paper.pdf#page=78) needs a growing number as the target grows.

## More checked results

* Lean [decides repeated calls at one atom](formal/DelayedDecision.lean) for a family with an order-five unknown and any number of nested calls. Every closed ground target of that atom is covered. An extra call changes the smallest example from yes to [no](formal/DelayedZero.lean). The proof [splits a ground argument](formal/GroundSite.lean) according to whether it survives in the output. [Paper, §§57–64](paper/paper.pdf#page=57) · [Proof guide](research/width.md#repeated-calls-at-one-atom).

* For a single unknown, a [second reduction](formal/FeedCheck.lean) recognizes an argument that calls its bound function twice. It reduces a one-atom family of [unbounded odd orders](formal/FeedCases.lean) to order three and gives both answers. [Paper, §§65–66](paper/paper.pdf#page=65).

* Lean [removes arguments from unknown types](formal/Reduction.lean) using the order in which atoms occur along target paths. In a [family of simple retractions](formal/PathCases.lean) this lowers arbitrarily high orders to three and gives both yes and no answers. An [equivalent input](formal/TargetTypes.lean) needs only the atoms in the result type and the types of rigid symbols in the long target. If solvable, it has an answer using only those atoms. [Paper, §§49–56](paper/paper.pdf#page=49) · [Proof guide](research/atoms.md#reading-the-order-of-atoms).

* Lean [bounds the height of a visible unknown](formal/ProjectionList.lean) in every solution. [Finite elimination](formal/Unseen.lean) solves the two repeated-symbol examples after checking one replacement, with 38 candidates each. A [separate test](formal/SharedTest.lean) characterizes when two different calls to one unknown can produce any closed map from an atom to itself. [Paper, §§43–48](paper/paper.pdf#page=43) · [Examples and scope](research/observations.md#visible-calls).

* [Applied rigid heads](formal/Histogram.lean) in a smallest answer take at most as many arguments in total as there are applications in the long target. [Ground leaves](formal/LeafTies.lean) need a second minimization. [Paper, §§37–42](paper/paper.pdf#page=37) · [How the width bound works](research/width.md#local-width).
* For maps from a ground atom, Lean [decides a universal condition for reducing factorization to identity](formal/OpenFactor.lean). For a fresh unary symbol C, matching `G ∘ X = C` with `X : A → B` and `C : A → A` succeeds exactly when B ends in A. A [binary symbol used twice](formal/ProjectExamples.lean) defeats the tested reduction. [Proof and examples](research/observations.md#reducing-a-map-to-identity).
* At every order the [cellular decision](formal/CellDecision.lean) handles targets ending in a ground variable or constant after the leading lambdas of their long form. It adapts [Padovani’s cellular terms](https://arxiv.org/pdf/1210.3599) and handles [several requirements under rigid heads](research/observations.md#projection-targets-at-every-order) together.
* [Removing unknowns with fixed outputs](formal/Residual.lean) preserves solvability. For a single ground constant, [one substitution and one conversion check suffice](formal/Literal.lean).
* [Simplifying repeated calls](formal/Simplify.lean) can preserve every solution. [A family with one unknown called twice](formal/Classify.lean) has an exact description of its possible outputs.
* [Finite tests](research/observations.md#a-computable-test-using-semantic-arguments) cover [both answers at every order from five up](formal/DemandExamples.lean). They include every target for a fixed left term that [forces growing width](formal/Family.lean). Width counts the distinct free function variables in each subterm of a long answer.
* Lean proves a [sharp bound on changes of base type](formal/Tight.lean). A canonical answer packs one closed term per unknown. For a first-order target of depth d, each smallest such answer has at most d + 1 changes per path. Two atoms suffice to force all d + 1. Even a leaf target can require an unused argument of a different type. [Worked examples](research/atoms.md#sharpness-on-canonical-answers).
* The [type test](formal/Mixed.lean) accepts [an order-five input](formal/Cycle.lean) that goes from A to B and back. At any order we can [decide existence at a given width](formal/Whole.lean).

## Reproduce

Use Python 3, [Lean 4.33.1](formal/lean-toolchain) and Tectonic 0.17.0 on PATH. Run from the repository root.

```sh
python3 -B scripts/check.py
python3 -B scripts/paper.py --verify
python3 -B research/table_check.py
```

The first command compiles 192 modules from scratch, checks the [exact axioms](formal/axioms.json) of 1,336 named theorems, runs [examples](scripts/Smoke.lean) and replays all imports with Lean’s own kernel. Only `Init` and local modules are needed. The [Lean links in both papers](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/e04416c8bfe4faab24818fe69673e610b134f001) use the checked revision. The full search bounds can be impractically large.

The second command rebuilds both PDFs from their LaTeX sources and compares bytes. Omit `--verify` to write both PDFs. Use `--offline` with cached TeX resources. The third command checks reduced table examples and arithmetic for the audit.

[Proof guide](research/proof.md) · [Results and counterexamples](research/INDEX.md) · [Stirling and retractions](research/stirling.md) · [Sources](research/sources.md) · [Current work](STATE.md) · [Internal AI review](reviews/2026-12-13.md)

Codex produced the development and text. There has been no external peer review.
