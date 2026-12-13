# Research status on 13 December 2026

[Read the paper](paper/paper.pdf) · [Edit the source](paper/paper.tex) · [Claim register](research/INDEX.md) · [Review notes](reviews/2026-12-13.md)

## Established

The current [checked revision](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/ff882158ccffdbbcf06dcec4e56e857d46d971a8) covers all unknowns through order four and a [larger class](research/atoms.md). The test is executable and accepts some order-five types with cycles between atoms. A failed type test says nothing about solvability. The [unrestricted search](formal/Search.lean) is a positive semidecision.

The [width test](formal/Whole.lean) at any order decides whether a closed long solution has at most n free variables of function type at each subterm. The [first family](research/width.md#an-example-that-separates-the-bounds) has exact width two for lengths at least two. The minimum number of charged descents for one binder grows with length. The [atom bound](formal/SortCut.lean) applies to simultaneous solutions regardless of order. It controls only changes of result atom.

[Canonical path theorem](formal/Tight.lean). At every first-order target depth d, a two-atom instance attains d + 1 changes. This is the upper bound for every smallest canonical answer, counting the entire tree. [Scope and construction](research/atoms.md#sharpness-on-canonical-answers).

[Width lower bound](formal/Family.lean). There is a fixed left term of order-five matching over one atom and a fixed set of six input constants. For each n its equation with a particular target of depth 2(n + 1) has minimum width n + 1. Any successful bound for this approach must use more input information, such as the target itself.

[Finite tests and width](research/observations.md#a-computable-test-using-semantic-arguments). The [combined decision](formal/AllTests.lean) returns a conclusive yes or no whenever the atom test or the semantic test succeeds. The added class includes arbitrary closed targets for the fixed left side of the width lower bound. A one-atom family has [both verdicts at every order from five up](formal/DemandExamples.lean). A [solvable fifth-order input](formal/Reentry.lean) escapes both tests for every root budget.

[Simplifying repeated calls](research/observations.md#removing-a-repeated-call). A safe target permits the [new pass](formal/Contract.lean) to remove a repeated call, preserving the exact solution set. This recovers the fifth-order input above. A [two-branch family](formal/Classify.lean) has a complete description of its possible constant outputs. Swapping the distinct inputs fails. That procedure gives [no verdict](formal/DependentCall.lean) on a long input where the inner call depends on the intervening binder.

[Removing unknowns](research/observations.md#choosing-a-fixed-output). The [current procedure](formal/Residual.lean) can choose a fixed closed output for some unknowns and solve the remaining equation. This recovers the earlier missed ground example. All equations with a single ground constant as the target are now [decided at any order](formal/Leaf.lean). The [direct test](formal/Literal.lean) needs just one substitution and one conversion check. [One positive and one negative example](formal/HiddenNo.lean) using the same bound-variable target still receive no verdict. A missing verdict is always inconclusive.

The [verification record](results/verification.json) covers 96 modules, 620 named theorem checks, 43 example outputs and a fresh kernel replay. The compiler revision and the digest of each module appear there. The [inventory](formal/axioms.json) gives the exact axiom set for each theorem. The [review](reviews/2026-12-13.md) is internal.

## Open in this verification

Find an effective function `b : Problem → Nat` and prove

```lean
∀ P, Solvable P → Live.ExistsWidth P (b P)
```

Then [Live.width_decision](formal/Whole.lean) gives the unrestricted terminating Boolean test. A bound on nested function binders would also suffice, as would a suitable bound for the [finite positive test lists](research/observations.md). Classical choice of a witness or a noncomputable test for solvability cannot provide an executable bound.

1. **Repeated calls.** The [two remaining inputs](formal/HiddenNo.lean) have identical unknown types and targets. An arbitrary table can manufacture a variable at level zero. A closed term has to receive that variable through an argument. Investigate how to restrict the tables to respect this distinction and still reconstruct a bounded solution. Preserve the [counterexample to dropping the target condition](formal/RepeatExamples.lean). The [counting family](research/stirling.md#counting-variable-occurrences-on-a-path) and [independent function assignments](formal/Obstruction.lean) rule out two simple counts.
2. **Audit of the game proof.** Check deletion, copying and consistent extraction with shared occurrences. The [typed path construction](research/stirling.md#what-compatible-paths-can-certify) requires consistent addresses after unfolding. Its graph example tests a weaker abstraction. The semantic proof of a change bound applies before unfolding. No numerical estimate from an unverified extraction is an axiom of this project.
3. **Review.** Keep the negative controls. Recheck the source digests and seek fresh mathematical and Lean review when changing the main theorem.

## Publication and repository checks

The [first checkpoint](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/e1af8fb8daf21417a08f66f96da215bd6f3a34ec) covered order three. The [first public paper](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/7298aaaeac220fd0ca5d6838aab8e31adec72b1f) covered order four. The [width and atom revision](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/096cb7263ccb1f62ab3d8cfe2064a6506589c5d1) added the width decision and the atom test. The [next revision](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/30e70fd64de36f797c7a50142bed9766120ea15f) proved the sharp bound in §12. [Section 14](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/1f3e5fdc9467160391ea4348cd0c21ca57960563) showed why the target matters for width. [Sections 15–17](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/b41325508e5c92e9547a377754fd3eb063142e3a) give a finite condition for computing one sufficient width and a limit of that condition. [Sections 18–20](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/cd5291c42c60d1f54aa5c6f5ea5a11a492887a77) add the target condition for removing a repeated call, the classification of outputs and a further limit. Sections 21–23 give the fixed-output rule, the constant-target decision and the remaining pair of examples.

The [paper history on main](https://github.com/mhenglein/TLCA-21-higher-order-matching/commits/main/paper/paper.tex) identifies each publication commit. In a checkout, `git log -1 --format=%H -- paper/paper.tex` gives its full identifier. The branch review found only `main` on GitHub and no open issues or pull requests. No branch or discussion required removal. The reference notes contain proof details, source comparisons and negative controls. There is one manuscript and one compiled PDF.

For this and every later paper update, keep editable LaTeX and its matching compiled PDF on public `main`. Keep the stable paths `paper/paper.tex` and `paper/paper.pdf`, all local build inputs, a reproducible build command and direct README links. Build from clean sources, inspect the PDF and verify the files, links and commit on GitHub. Keep scope, prior credit, review records and outstanding work current. Only this project's own material belongs in the repository.
