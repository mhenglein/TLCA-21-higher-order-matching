# Research status on 13 December 2026

[Read the paper](paper/paper.pdf) · [Edit the source](paper/paper.tex) · [Claim register](research/INDEX.md) · [Review notes](reviews/2026-12-13.md)

## Established

The current [checked revision](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/07f0ec01923ee844d6e62ec78448392207233092) covers all unknowns through order four and a [larger class](research/atoms.md). The test is executable and accepts some order-five types with cycles between atoms. A failed type test says nothing about solvability. The [unrestricted search](formal/Search.lean) is a positive semidecision.

The [width test](formal/Whole.lean) at any order decides whether a closed long solution has at most n free variables of function type at each subterm. A [family](research/width.md) has exact width two for lengths at least two. The minimum number of charged descents for one binder grows with length. The [atom bound](formal/SortCut.lean) applies to simultaneous solutions regardless of order. It controls only changes of result atom.

The [verification record](results/verification.json) covers 53 modules, 389 named theorem checks, the executable examples and a fresh kernel replay. The compiler revision and the digest of each module appear there. The [inventory](formal/axioms.json) gives the exact axiom set for each theorem. The [review](reviews/2026-12-13.md) is internal.

## Open in this verification

Find an effective function `b : Problem → Nat` and prove

```lean
∀ P, Solvable P → Live.ExistsWidth P (b P)
```

Then [Live.width_decision](formal/Whole.lean) gives the unrestricted terminating Boolean test. A bound on nested function binders would also suffice, as would a suitable bound for the [finite positive test lists](research/observations.md). Classical choice of a witness or a noncomputable test for solvability cannot provide an executable bound.

1. **Same-atom paths.** Analyse long paths retaining one result atom. Distinguish function variables still free at the next subterm from the full list of surrounding binders. The [counting family](research/stirling.md#counting-variable-occurrences-on-a-path) and [independent function assignments](formal/Obstruction.lean) rule out two simple counts.
2. **Audit of the game proof.** Check deletion, copying and consistent extraction with shared occurrences. The semantic proof of a change bound applies before unfolding. No numerical estimate from an unverified extraction is an axiom of this project.
3. **Review.** Keep the negative controls. Recheck the source digests and seek fresh mathematical and Lean review when changing the main theorem.

## Publication and repository checks

The [first checkpoint](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/e1af8fb8daf21417a08f66f96da215bd6f3a34ec) covered order three. The [first public paper](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/7298aaaeac220fd0ca5d6838aab8e31adec72b1f) covered order four. This revision adds §§9–12. The branch review found only `main` on GitHub and no open issues or pull requests. No branch or discussion required removal. The reference notes contain proof details, source comparisons and negative controls. There is one manuscript and one compiled PDF.

For this and every later paper update, keep editable LaTeX and its matching compiled PDF on public `main`. Keep the stable paths `paper/paper.tex` and `paper/paper.pdf`, all local build inputs, a reproducible build command and direct README links. Build from clean sources, inspect the PDF and verify the files, links and commit on GitHub. Keep scope, prior credit, review records and outstanding work current. Only this project's own material belongs in the repository.
