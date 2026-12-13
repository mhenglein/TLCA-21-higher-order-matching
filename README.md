# TLCA 21. Higher-order matching with many atoms

**[Read the working paper (PDF)](paper/paper.pdf)** · [Edit the LaTeX](paper/paper.tex) · [Lean proofs](formal) · [Verification report](results/verification.json)

[Paweł Urzyczyn asked](https://tlca.di.unito.it/opltlca/opltlcasu28.html) whether higher-order matching stays decidable with arbitrarily many base types. [Colin Stirling](https://lmcs.episciences.org/757/pdf#page=3) states that it does. [Vincent Padovani](https://doi.org/10.1017/S0960129500003108) proved fourth-order decidability earlier. We audit Stirling and give a separate Lean proof for the cases below. We make no priority claim.

**Partial verification.** For positive simply typed βη matching, Lean proves termination, soundness and completeness through order four and for [some inputs at every higher order](formal/CellDecision.lean). Atoms have order one. Unknowns share one substitution, the target is closed and each atom has a spare constant. [Exact conventions](research/problem.md).

**What changed.** Given a target map `r` from a ground atom, Lean [decides when we can replace it by the identity](formal/OpenFactor.lean) in every equation `G ∘ t = r` whose input map `t` omits specified constants. The final unknown `G` is separate. Other unknowns may recur in `t`. For a fresh unary symbol `C`, the equation `G ∘ X = C` with `X : A → B` and `C : A → A` is solvable exactly when `B` ends in atom `A`. [Proof and examples](research/observations.md#reducing-a-map-to-identity).

**Remaining gap.** The [new procedure](formal/Project.lean) resolves both previous unary examples. A [binary symbol used twice](formal/ProjectExamples.lean) gives a new pair where the procedure has no verdict at search depth three. Lean proves the two answers separately. Unrestricted search finds every positive input. A general stopping rule for negative inputs remains unverified.

## More checked results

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
```

The first command compiles 126 modules from scratch, checks the [exact axioms](formal/axioms.json) of 836 named theorems, runs [examples](scripts/Smoke.lean) and replays all imports with Lean’s own kernel. Only `Init` and local modules are needed. The [paper’s Lean links](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/7a6e1410daacd4497e664d555a12beb94069ef0f) use the checked revision. The full search bounds can be impractically large.

The second command rebuilds the PDF from the single editable source and compares bytes. Omit `--verify` to write a new PDF. Use `--offline` with cached TeX resources.

[Proof guide](research/proof.md) · [Results and counterexamples](research/INDEX.md) · [Stirling and retractions](research/stirling.md) · [Sources](research/sources.md) · [Current work](STATE.md) · [Internal AI review](reviews/2026-12-13.md)

Codex produced the development and text. There has been no external peer review.
