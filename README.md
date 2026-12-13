# TLCA 21. Higher-order matching with many atoms

**[Read the working paper (PDF)](paper/paper.pdf)** · [Edit the LaTeX](paper/paper.tex) · [Lean proofs](formal) · [Verification report](results/verification.json)

[Paweł Urzyczyn asked](https://tlca.di.unito.it/opltlca/opltlcasu28.html) whether higher-order matching stays decidable with arbitrarily many base types. [Colin Stirling](https://lmcs.episciences.org/757/pdf#page=3) states that it does. [Vincent Padovani](https://doi.org/10.1017/S0960129500003108) proved fourth-order decidability earlier. This project checks parts of the argument in Lean. It makes no priority claim.

**Partial verification.** For positive simply typed βη matching, Lean proves termination, soundness and completeness through order four and for [some inputs at every higher order](formal/Residual.lean). Atoms have order one. Unknowns share one substitution, the target is closed and each atom has a spare constant. [Exact conventions](research/problem.md).

**What changed.** A [target check](formal/Select.lean) can remove unknowns when one closed output fits every relevant position. This preserves solvability. When the target is a single ground constant, [one substitution and one conversion check suffice](formal/Literal.lean) at every order. [One example](formal/DepthCases.lean) reduces a fifth-order problem to a unary unknown.

**Remaining gap.** [Two equations with the identity target](formal/HiddenNo.lean) still receive no verdict. Using the same hidden argument `g`, `U g = λz.z` has a solution. `λz.U g d = λz.z` cannot work because its left side ignores `z`. Unrestricted search finds every positive input eventually. The general proof of when to stop on negative inputs is still missing here.

## More checked results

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

The first command compiles 96 modules from scratch, checks the [exact axioms](formal/axioms.json) of 620 named theorems, runs [examples](scripts/Smoke.lean) and replays all imports with Lean’s own kernel. Only `Init` and local modules are needed. The [paper’s Lean links](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/ff882158ccffdbbcf06dcec4e56e857d46d971a8) use the checked revision. The full search bounds can be impractically large.

The second command rebuilds the PDF from the single editable source and compares bytes. Omit `--verify` to write a new PDF. Use `--offline` with cached TeX resources.

[Proof guide](research/proof.md) · [Results and counterexamples](research/INDEX.md) · [Stirling and retractions](research/stirling.md) · [Sources](research/sources.md) · [Current work](STATE.md) · [Internal AI review](reviews/2026-12-13.md)

Codex produced the development and text. There has been no external peer review.
