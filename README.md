# TLCA 21. Higher-order matching with many atoms

**[Read the working paper (PDF)](paper/paper.pdf)** · [Edit the LaTeX](paper/paper.tex) · [Lean proofs](formal) · [Verification report](results/verification.json)

[Paweł Urzyczyn asked](https://tlca.di.unito.it/opltlca/opltlcasu28.html) whether higher-order matching stays decidable with arbitrarily many base types. [Colin Stirling](https://lmcs.episciences.org/757/pdf#page=3) states that it does. [Vincent Padovani](https://doi.org/10.1017/S0960129500003108) proved fourth-order decidability earlier. This project checks parts of the argument in Lean. It makes no priority claim.

**Partial verification.** For positive simply typed βη matching, Lean proves termination, soundness and completeness through order four and for [some inputs at every higher order](formal/AllTests.lean). Atoms have order one. Unknowns share one substitution, the target is closed and each atom has a spare constant. [Exact conventions](research/problem.md).

**What changed.** A [checked simplification](formal/Simplify.lean) now handles a [fifth-order input](formal/RepeatExamples.lean) that escaped every test budget. It replaces `k (λz.k x)` by `k x` when `z` is fresh and the result atom of `k` occurs at most once on each target branch. This preserves every solution. In [a family with one unknown called twice](formal/Classify.lean), the two output constants must agree or reproduce the original pair in order. Both cases have solutions at every order from five up.

**Earlier results.** A [finite test](research/observations.md#a-computable-test-using-semantic-arguments) now gives a stopping bound for some inputs the type test misses. [Lean checks](formal/DemandExamples.lean) both positive and negative examples over one atom at every order from five up. The test also covers every target for the left term that [forces growing width](formal/Family.lean). Width counts the distinct free function variables in each subterm of a long answer.

Lean also proves a [sharp bound on changes of base type](formal/Tight.lean). A canonical answer packs one closed term per unknown. For a first-order target of depth d, each smallest such answer has at most d + 1 changes per path. Two atoms suffice to force all d + 1. Even a leaf target can require an unused argument of a different type. [Worked examples](research/atoms.md#sharpness-on-canonical-answers).

The [type test](formal/Mixed.lean) accepts [an order-five input](formal/Cycle.lean) that goes from A to B and back. At any order we can [decide existence at a given width](formal/Whole.lean).

**Remaining gap.** The extended check still misses [a solvable input](formal/DependentCall.lean) where the inner call uses the variable bound between the calls. A missing verdict leaves the question open. The unrestricted search finds every positive case eventually. The proof still needs a stopping bound for negative cases.

## Reproduce

Use Python 3, [Lean 4.33.1](formal/lean-toolchain) and Tectonic 0.17.0 on PATH. Run from the repository root.

```sh
python3 -B scripts/check.py
python3 -B scripts/paper.py --verify
```

The first command compiles 84 modules from scratch, checks the [exact axioms](formal/axioms.json) of 563 named theorems, runs [examples](scripts/Smoke.lean) and replays all imports with Lean’s own kernel. Only `Init` and local modules are needed. The [paper’s Lean links](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/3bfd09bb6853db63c82d31fce7fea67046539cd0) use the checked revision. The full search bounds can be impractically large.

The second command rebuilds the PDF from the single editable source and compares bytes. Omit `--verify` to write a new PDF. Use `--offline` with cached TeX resources.

[Proof guide](research/proof.md) · [Results and counterexamples](research/INDEX.md) · [Stirling and retractions](research/stirling.md) · [Sources](research/sources.md) · [Current work](STATE.md) · [Internal AI review](reviews/2026-12-13.md)

Codex produced the development and text. There has been no external peer review.
