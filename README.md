# TLCA 21. Higher-order matching with many atoms

**[Read the working paper (PDF)](paper/paper.pdf)** · [Edit the LaTeX](paper/paper.tex) · [Lean proofs](formal) · [Verification report](results/verification.json)

[Paweł Urzyczyn asked](https://tlca.di.unito.it/opltlca/opltlcasu28.html) whether higher-order matching stays decidable with arbitrarily many base types. [Colin Stirling](https://lmcs.episciences.org/757/pdf#page=3) states that it does. [Vincent Padovani](https://doi.org/10.1017/S0960129500003108) proved fourth-order decidability earlier. This project checks parts of the argument in Lean. It makes no priority claim.

**Partial verification.** For positive simply typed βη matching, Lean proves termination, soundness and completeness through order four and for [some higher-order inputs](formal/Mixed.lean). Atoms have order one. Unknowns share one substitution, the target is closed and each atom has a spare constant. [Exact conventions](research/problem.md).

**What changed.** A [bound on changes of base type](formal/SortCut.lean) now works at every order. It lets the type test accept [an order-five example](formal/Cycle.lean) whose arguments go from A to B and back. At any order we can also [decide whether a solution exists with a given width](formal/Whole.lean). Width counts the distinct free function variables in each subterm of a long solution. A [family of forced answers](formal/Two.lean) needs just two even as the number of nested binders grows.

**Remaining gap.** At unrestricted order the search finds every positive case eventually. A miss at a given width leaves the general question open. A computable sufficient width for one solution on every solvable input would finish this route. [A solvable one-atom example](formal/Cycle.lean) still fails the type test.

## Reproduce

Use Python 3, [Lean 4.33.1](formal/lean-toolchain) and Tectonic 0.17.0 on PATH. Run from the repository root.

```sh
python3 -B scripts/check.py
python3 -B scripts/paper.py --verify
```

The first command compiles 53 modules from scratch, checks the [exact axioms](formal/axioms.json) of 389 named theorems, runs [examples](scripts/Smoke.lean) and replays all imports with Lean’s own kernel. Only `Init` and local modules are needed. The [paper’s Lean links](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/07f0ec01923ee844d6e62ec78448392207233092) use the checked revision. The full search bounds can be impractically large.

The second command rebuilds the PDF from the single editable source and compares bytes. Omit `--verify` to write a new PDF. Use `--offline` with cached TeX resources.

[Proof guide](research/proof.md) · [Results and counterexamples](research/INDEX.md) · [Stirling and retractions](research/stirling.md) · [Sources](research/sources.md) · [Current work](STATE.md) · [Internal AI review](reviews/2026-12-13.md)

Codex produced the development and text. There has been no external peer review.
