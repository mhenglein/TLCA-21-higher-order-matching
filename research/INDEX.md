# Research records

[Problem](problem.md) · [Status](../STATE.md) · [Review](../reviews/2026-12-13.md)

| Record | Status | Evidence |
| --- | --- | --- |
| A001. Audit Stirling's proof | In progress | [Both versions and the distinction about probes](stirling.md), [sources](sources.md) |
| C001. Positive semidecision at all orders | Lean checked | [Equality](../formal/Normal.lean), [alphabet](../formal/Support.lean), [search](../formal/Search.lean) |
| C002. Finite observation and saturation | Lean checked with a finite judgement set | [Proof](proof.md), [saturation](../formal/Saturation.lean), [height decision](../formal/Binders.lean) |
| C003. Ranked input criterion | Lean checked | [Rank](../formal/Rank.lean), [boundary cases](../formal/Stress.lean) |
| C004. Canonical and simple retraction reductions | Lean checked in the stated language | [Canonical interpolation](../formal/Interpolation.lean), [retraction](../formal/Retraction.lean) |
| E001. Atom erasure, semantic assignments and zero bound | Counterexamples with stated scope | [Examples](../formal/Examples.lean), [stress tests](../formal/Stress.lean), [replay](../results/verification.json) |
| C005. Bound rigid depth by a shared cut | Lean checked | [Proof](rigid.md), [layer lemma](../formal/Layer.lean), [order-three corollary](../formal/Rigid.lean) |
| C006. Compress dependence on ground variables | Lean checked | [Proof](fourth.md), [support](../formal/Positions.lean), [replacement](../formal/Refold.lean) |
| C007. Matching through order four | Lean checked | [Decision and scope](../formal/Fourth.lean) |
| C008. A finite positive test list and a common cut | Lean checked at all orders | [Proof and limits](observations.md), [probes](../formal/Probes.lean), [cut](../formal/Uniform.lean) |
| E002. Function dependence need not have bounded support | Lean checked for independent assignments | [Lower bound](../formal/Obstruction.lean) |
| E003. Distinct binders at level three | Lean checked for canonical solutions on an original unary path | [Unique solution](../formal/Counting.lean), [path and scope](stirling.md#counting-variable-occurrences-on-a-path) |
| Q001. Effective bound on nested function binders without type conditions | Unresolved in this verification | [Exact implication](../formal/Expense.lean) |

[Working paper](../paper/paper.pdf) · [LaTeX](../paper/paper.tex)
