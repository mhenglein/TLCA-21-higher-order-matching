# Research records

[Primary PDF](../paper/paper.pdf) · [Problem](problem.md) · [Status](../STATE.md) · [Review](../reviews/2026-12-13.md)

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
| C009. Count costly descents per ordinary binder | Lean checked under a supplied bound | [Path weights](../formal/PathCost.lean), [decision](../formal/Reuse.lean) |
| C010. Exact decision at a given width at any order | Lean checked | [Width proof](width.md), [compact contexts](../formal/Compact.lean), [decision](../formal/Whole.lean) |
| C011. Bound changes of result atom in one simultaneous solution | Lean checked at all orders | [Relation](../formal/AtomPath.lean), [cuts](../formal/SortCut.lean) |
| C012. Decision when ordinary arguments of order at least three change atom | Lean checked | [Type test](../formal/Mixed.lean), [proof guide](atoms.md), [inclusion and strictness](../formal/Cycle.lean) |
| E004. Fixed types allow arbitrarily many charged descents while width stays two | Lean checked on the family of length at least two | [Exact count](../formal/Sharp.lean), [width separation](../formal/Two.lean) |
| E005. A solvable fifth-order input can fail the type test | Lean checked | [Same-atom limit](../formal/Cycle.lean) |
| C013. Every smallest canonical answer respects the change bound | Lean checked with head count as size | [Minimum proof](../formal/Minimal.lean), [conventions](atoms.md#sharpness-on-canonical-answers) |
| E006. A terminal change is necessary at every target depth | Lean checked in canonical interpolation | [Leaf](../formal/Boundary.lean), [alternating atoms](../formal/Alternating.lean), [sharpness](../formal/Tight.lean) |
| E007. With the left side and vocabulary fixed, minimum width can grow without bound | Lean checked at order five | [Witness and lower bound](width.md#the-target-can-force-unbounded-width), [statement](../formal/Family.lean) |
| C014. Rebuild long components preserving lists of successful semantic tests | Lean checked at all orders for the stated tests | [Argument first](../formal/Requests.lean), [profiles](../formal/Profiles.lean), [reconstruction](../formal/Rebuild.lean) |
| C015. Compute a sufficient width from a finite condition | Lean checked, with a single check covering all root budgets | [Decision](../formal/DemandDecision.lean), [combined test](../formal/AllTests.lean), [proof](observations.md#a-computable-test-using-semantic-arguments) |
| C016. One-atom families beyond the earlier type test | Lean checked for every order from five up and all closed ground targets for the stated left sides | [Dispatch](../formal/Dispatch.lean), [positive and negative verdicts](../formal/DemandExamples.lean) |
| E008. Repeated calls can defeat the combined test | Lean checked, solvable for the stated target and rejected at every budget | [Hidden call](../formal/Reentry.lean), [combined verdict](../formal/DemandExamples.lean) |
| C017. Remove a repeated call while retaining every solving substitution | Lean checked for a chosen atom with no repeat on any target branch | [Observation](../formal/Watch.lean), [law](../formal/Absorb.lean), [pass](../formal/Contract.lean), [decision](../formal/Simplify.lean) |
| C018. Classify the two outputs of a shared unknown | Lean checked at unbounded order for the stated family | [Simplification](../formal/Branches.lean), [exact outputs](../formal/Classify.lean) |
| E009. Dropping the target condition can destroy a closed match | Lean checked, together with strict improvement over the earlier test | [Examples](../formal/RepeatExamples.lean) |
| E010. A long input with a call depending on an intervening binder escapes the new procedure | Lean checked, solvable and no verdict | [Dependent call](../formal/DependentCall.lean) |
| C019. Branch counts agree with the safety test on all normal readbacks | Lean checked | [Count and equivalence](../formal/Visits.lean) |
| C020. Decide whether a closed term is usable at every recorded position | Lean checked for the stated criterion | [Decoder](../formal/Decode.lean), [selection](../formal/Select.lean) |
| C021. Remove any unknown whose result permits this fixed answer | Lean checked for preservation of solvability | [One unknown](../formal/Assign.lean), [simultaneous reduction](../formal/Remove.lean), [partial decision](../formal/Residual.lean) |
| C022. Matching a single ground constant | Lean checked at arbitrary order and with any number of unknowns | [Direct test](../formal/Literal.lean), [general procedure](../formal/Leaf.lean), [proof](observations.md#choosing-a-fixed-output) |
| E011. Closing under binders, capture and loss of individual solutions | Lean checked | [Cases](../formal/DepthCases.lean) |
| E012. The same functional target escapes the fixed-output test with opposite answers | Lean checked, no verdict on either | [Positive](../formal/BoundTarget.lean), [negative](../formal/HiddenNo.lean) |
| C023. One observation-preserving term of bounded width for every closed term | Lean checked, positive observations in the bit model | [Template](../formal/Mould.lean), [separation](../formal/Stretch.lean), [lifting](../formal/CellTests.lean), [reconstruction](../formal/Cellular.lean), [all colorings](../formal/Recolor.lean) |
| C024. Terminal targets and multiple exposed requirements at all orders | Lean checked under the structural test, includes all simple retractions of an atom | [Leaf](../formal/Terminal.lean), [rigid spines](../formal/Shell.lean), [decision](../formal/CellDecision.lean), [proof guide](observations.md#projection-targets-at-every-order) |
| C025. Resolve the identity pair and classify two shared calls under a bound head | Lean checked, with fast preliminary tests | [Shortcuts](../formal/Shortcuts.lean), [examples](../formal/CellExamples.lean), [smoke checks](../scripts/Smoke.lean) |
| E013. The type-only width bound can reject solvable inputs without the guard | Lean checked for all n ≥ 4 in the family of §14 | [Counterexample](../formal/CellExamples.lean), [minimum width](../formal/Family.lean) |
| E014. A unary constructor defeats the cellular test of §30 | Lean checked. The later procedure decides both | [Invalid table](../formal/BoundTarget.lean), [constructor pair](../formal/Constructor.lean), [new verdicts](../formal/ProjectExamples.lean) |
| C026. Change rigid symbols and restore one solution | Lean checked with two conversion tests for restoration | [Change](../formal/Relabel.lean), [restore](../formal/Restore.lean), [executable procedure](../formal/Project.lean) |
| C027. Replace a factor equation by an identity equation for every fixed closed input avoiding K | Lean checked, exact criterion. Decidable for a source atom | [Factor problem](../formal/Factor.lean), [abstraction](../formal/Parameter.lean), [criterion](../formal/Universal.lean) |
| C028. A closed map from an atom has a left inverse precisely when its input bit is observable | Lean checked. Low-order arguments admit a finite list of projections and spares | [Two bits](../formal/Switch.lean), [executable test](../formal/Probe.lean) |
| C029. Universal factor criterion for open maps omitting K | Lean checked for an atomic source. Solves an individual factor problem if the criterion holds | [Specialization](../formal/Fixing.lean), [decision](../formal/OpenFactor.lean), [guide](observations.md#reducing-a-map-to-identity) |
| C030. Equal result atoms are necessary for simple retractions and sufficient for a ground source | Lean verification of the known head condition and an elementary converse in the ground case | [Proof](../formal/LastAtom.lean), [prior credit](sources.md#retractions-and-recursive-types) |
| E015. A repeated binary symbol defeats every uniform change leading to a terminal target | Lean checked for the middle-branch example. Both answers escape the depth-three procedure | [No inverse](../formal/Middle.lean), [opposite answers](../formal/ProjectExamples.lean), [counterexample for every K](../formal/FactorTests.lean) |
| C031. Count rigid heads across a simultaneous answer | Lean checked for all applied labels at a minimum of head count. Ground labels except spares need a second minimum | [Weights](../formal/Tally.lean), [intervals](../formal/Numbered.lean), [strict cuts](../formal/Saving.lean), [sharing](../formal/Together.lean), [bound](../formal/Histogram.lean) |
| C032. Every ground copying problem attains equality in all label counts | Lean checked for all long solutions | [Occurrence counts and quotation](../formal/HeadLabels.lean), [sharpness](../formal/Endpoints.lean) |
| E016. A smallest answer may use a ground variable or constant missing from the target | Lean checked. Even a secondary minimum may need a spare exception | [Three choices for the same leaf](../formal/LeafTies.lean) |
| C033. Convert a local width bound to a sufficient full width bound | Lean checked for all orders. Computing a sufficient local limit remains open | [Definition](../formal/StretchWidth.lean), [cuts](../formal/Pruning.lean), [restricted minimum](../formal/Restricted.lean), [old variables](../formal/Carried.lean), [cost](../formal/Charged.lean), [decision implication](../formal/Windows.lean) |
| E017. Local width can grow even for witnesses with zero rigid price | Lean checked for the order-five family | [Exact minimum](../formal/LocalDemand.lean), [separation](../formal/Endpoints.lean), [interpretation](width.md#local-width) |
| A002. Combine compatible typed records by address | Paper argument only. Applicability after unfolding remains open here | [Conditional construction and graph check](stirling.md#what-compatible-paths-can-certify) |
| Q002. Effective sufficient width without type conditions | Unresolved in this verification. Equivalent to finding a sufficient local bound | [Full width](../formal/Whole.lean), [local width](../formal/Windows.lean) |

[Working paper](../paper/paper.pdf) · [LaTeX](../paper/paper.tex)
