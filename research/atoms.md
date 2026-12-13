# Checking the changes of result atom in Lean

[Working paper, §§11–12](../paper/paper.pdf#page=11) · [Source analysis](stirling.md) · [Width and binder counts](width.md)

The quantity measured here belongs to one witness path, before substitution. The [typed code](../formal/Normal.lean) of an application records its argument type U. Changes occur only when following this argument and only if the final atom of U differs from the current atom. The maximum path count ignores all lambdas and leaves. We use the long normal code of the target, even for an arrow result.

## Where each hypothesis enters

| Declaration | What to check |
| --- | --- |
| [AtomPath.view](../formal/AtomPath.lean) | At a ground result one reads every depth. At an arrow one quantifies over all smaller budgets. Quotation tests a fresh reflected variable. In reflection a cheap application forces both the prefix and the argument below their respective thresholds. |
| [AtomPath.move](../formal/AtomPath.lean) | An environment is indexed by the current result atom. The triangle inequality for the cost of a change justifies weakening older entries on every move. Returning from B to A still costs another unit. |
| [AtomPath.fundamental](../formal/AtomPath.lean) | The semantic index may be smaller than the budget on the syntax. A flag selects cutting the term or leaving the term intact while changing its environment. The zero relation holds at every type. |
| [AtomPath.shape](../formal/SortCut.lean) | A prefix of a long head always keeps a positive budget. At zero replace the whole term of type U by the long function returning a spare of the final atom of U. |
| [AtomPath.cut_solution](../formal/SortCut.lean) | Let F be one plus the path count in the normal target. Each component starts at F minus the cost of moving from the equation's result atom to the component's. Compare all components, then evaluate the unchanged left term. The original normal code is the target at depth zero, so its count is strictly below F. This supplies the premise of the one-way relation. No composition of that relation or bound on the original components is needed. |
| [AtomPath.coverage](../formal/SortCut.lean) | One simultaneous solution exists with at most F changes on each component path, counting the initial move. The final change can lead straight to a spare. No bound on the number of steps retaining the same atom follows. |

## Type test and checks

[Mixed.lean](../formal/Mixed.lean) checks each unknown from the goal role, recursively interchanging roles at the domain of an arrow and keeping the current role at its codomain. In the head role a domain of order at least three must change final atom. Both roles accept every atom.

In `step` the Boolean describing an ordinary or rigid binder is separate from the goal or head role of a type. The type condition is needed for ordinary binders only. Give the selected ordinary binder weight one, all others zero. Every charged descent for this binder costs a change. The [per-binder theorem](../formal/Reuse.lean) thus applies with K = F. It bounds the cost of function binders after the independent rigid cut. The [finite search](../formal/Expense.lean) then decides the equation.

[Cycle.lean](../formal/Cycle.lean) checks inclusion of the previous rank criterion, the order-four corollary, and strictness by a two-atom cycle at order five. The [smoke test](../scripts/Smoke.lean) prints `[true, true, false]` for acceptance of the fourth-order loop, two-atom cycle and one-atom fifth-order limit. It prints 3 for F on the cycle. This tests the classifier and measurement. Lean proves the full decision result for the cycle without executing its large enumeration.

Stirling's [long manuscript, §6.5](sources.md) motivates the path question. This is a separate semantic proof. It does not bound paths through arbitrary unfoldings or establish the proposed squared size estimate.
