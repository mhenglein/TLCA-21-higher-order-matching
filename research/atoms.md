# Checking the changes of result atom in Lean

[Working paper, §§11–13](../paper/paper.pdf#page=11) · [Source analysis](stirling.md) · [Width and binder counts](width.md)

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

## Sharpness on canonical answers

[Section 12](../paper/paper.pdf#page=12) addresses the whole tree in Proposition 5 of the long manuscript. The answer has the form λz.z t₁ … tₖ. The edge from z to tᵢ contributes the initial change in the bound. At a ground result the components are long, so the whole answer is long. For arrow results the general Lean packing need not be long. The correspondence to Stirling's tree sizes below uses only the ground case.

The [minimum proof](../formal/Minimal.lean) counts variable and constant occurrences. `Improves` combines three statements. A transformation never increases that count, respects its change budget at the output, and if it preserves the count, the **input** already meets the budget. At zero fuel use that one plus the number of changes is at most the number of heads. At an application, equality of sums of two nonincreasing counts forces equality on both children. Renaming preserves the two measures. The same argument extends through the sequence of applications in `feed`, which leaves the head z intact. The cut therefore works on an arbitrary canonical answer and preserves its shape. No restriction to a smaller alphabet precedes this comparison.

For a binder-free first-order target of depth d, [one_more](../formal/Tight.lean) gives at most d + 1 changes in every smallest canonical answer. [tight_minima](../formal/Tight.lean) proves exact attainment for every d. Its statement includes existence of a smallest answer. The stronger lower bound in `sharp` covers **every** canonical answer to the constructed problems, including larger ones. `FirstOrder` checks only the target code. The use of two atoms is explicit in the constructors, with `shade n = n % 2`. The theorem does not require that every legal substitution mentions only these two atoms.

* [Boundary](../formal/Boundary.lean) checks d = 0 with two unknowns. Each occurs in the left term.
* [Alternating](../formal/Alternating.lean) handles the positive-depth lower bound. The only variable k in scope takes a ground argument and returns one of two fixed leaves. A partial application headed by any constant reflects to a neutral code. At each step the last application in a prescribed unary code forces both the argument type and its readback. Descent reaches the two distinct leaves. Only k can give different leaves in the two runs. Applying k forces the final argument of the opposite atom.
* [Tight](../formal/Tight.lean) packs the answer and counts the initial change. The [executable examples](../scripts/Smoke.lean) print pairs of target depth and answer changes plus the conversion test for depths 1 to 4. The proofs range over every natural depth.

The answer as a whole can contain a terminal argument that a successful run ignores. Restricting to visited paths, or dropping canonicity and using a constant function returning the target, changes the claim. The proof gives no bound for same-atom stretches or for paths created by arbitrary unfolding.
