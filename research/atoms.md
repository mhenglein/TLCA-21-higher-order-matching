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

## Reading the order of atoms

[Paper, §§49–54](../paper/paper.pdf#page=49) · [Words](../formal/PathWords.lean) · [Type reduction](../formal/Reduction.lean) · [Examples](../formal/PathCases.lean)

For a matching problem P, `PathWords.budget P` reads the long normal target. Start each word with the result atom. Following the function prefix keeps it. Entering an argument appends the result atom of that argument. A lambda adds nothing. Write p[i] for the list of suffixes beginning at the first i of each word, using the empty suffix if i is absent.

For an unknown of type D → E take i to be the final atom of E. If the final atom of D occurs in p[i], keep the domain and trim it with p[i]. Otherwise omit the domain. Trim E with p in both cases. The [typed maps](../formal/TypeMaps.lean) use a spare of type D to supply an omitted argument during compression. Expansion ignores that position. For a retained argument the domain maps run in the opposite direction from the result maps. A single expansion replaces all occurrences of the original unknown. Existence is preserved in both directions. The two answers need not be in bijection.

The [logical relation](../formal/PathRelation.lean) tests one-way agreement on codes fitting the remaining words. Write q ≤ p if each word in q is a suffix of some word in p. Reusing a word is allowed. The arrow clause tests every q ≤ p with arguments related at q[i] and results related at q. This permits repeated uses under binders. At a dropped domain every pair is related. This proves the compression law without assuming that all functions in the tree model represent terms.

* `PathWords.reduced P` is an unconditional equivalent problem.
* `PathWords.accepts P` tests whether its new unknowns pass Section 13. If true, `PathWords.solve P` decides P. The proof covers all inputs that passed the old test.
* [Limits](../formal/PathLimits.lean) include three distinct cases. Repeating A does not use up an A. The return in ABA matters. For ABC, omitting the full word and retaining only A, AB and BC can lose a solution. A call may go straight from A to C, with the intervening B supplied by the left term.
* The [intermediate type theorem](../formal/PathFactor.lean) uses the words of a closed t. If both maps are free to vary, t factors through B exactly when it factors through the trimmed B. Set t to the identity for a simple retraction. [Earlier path conditions and scope](stirling.md#retractions-and-17).

## The atoms needed by the whole equation

[Paper, §§55–56](../paper/paper.pdf#page=55) · [Alphabet proof](../formal/TargetAlphabet.lean) · [Atom theorem](../formal/TargetTypes.lean) · [Checked examples](../formal/OneTarget.lean)

Let I contain all atoms in the result type and all atoms in the full type of each rigid symbol in the normalized target. A type annotation inside an argument of a rigid symbol counts even when the target never calls that argument. Inspect the long target, since normalization can remove entire subterms.

1. Trim the unknown types using the words of P.
2. Run `Focus.residual` on the new input. It removes any unknown for which the fixed-output test succeeds. This includes all result atoms absent from the target words.
3. Choose one fresh serial above every serial in the long target. Replace each typed symbol outside that target by a function returning the marker at its result atom. Normalize. The resulting problem is `TargetTypes.restrict P`.

Stirling [Remark 5.1](https://lmcs.episciences.org/757/pdf#page=18) credits Padovani for a related alphabet restriction. For positive matching the proof here maps whole equations. Once an application of a replaced head is fully saturated, it returns a marker. Thus a long result with no marker must have been unchanged. Applying the replacement twice has the same effect as applying it once. These facts also transfer a solution back from the modified left side.

`TargetTypes.bound` checks the types of all subterms and unknowns in the resulting problem. `TargetTypes.confined` gives the equivalence with existence of a long answer to that problem over I. It makes an existence claim. Arbitrary larger solutions can mention other atoms. Equality is still typed βη conversion checked by long normal forms. At a singleton I, `TargetTypes.one_atom` accepts a correct one-atom decision procedure as a hypothesis. It does not supply such a procedure. A mixed target can retain every original atom.
