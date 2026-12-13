# Positive tests for one closed term

There is a second reduction of the all-order problem. It isolates a question about **one** term applied to several lists of arguments. The search still needs an effective bound. This account uses the [input conventions](problem.md) and [target model](proof.md).

## What the tests preserve

Fix the finite model F for the target. An observation at a ground type either succeeds with a code or fails. Write p ≤ q when any success of p is the same success of q. A failure on the left imposes no condition. The goal succeeds, so this is enough to preserve a match.

In a context Γ, lift ≤ to the values at every type. At ground type compare the two tables at the length of each context extending Γ by a level-preserving renaming. At an arrow, in every such extension, apply the two functions to the values of any two related syntactic arguments and compare the results recursively. The syntactic condition matters. It excludes arbitrary semantic tables from the tests.

Reflection preserves the order on neutral readback and quotation preserves the order on values. This follows by induction on types. On neutrals an application can succeed only when both parts succeed. At an arrow, quote with the same reflected variable after extending the context. The substitution lemma then shows that related replacements of the unknowns preserve the order on the whole left term. Taking the identity substitution gives self-relatedness of terms. Transitivity follows by induction on type, inserting the middle function at the original argument. [Positive.lean](../formal/Positive.lean) proves these statements and the resulting preservation of solutions.

To compare a value x to the denotation of a term t, it suffices to test both with *identical* syntactic arguments through to ground type. For the induction at an arrow, fix the same first argument u and apply the induction hypothesis for the result type. Now compare t applied to u with t applied to a related v by self-relatedness of t. Transitivity gives the required conclusion. This is `promote` in [Probes.lean](../formal/Probes.lean).

## Why the number of tests is bounded

A probe of type A is an open context and an argument list taking a term of type A to a ground result. Its key consists of the context length and the function from semantic values at A to ground tables induced by the list. Only lengths below the frame limit L can succeed. All atoms use the same carrier of ground tables in this model. Types are still checked before forming a key.

For a fixed closed t choose one successful probe per key having any success on t. There are at most L times the length of the enumeration of functions from values at A to ground tables. Each result code lies in the finite target pool. A term u passing these tests has the same output by conversion on every chosen probe. Every other success on t shares a key with one chosen probe, hence has the same successful observation on u. Apply `promote`. The theorem `finite_tests` gives an existence proof. It neither enumerates the syntactically realizable keys nor bounds the sizes of their representatives.

A [rigid cut](rigid.md) also works here. For each probe the argument terms remain unchanged and hence safe. The exceptional indices for its result have length at most the result head count. Concatenate these lists and choose one missing index. [Uniform.lean](../formal/Uniform.lean) proves `preserve_layer` for every closed long term, at arbitrary order.

## Exactly what remains

[InterpolationBound.lean](../formal/InterpolationBound.lean) defines `SuiteBound P A n`. For every reduced-alphabet long term t at A and every list within the key bound, require the following. If each probe context is short enough and each result on t lies in the pool, some reduced-alphabet long u with at most n nested function binders passes the list. This includes lists which need not come from an input match. It is a sufficient condition.

Given a computable n for each P satisfying that condition for every unknown type, replace the components of a solution separately. The order above preserves the match. [Expense.lean](../formal/Expense.lean) then bounds ordinary search depth. The conditional theorem `Positive.decision` makes the missing hypothesis explicit.

## A failed shortcut

The [fourth-order argument](fourth.md) controls the number of independent ground inputs. The same bound cannot apply to independent function inputs. Fix a ground constant c with serial 1 and its finite target model. In a context of n unary functions consider

    f₁ (f₂ ( ... (fₙ c) ... )).

At all identities it returns c. Change any one function to the constant returning the spare of serial 0. The result now differs. Both assignments are supplied by actual terms. Any list of positions determining the result over all admissible assignments must include every position. [Obstruction.necessary](../formal/Obstruction.lean) checks this for every n. An actual matching problem may constrain the assignments that can occur together.

[Section 14 of the paper](../paper/paper.pdf#page=14) gives an [actual matching family](width.md#the-target-can-force-unbounded-width) in which independent choices are forced at one subterm. Its target grows with the number of choices. This is distinct from the semantic example above with one fixed target.
