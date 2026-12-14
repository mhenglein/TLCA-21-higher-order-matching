# One occurrence of the unknown

Use two ground types o and r. Write C for the Church numeral type
`(o → o) → o → o`. Let Q be the closed term that runs the
[fixed-target tests](packed.md). Its type is `T → (C → r) → r`,
where T is the original unknown's type. Ask for one Z of type
`(T → r) → r` solving the following equation.

```text
λ f x g. Z (λ y. Q y (λ h. g (h f x)))   =   λ f x g. g (f (f x))
```

Here f has type o → o, x has type o and g has type o → r. Z occurs
exactly once, at the head of the body. Its argument depends on the
three binders, so this is different from a closed interpolation row.
The [syntax proof](AdvOriginQueue.lean#L139) checks the same shape before
and after β-normalization and η-expansion. The printer need not
normalize. Repeated uses of y are allowed. It is a bound variable.

**The price is two orders.** T has order eight and Z has order ten.
The same constant-free target of order three works for every controller.
The type T varies with the controller.

## Why nested calls cannot supply a missing solution

If t is a solution of the old tests, take `Z = λ k. k t`. The other
direction needs work. A substitution for Z can call k repeatedly and
even pass an argument that calls k again. Picking the first argument
could leave a free k.

The following [origin lemma](AdvOriginOnce.lean#L360) works for any closed
Q of type `T → (D → r) → r`, any type T and any D built from o alone.
Use the model in which every ground sort has a blank and the natural
numbers as values. Constants return blank after all arguments.
Choose any Boolean test p on the values of D. An observer kᵢ gives
mark i on a passing value and blank otherwise. The observer k∅ is
always blank. These are semantic functions.

If a closed Z given `λ y. Q y k₀` returns any mark, there is a closed
term t such that `Q t k₀` returns mark 0. No bound on nesting occurs
in the statement.

1. Compare two evaluations. At stage n both sides may use observers
   1 through n. Only the right may use observer 0.
   [Allowed inputs](AdvOriginOnce.lean#L89) must come from terms in
   those scopes. At r, any right mark must also appear on the left
   with the same number. At other atoms require equality. Functions
   must preserve this [relation](AdvOriginOnce.lean#L265) at every later
   stage. A final stage drops the scope and r conditions. Testing at
   that stage gives full equality on D, even at function types.
   In particular, two copies of any one observer are related.
2. Suppose no closed t wins. Compare the blank query on the left
   with the query using mark 0 on the right. For any related arguments
   at stage n, first pass the same fresh observer n+1 to both calls
   of Q. The fundamental lemma transfers each right mark to the left.
   [Renaming](AdvOriginOnce.lean#L5) the fresh mark to 0 on the right
   recovers the real right query. The arguments were built before
   this mark existed, so renaming it leaves them unchanged in the
   logical relation.
3. If the fresh mark itself came back, the left evaluation also
   returned it. [Erase](AdvOriginOnce.lean#L188) the older left observers
   by substituting blank constants and rename the fresh mark to 0.
   This gives a closed winning t, a contradiction. Every other mark
   survives replacing the fresh observer by the blank one on the
   left. This proves that the two queries are related.
4. Apply the fundamental lemma to Z at stage zero. A mark on the
   right would also have to occur on the left. The left expression
   is closed with no observers and cannot return a mark.

## Back to the equation

[Mark just the value 2](AdvOriginQueue.lean#L6) in the counter model
with f as successor, x as zero and g as identity. The lemma extracts
a single argument passing the old numerical test. [Exact recognition
of the target](AdvOriginQueue.lean#L61) proves both directions for βη
matching. Erasing observers can use constants in this intermediate
argument. [Queue acceptance](AdvOriginQueue.lean#L213) supplies a fresh
constant-free witness whenever there is a solution.

The [printer](AdvOriginMachine.lean#L6) emits the whole equation including
its type and binder indices. The [machine theorem](AdvOriginMachine.lean#L71)
rules out decision for ordinary, open and constant-free solutions,
and recognition of the negative instances. This uses the independent
[queue diagonal](diagonal.md). It leaves open whether a lower order
suffices with the same occurrence and target restrictions.
