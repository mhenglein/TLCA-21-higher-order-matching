# Repeated calls to first-order operations

[Whole equation](../formal/SelectorUseWhole.lean) · [Static trials](../formal/SelectorUseTests.lean) · [Growing width](../formal/SelectorUseDepth.lean)

The statements below are in `Matching.SelectorUse`. They apply at
arbitrary order and with any number of atoms. General termination
remains open.

## The count

A first-order operation is a variable of order two. It takes one or
more ground inputs and returns a ground value. The sorts may differ.
In a long term count one for each use of such a variable inside any
argument of an earlier application of **the same binder**. Several
ancestors still contribute just one for this use. Sibling calls alone
contribute nothing. Look at the full type of the variable even at a
partially applied head. See [the definition](../formal/SelectorUseCounter.lean).

Take H to be the number of variable and constant heads in the long
normal form of the right side. For any solution σ of minimum total
head count among long solutions over the problem alphabet and ground
spares, [`whole`](../formal/SelectorUseWhole.lean) gives

    ∑ⱼ count (σ j) < H.

The sum is over unknown declarations, so a component may be called
many times and still contributes only once. For any long solution σ
over that alphabet, `shrink` gives another such solution υ with

    size υ + ∑ⱼ count (σ j) < size σ + H.

Here size adds the head counts of all components. `exists_bounded`
supplies the strict bound whenever the problem is solvable.

On any list ps of syntactic trials for a long ground term t, write
Nᵣ for the head count after the assignment in row r and normalization.
If t has minimum head count over its alphabet among long terms agreeing
on these trials, [`bound`](../formal/SelectorUseTests.lean) gives

    count t + length ps ≤ ∑ᵣ Nᵣ.

For any such t without minimality, `replace` gives one replacement
preserving all rows and saving at least the excess.

## Why the first call suffices

In argument i of the first call of g, choose a fallback for each
further occurrence of g. Use projection i when its sort agrees with
the result. Otherwise use a constant function returning the ground
spare. Keep this choice under lambdas and through all later calls of
g. Give each counted occurrence a distinct switch between g and its
fallback. [The examples](../formal/SelectorUseExamples.lean) include
three nested uses of F of type A → A → B → A, one under each argument.
The earlier [unary count](repeat-head.md) is zero there.

The [size proof](../formal/SelectorUseApply.lean) budgets zero heads
for a disabled occurrence. A projection keeps the budget of the
argument it selects. A spare consumes at most the first argument's
budget, which exists by positive arity. Erasing a whole subtree also
saves the cost of its disabled switches. The [tree](../formal/SelectorUseTree.lean)
and [bundle](../formal/SelectorUseBundle.lean) proofs combine these
savings, giving disjoint intervals to different components. Every call
of a given component uses the same switches.

The main difficulty is bounding how many switches must stay on.
The value supplied for g can itself depend on the switches.
The [support relation](../formal/SelectorUseSupport.lean) handles
families of terms indexed by the settings of all switches.

* At ground type, `Safe n` gives one long form T and a list L of
  switches. Keeping L on suffices to recover T. The budget is
  `length L + n ≤ size T`.
* At function type, after any renaming, applying to any `Safe 1`
  family must give a `Safe n` result. [Reading back](../formal/SelectorUseRead.lean)
  by η expansion gives the same budget on syntax at every type.
  Ordinary terms preserve `Safe 1` under safe assignments.
* For a fixed first-order long template T, [`surplus`](../formal/SelectorUseGround.lean)
  gives `Safe (size T)`. Substituting for its ground inputs cannot
  erase any application in T. Thus, when T has at least two heads,
  changing it arbitrarily at one switch still gives `Safe 1`.

At the first call read back the supplied g to get T and L.
[Three cases](../formal/SelectorUseRoot.lean) suffice.

1. If T contains at least two heads, temporarily assign g the fixed
   T in every argument. Every subsequent switch on g now satisfies
   the one-switch lemma. The fixed T at the first call still supplies
   at least `length L + 1` units after application to the arguments.
   Spend L once to restore the actual assignment. On these settings
   the assignments agree by conversion throughout the arguments.
2. If T returns a fixed leaf, L is empty and all arguments are ignored.
3. If T projects argument i, L is empty and only that argument matters.
   Inside it all fallbacks for g are precisely this projection.

[`Flow.more`](../formal/SelectorUseMove.lean) propagates these cases
through partial applications. The enclosing left side now gives a list
of length at most H − 1. Keep just those switches on and use the size
proof. For a suite, concatenate the lists for its rows.

## Why this leaves width open

In the [reentry problem](../formal/SelectorUseExamples.lean), H is one.
No minimum solution contains even one counted use. In the
[growing-width family](../formal/SelectorUseDepth.lean), for every n
the problem is solvable, has no solution of width n, and **every long
solution has count zero**. The inputs change with n.

In fact [`unique`](../formal/SelectorUseRecall.lean) forces the same
closed long answer even allowing arbitrary extra rigid symbols. After
the forced prefix, the remaining calls must reproduce a word of tags.
[Varying just one bit](../formal/SelectorUseWord.lean) forces the
specific level of its next variable. The terminal tag varies with bit
zero and forces the main call with the constant spare body. Hence the
successive first-order heads use distinct binders.

A bound using only the repeat count cannot control width. The open
question is how to bound the number of distinct live binders on a path
as a function of the input. The proof of surplus cannot simply be
applied one order higher. For example, applying λf. f (f a) to the
identity leaves only a.
