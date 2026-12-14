# Two rows to identify a head

**Lean result, 14 December 2026.** At any comparison budget d ≥ 3,
a loss that cannot be explained by smaller parts fixes one direct
argument position for every table of up to d−2 calls. A single
available leaf test suffices to identify the position. The derivations
of the arguments supplied at that position may vary with the table.

## The head on raw tables

Fix a frame F and alphabet K. Suppose f of type A is inside at d.
Say f is [determined by smaller parts](../formal/CallTransmit.lean)
if for every success on code c, changing its arguments while preserving
agreement on all proper parts of c leaves that success intact. Here the
slot is fixed and the calls are valid inside the comparison model.
Agreement of two arguments compares them on every valid call to their
type, at all slots.

If f is **not determined**, [Routes.focus_outside](../formal/RouteHead.lean)
supplies an argument position k of type B with the same result atom
as A. For any table of N ≤ d−2 calls, form the grid with those direct
argument columns and the ordinary reflected probes. Start with the
column at k. Apply it to [jointly derivable long arguments](../formal/RouteSpine.lean)
on this grid until ground. This gives exactly the ground output column
of f on those calls. This includes raw arguments outside the inside
sets and gives the actual ground values before choosing readback slots.

The [earlier route](../formal/CallRoute.lean) assumes the whole query
list fits. It gives one map with a compatibility property across all
valid queries. Here only k is fixed as the table changes. In particular
at d = 3 we get every single raw call.

## Finding k

Take two valid calls witnessing failure of determination. The
[spine lemma](../formal/CallHead.lean) forces a direct argument head
on every table including these two calls. If the third call supplies
constant functions returning the same x at all positions ending in
the result atom, its answer must be x. This holds even for raw x.

Choose any inside ground success c at slot n of the result atom.
There is at least one, from the first witness. Let x be its value
and y a blank. Number the argument positions from zero. At each
matching result atom, switch the first m positions to constant x
and leave the rest at constant y. Elsewhere use fixed probes.
At m = 0 we get a miss, and at the arity of A we get a hit. So
there is a [jump](../formal/RouteSignal.lean) from m to m+1.

At these two calls all arguments agree on the proper parts of c.
This uses [uniformity of code size](../formal/CallSwitch.lean)
over all successful slots of x. Put the two calls beside any
remaining table. The spine lemma applies again. This time any
direct head other than m would give the same answer on the two
calls, since its value there is the same constant. Restrict the
resulting argument derivations to the remaining table. Thus k
has number m. On the entire sequence of constant tests, success
is now exactly the condition that k has already been switched.
[Uniqueness and transfer](../formal/RouteShared.lean) follow.
Any other inside value with the same sequence of bits has the
same head. Ground heads give literal projection.

## Applying this to a fixed nonleaf gap

Suppose f has one visible leaf on a valid call and a successful
nonleaf on another. Move the second call to the slot of the leaf.
It cannot give the leaf there, by uniformity of code size. The
leaf has no proper parts. So f is not determined. Now suppose g
is inside and matches f on all leaf tests but loses the nonleaf.
Use the visible leaf to identify the same k for both. Its type
B satisfies 2 ≤ order(B) < order(A), since a projection would
leave no gap. See [Routes.gap](../formal/RouteGap.lean).

[Routes.residual](../formal/RouteResidual.lean) applies this to
[the fixed gap](group-loss.md#one-fixed-gap-with-all-leaves-in-agreement)
forced by failure of the stopping condition. The extra hypothesis
for the split is a visible leaf on the component at d = 3. The
position persists at larger budgets using the fixed nonleaf hit
as a fresh switch. For the distinguishing call q, the supplied
argument at k is one value X of type B. There are two calls on
X giving exactly the two original replies, at the original slot.
Both calls can be [fixed at all budgets](../formal/RouteStable.lean)
by finite stabilization. Their arguments need not agree on leaves.

This last distinction matters even for the two terms λf. f a and
λf. f (f a). At a reflected f, their common head is f. It receives
a and f a respectively. The first-order test at a already tells
these two inputs apart. A smaller head type by itself gives no
smaller failing list. **General termination remains open.**
