# Combining answers on a failing list

The [finite search](../formal/LimitTest.lean) remains open in general.
Two arguments use three rows in different ways. The first works without
the extra hypotheses of the second.

## Combining two answers

Fix an atom i, any budget of at least three and a list of ground
requirements. Each gives an assignment of inside values to a common
context, a slot and a successful code. At each requirement let x be
one inside ground value giving that answer. The values, slots and codes
may differ across the list. For a term `f : i → i → i` in that context
suppose only that `f x x` gives the required code in each row.

[Lean proves](../formal/ForkCombine.lean) that a common term exists
exactly when each of the following two sublists has one.

* Keep the rows where f is literally the first projection.
* Keep the rows where f is literally the second projection.

The two answers may differ. Apply f to them in order. Its nonprojection
rows necessarily succeed. The equations defining the sublists hold on
the **full** carrier. Values supplied to f in the combining argument
need only be inside.

Consequently a list that fails but succeeds on deleting any one
requirement forces every such f to be the same projection everywhere.
For a failing list of **groups**, one projection sublist must still fail.
If deleting any one group suffices, that sublist meets every group.
This does not force projection at every row of every group.

### Why this works

[The key lemma](../formal/ForkProjection.lean) is local to one row.
Suppose x and `f x x` give code c at slot n but `f y z` does not.
All four values f, x, y and z are inside. Look at `f x z`. Its answer
determines whether changing the first or the second input alone loses
the success. In the successful pair the coordinate to be changed is x.

All successful slots of x have the size of c, by
[CallHead.uniform](../formal/CallSwitch.lean). Thus moving from x
to any inside input preserves all its proper-subtree successes.
Use these two pairs and **any** third pair at **any** slot to
[open the inside function](../formal/CallHead.lean). A rigid head
would preserve the success in the second row. Hence the common head
is an input. The unchanged input cannot explain the loss. The
[spine argument](../formal/CallRoute.lean) gives the selected input's
reply also at the third row. Its equality clause holds without
validity there. This proves literal projection by extensionality.

### Connection to nontermination

[Matching.Fork.unbounded](../formal/ForkEscape.lean) starts with
`¬ LimitTest.Suffices P`. For the same fixed unknown type as
[CallSource.unbounded](../formal/CallEscape.lean), every comparison
budget at least three and every sufficiently large cap M give a
permanent column at a critical type with a shortest failing list
of more than M individual calls on at most M original rows. Two
requests on one row have no common successful lower request.
Open every call by adjoining its arguments as ordinary variables.
For **every** binary combining term in this extended context
the projection conclusion holds on that very list, provided the
diagonal preserves the column's required replies.

Abstraction converts any common ground answer back into an answer
to all calls. Conversely a deletion answer at the original type gives
a ground answer on the other calls by applying it to the new variables.
There is no assumption that the permanent column has a term.

## A single lost call shared by all retained rows

Start with a world of inside columns, including every constant inside
column. Choose a distinguished row r, a nonempty retained set S, and
a seed s in S. A test is accepted when success throughout S implies
success at r. Fix one quotation test G, for example the original
target under its binders.

In a three-row world each given may be pulled back through either of two
maps, independently. For the following pairs of maps require that every
derived output passing G on rows 1 and 2 also passes on row 0.
Each triple lists the images in row order.

| First map | Second map | Range |
| --- | --- | --- |
| (r,s,r) | (r,r,s) | once |
| (j,s,j) | (s,s,j) | each j in S |
| (s,j,s) | (j,j,s) | each j in S |

Under these hypotheses [Matching.Fork.loss](../formal/ForkLoss.lean)
lifts a loss of G at r after success on all of S to **one given at one
valid call with one selected reply**, succeeding throughout S and
failing at r. Constant givens cannot witness a loss. The hypotheses
quantify over derivations at the specified budget, which may admit
more outputs than terms.

[The application step](../formal/Fork.lean) comes from the
[paused draft](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/087dc455b3e9b7795e1d1653881013321c6deea9).
For a successful diagonal the crossed tests first give success on the
two sections through the seed. Acceptance on each section gives the two
successes needed for the first test. [At a reflected head](../formal/ForkTransport.lean)
split the selected prefix using the seed. For ordinary heads fix the
argument at the seed in one section and use a continuation on the
argument in the other. An outer induction on input order handles
all inside continuations. The inner derivation induction opens
lambdas at a constant valid argument for common calls and a probe for
quotation. This proves the lift even for continuations without terms.

### Two limits of this test

* At one atom take target `h (h a)` and inputs `x = λs t.h s`,
  `y = λs t.h t`. Both depend only on proper subtrees whenever
  constructing an answer. The term `f (h a) (g a (h a))` succeeds
  at (x,y) and (y,x) and fails at (y,y). Thus the first hypothesis
  can fail even inside one bounded class.
* Conversely take an arbitrary number of labels, a visible closed
  target `h a`, and variables `X_j : i → i` equal to identity except
  at label j, where they return the everywhere blank probe. The terms
  `X_j (h a)` each miss exactly j. In each of the three-row worlds
  every such given is a triple of identities and blank functions with
  entry 0 equal to entry 1 or 2. These triples preserve the relation
  requiring every common slot and code success at 1 and 2 to hold
  at 0. Indeed a success on both outputs requires two identities,
  hence three. Lift the relation pointwise at arrows. Every fixed
  inside column preserves it by pulling the one-row derivation to
  three positions. For this induction reflected constants and probes
  preserve common successes by splitting application and opening
  quotation, as in [RootOrder](../formal/RootOrder.lean). Thus all
  three checks hold, yet the different losses can require arbitrarily
  many variables. The fixed term `h a` works on the whole table.

These examples are mathematical checks. A matrix of losses alone does
not imply failure of simultaneous realization. The projection result
uses the fact that no common term works. It leaves open how to deal
with a combining expression whose diagonal already fails on some
requirements.

## A sufficient check on the given values

[NeutralChoice](../formal/NeutralChoice.lean) gives one way to verify
the mixed-world assumptions. Fix a code c. At ground type, compare
three values at each slot. The success bit for c in the first row
must equal the bit in the second or third. For every proper part of c
it must equal both. At arrows require this relation on the outputs
whenever the inputs satisfy it. All arguments in the full carrier
are tested. This is a finite condition.

In an application assembled from a rigid head the two pieces of a
successful code are proper parts, so all three success bits agree.
Quoting an abstraction uses the same argument on all rows and tests
a proper part of the enclosing lambda. These two facts give closure
under all derivations with a budget of at least three. In particular
every constant inside column satisfies the relation.

For two rows i,j of the given world, call them related in that order
if the triple (i,j,i) satisfies the condition on every given column.
[NeutralLink.shared](../formal/NeutralLink.lean) proves the common loss
above when r is related to s and every retained row is related to s
in **both** orders. One can exchange the last two positions of a
triple. This supplies exactly the two maps in each of the three tests.
Use the [ground formulation](../formal/RootStable.lean) first.
For a lambda code the proper body already forces equal quotation
outcomes in this argument.

The restriction is substantial. With c the code of `F a`, the
triple of Church numerals (one, two, one) fails the condition, by
[`one_two`](../formal/NeutralLink.lean). The numerals agree on every
[fixed leaf predicate on inside inputs](../formal/StarUnary.lean).
Agreement there alone cannot justify the step. In contrast, a change
at a single **ground** position that preserves and reflects all
proper successes meets the triple condition at once. This is used
in the [fixed-prefix count](branches.md).

[The exact loss](../formal/NeutralExact.lean) under this condition
has the original ground code, slot and result atom. Indeed on the
common call use its same inside arguments in all three rows.
Applying the relation to the given at r, s and r yields agreement
between r and s on every proper part. A selected success reachable
from the root and lost at r after success at s can therefore only
be the original triple. This sharpening uses the extra condition on
the given columns.
