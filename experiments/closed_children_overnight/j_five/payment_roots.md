# Finitely many first payers, unbounded further payments

**An order-five bound allowing conflicting slot orders.**
In each ordinary interval suppose each new mark is
initially read on at most one ordered word. This word can
vary with the mark. Set memberships are unrestricted.
Then there is a computable sufficient bound on simultaneous
local returns at J, under the Exit and empty-probe conditions
in section 1. There is no acyclicity, single-parent, common
order or height test. A bounded join can turn a single reading
into many.

More generally, the proof only needs a computable bound
on the number of incomparable *first* debts in section 2.
This is a mathematical argument for [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).
It is not a proof for arbitrary J inputs.

### Why this changes the problem

The [two-table example](payment_cycles.md#6-how-far-the-positions-can-matter)
needs arbitrarily long chains as its starting words grow.
In that example there is just one ordered reader of each
new debt. We can deal with it without first knowing the
necessary length of a chain.

We label the debts in the original calculation so that
one end selection can pay all the debts of one label.
The selection can make further debts. Those need not go
to the same finite list of payers. Their whole payment
tree uses only positions in the display **before** the
end selections. That display already has a finite diagram
description, because only the labels of the original
debts have been used in computing it. We can therefore
test the extra trees by a least closure on the diagram.
In particular the number of extra tracks does not depend
on the depth found by the closure.

## 1. Setting and two earlier lemmas

Use the [word rules and scope](payment_tracks.md#1-problem-and-scope).
The single atom o has order one. Arrow order is
`max(1 + domain order, range order)`. The target
`J = λg:(o → o) → o.g (λv:o.v)` has order four.
The unknowns have order at most five with arbitrary
repetitions. Use simultaneous capture-free substitution
and αβη conversion. Use the [same preparation, support
tests, printing proof and Exit condition](bounded_choices.md).
Assume the ordinary empty probes pass without fresh
emissions, allowing the usual free initial reserve.
Individual bounded operations have no such restriction.

Read the bounded tree of operations from leaves up.
It has unbounded ordinary intervals with fixed colours
and finite operation tables. A position in a gap can
receive one slot index. We can subdivide the gap in a
common order on its readers. A mark at a split requires
a later slot with the specified type and directions.
Each word W containing the mark must have the slot
earlier. A set containing it must have the slot too,
and its historical bits must be included in the union
at the slot. The same slot at the same step pays on
all readers. Even a mark with no remaining readings
needs a slot.

Two facts used below are important.

1. [End reservations](end_calls.md#residual-lemma).
   Save a piece after each placement of a call, after
   any emissions there. The surviving pieces at the
   end of the interval give one **passing** selection
   for the same operation. On a shortened word they
   yield a prefix of its original first-index list.
   All set inputs, charges and placement flags are
   unchanged. The pieces can be left unused and
   separate. They are available jointly, even with
   the other pieces actually required at the end.
2. [One prefix per paying slot](payment_tracks.md).
   Give a finite label to every mark of the original
   calculation, at birth. Each label has one later
   payment. Track all its costs by unions. Track
   ordered readings on each word W by a flag and
   a copy P of an initial part of W strictly before
   every mark of this label. A clear flag guarantees
   absence. A set flag can overestimate presence.
   At payment require the slot on each flagged P.
   This is a finite diagram calculation over a bounded
   tree, using the [word lemma with unrestricted stops](common.md#4-the-projection-argument),
   [passing closure](restore.md), [pieces](promote.md#5-keeping-several-pieces-in-a-word)
   and [auxiliary tracks for memberships](end_calls.md#adding-tracks).
   In particular we have a diagram **at** an interval
   exit before checking the selection of a payer.

A diagram describes points representing gaps. A point
has at most one reading on each piece. In a concatenated
word use its first reading. The diagram promises any
finite disjoint family of its point types in any
allowed joint comparison. One point can be on many
pieces with different positions or ties. Comparisons
of boundedly many points form a finite set. At a
specified subcomparison we can extend to the whole
comparison, keeping the specified positions. For new
bare positions not tied to specified ones we can
avoid any other finite list. These are the [comparison
rules](runs.md#1-finite-descriptions-with-dense-sets-of-keys),
with [bounded nesting](faces.md#2-ordered-positions-with-bounded-nesting).
They hold for shared nonbare keys, since all the
prescribed children at such a key are available.
The calculation covers concrete runs before optional
identifications. The upper flags and prefix estimates
may be exact in coverage.

## 2. How many first payers?

In a concrete schedule keep a mark passively even
through a step that was to pay it in the same
interval. Only until exit of the interval is needed.
Delaying the payment in this record does not affect
the old selections. On actual payment a mark just
repeats a letter already present in the word or set.
A stop can remove its ordered reading, even if the
stop was at the very slot used for payment.

Group ordinary births by the following finite data:

* the interval of birth, type, direction requirement,
  set memberships and bits there;
* the location of payment, meaning an ordinary
  interval, or an individual bounded step and slot.

For an interval of payment do **not** specify which
of its occurrences pays the mark. No mark can be
paid off the path from its own birth to the root.
Bounded births, including at leaves, can use one
group per mark.

At exit of the birth interval order the demands
within a group. Say a controls b if a has at least
the ordered readers of b and is no later on any
of b's readers. These are positions of the passive
marks, not of their presumed guards. Costs on sets
and historical bits in a group still agree, since
they do not change for old names in an interval.
An invisible ordered demand is controlled by any
other in the group.

**Sufficient hypothesis.** There is a computable
bound l on the size of a subset controlling each
group in a schedule supplied by coverage for
a solution, whenever one exists. For example
one can bound the number of minimal elements,
counting only one up to mutual control. The
hypothesis is sufficient also when the bounds
are given separately per group.

With at most one ordered reader at birth, use one
earliest surviving mark per word in the group.
A mark cannot gain an ordered reading within its
birth interval. If none survives use any one mark
of the group, unless empty. Thus the maximum of one
and the number of ordered words suffices. The same
count works with only one reader at exit. The
condition at birth can be tested on all finite
ordinary entries of the coverage libraries,
including stopping entries, **before** the
unbounded search. The test concerns marks only.
For example one mark read on an arbitrary number
of sets and one W is permitted.

### Redirecting a whole group

Partition a group into at most l parts, each with
one controlling mark in that part. Use a separate
label per part. A minimal controlling subset can
be chosen with no two distinct members controlling
one another, so each chosen member may indeed keep
its own part.

If the controller has a bounded payer, keep that
payer and index for the whole part. Otherwise
take its actual ordinary payer B in the stated
interval, with index s, and choose the **reserved
end selection of B** for the part. We will run
a fresh copy of this selection at the end. Call
this first added payer a root. There are boundedly
many roots over the entire tree. B itself remains
in the original calculation, with all its own
original outputs. Two labels can choose separate
roots even if B was the same occurrence.

**Lemma.** This choice meets all original demands
in a part, assuming for now that the new marks of
the root can be paid.

**Proof.** If the controller is paid in its birth
interval, every surviving ordered reading of the
controller has the reservation of its paying s
strictly before it. If this reservation had been
cut away, the controller could not have survived.
So the same is true for each controlled mark.
Membership and bit data are unchanged. The first
s of the end selection is early enough.

If payment is later, carry all the marks to it.
On a scan a retained controlled occurrence still
has the earlier controller. At a join take the
first list contributing the controlled reading.
The controller contributes there or in a still
earlier list. Every new membership or support bit
of the controlled mark occurs also for the controller,
by the union rules. Both type and direction
requirements undergo the same update on the
common path. This proves control up to the
bounded payer or through to the interval of B.
In the latter case continue passively to exit
there and use the reservation argument again.
The same applies to the singletons from bounded
births. A later payer does not have to occur
earlier in the original schedule than the
payments it replaces. Within one interval
every root is after all the original births.

No other order test is imposed on the chosen
positions of the roots. All bounds imposed
so far concern the old marks. The actual
selections for all roots can be made disjoint
by taking separate copies in the corresponding
reservations of each B. They can be kept
disjoint also from all subsequent requests
for old gap pieces. These are common ordered
splits. The extra copies used for the same
old selection do not remove any strict
comparison. This proves the lemma.

## 3. What the finite procedure guesses

Under the hypothesis of section 2 enumerate the
bounded tree as usual. Give the original births
labels from a finite list of the indicated size.
For every label specify a bounded payer and
index, or one root with a prescribed passing
profile and index. All profiles are from the
finite libraries, with the [placement bound](end_calls.md#1-scope-and-word-operations).
Choose only payers on the path and check
the type and direction conditions on the
whole route. Use the calculation in section 1
with no payments in the original unbounded
parts of the intervals. So far nothing requires
the number of roots to be minimal or the labels
to describe actual controllers. Controllers
are used only to show coverage.

At an interval exit apply the [boundary
filter](payment_tracks.md#boundary-filter).
Before dropping any labels paid at this exit
we have a diagram D with P tracks for labels
with set flags. Use the following tests on
this **same diagram**.

1. For each root here require a selection of
   its prescribed profile. Its paying slot
   must satisfy every estimated set and bit
   demand of the label and be present on the
   corresponding P for each set flag. These
   are the [individual payment tests](payment_tracks.md#4-individual-operations-and-joins).
2. Require that the selection can also pay
   for its new marks by the trees in section 4.
   Their vertices are **not** added to the
   list of labels. A branch within this
   interval can be as long as the finite
   closure will require.
3. Keep D for old gap demands from above,
   with the paid labels and copies removed.
   For each other label keep its previously
   chosen prefix and upper flags and costs.

All added calls will pass. None of their
output gaps need be used. In checking 3,
extra marks assigned to a later step by
2 must be covered by the information
**already** retained there. The following
rules ensure precisely the implication
we need.

## 4. Further payments on the diagram

For this section D includes all the copies
from before the tests in section 3. A node
is one simultaneous selection of D points with
indices giving an ordinary passing profile e.
The points it actually selects are disjoint.
It may place indices many times, but first
positions on real words, witnesses for
memberships, bits and flags and, for roots,
the readings on the prefix copies suffice.
Thus use a bound of the number of indices
times the total number of pieces and auxiliary
tracks, with one further witness per index
if needed. Check e by the real rules only.
A copy is not an extra condition on whether
an added call passes.

Fix one new mark m of this selection.
On each ordered reader t take the position
p(t) of the first index triggering m there.
This is well defined because there is no
independent ordinary front emission. Use
one of the following options, independently
for each new mark.

**Child.** Use another such node and one
slot s with allowed type and directions,
its required memberships and bit inclusions,
and first s strictly **before p(t)** on
every required t. It must itself satisfy all
the tests on new marks.

**Forward.** Take a label whose payment
is in a strictly later interval or bounded
step on the path above this exit. Check
the type and direction requirements for
this m against that announced payer.
Its estimated memberships and bits at
the current exit must include those of
m. On each t reading m require:

* the label has its flag set on t;
* the triggering position p(t) is **outside**
  the prefix P for that label on t.

The second test asks about this position,
not the index name on all tracks. For
example if one gap gives that first
placement on t and another on u, check
the copy belonging to each word on
its own winning point. With one reading
per word this is a support check. If an
old gap occurs on several pieces, it
counts as in P if present in any piece
of that P. The condition suffices even
when the first actual mark represented
by this flag is later. No actual mark is
needed to justify a previously conservative
flag.

### Finite least closure

Take the type of a node to include its
whole bounded comparison in D, with the
real orders, the copy readings and all
of e. There are finitely many types.
Initialize an empty set. Add a type when
for each of its new marks there is either
a successful forward test or a child of
a type already admitted. Test the child
by a joint comparison with the parent.
All its selected points must be disjoint
from the parent's. Check all the strict
comparisons in that one joint comparison.
Keep a first derivation for each success.
Nodes with no new marks are admitted at
the first stage. Iterate to stability.
For each root require one admitted type
satisfying its tests of section 3.

**Lemma.** These are finite and simultaneous
existence tests for the indicated trees, even
with an additional arbitrary finite disjoint
demand for the old diagram.

**Proof.** A concrete finite tree gives
membership by induction up its branches.
Conversely take the root comparisons and
the additional demand. Realize their union
disjointly. No comparison between a root
and an additional point, or between two
roots, was prescribed. Extend the comparison
of each node separately to those of its
children, fixing all its own points.
This uses the finite extension rule of
section 1. A child can request exactly
the same *nonbare* keys as its parent.
At those keys the required children
on the indicated tracks are available.
No new bare position can be tied to a
specified bare one since the selected
points are disjoint. Thus at each finite
extension choose the remaining keys and
numbers to avoid all other bare positions,
keeping any prescribed ties within the
child. Elements of another branch that
straddle a specified position do not
restrict this extension. No comparison
to those elements is required. Descent
in admission stage terminates. Use the
joint promise of D **once**, for the
whole resulting display including the
additional demand.

Conversely, if an original finite display
is being lifted to the diagram, include
the positions of the whole forest in the
finite family to be lifted. Distinct
positions can first have separate pieces
in small intervals. The coverage promise
gives the joint orders and all needed
incidences, hence the parent and child
comparisons. This proves the lemma.

## 5. Soundness across the exit

Take the actual display promised by D, including
all the selections of section 4. Make the extra
calls in parent-before-child order on their
separate positions. The first-index lists and
the data of each selection persist, because
all these calls pass and leave unused positions
alone. For a child payment the mark was made
within the triggering placement. A position
strictly earlier than that placement on the
word is strictly before the actual new mark.
All the projected comparisons in the child
test are therefore sufficient, on the same
payer.

At a root, the prefix promises and the old bit
and set estimates justify the payment for
the original marks. When restoring a paid
letter it repeats the paying slot wherever
required. This cannot create an earlier
occurrence. The orientation remains the
announced one at the split.

A forwarded mark is inserted at a position
outside P on each of its readers. Every old
first reading in P therefore precedes it.
Here P is an initial part of the word of all
selected and retained positions together, by
the boundary filter. Even if a selected
position has several physical representatives,
the **first** one was outside P, and they all
follow that prefix on the word. No requested
old position is inside the placement. The
unchanged flag and P, now restricted to
remaining old demands, are thus correct also
for the new marks. Bits and memberships were
checked by inclusion. This is the reason to
test positions against the **stored prefix**,
not just against a possible guard at some
other call.

Leave every other output gap of these calls
empty, including all optional words next to
new marks. Continue with the old diagram.
Whenever an old position is used again the
original computation can leave a separate
piece for it. A bounded scan or join above
this exit therefore has exactly the original
comparisons on old positions and the stated
upper bounds for payments. The [rules for the
copies](payment_tracks.md#4-individual-operations-and-joins)
carry these promises to the announced steps.
This proves soundness across any bounded
number of exits. No step requires an arbitrary
new placement in an already fixed old display.

## 6. Coverage of the extra tests

Use section 2 on a concrete solution. In this
proof fix the actual original selections
throughout, with the reserved positions set
aside. Keep all the labelled marks passively
until their advertised payment. Project the
original calculation to the gaps, accounting
for payments at bounded steps and at the
announced exits. Use the exact prefixes for
the still pending labels at each exit. The
original selections remain legal, since
at their original payment a mark could
already be omitted. The tests on restored
letters are justified at their new payments
by section 2.

Fix one root to be realized at this exit.
Start its tree at the reserved selection of
its actual representative B. For each node
with original representative A, and for each
m it emits, consider the corresponding site
of A. The end profile has the original set
and bit costs. On any track t on which it
makes m, A made the original m **before**
the reservation at p(t). Indeed this same
first trigger and all preceding indices
survived. If the original had a later stop
before this reading, that reservation could
not have survived it either.

* If the original m had a payer C **in this
  interval in the original schedule**, take
  a child using the reserved selection of C.
  Its first paying index is strictly before
  the passive original m on each of these
  tracks. Thus it precedes p(t). It has the
  required set and bit data. Use the actual
  C, even if the original m as a member of a
  group now uses a different root. These
  children are fresh repetitions, not
  redirections of the original m a second
  time.
* Otherwise its own label is external at
  this exit. It was grouped only with marks
  also payable beyond the interval. On each
  required t its passive reading is still
  present before p(t). So the flag is set
  and p(t) lies outside the exact prefix.
  The label includes every needed other
  cost of this m. Use the forward option.

This distinction avoids assuming a decrease
through the grouped assignments. Within
the tree every child refers to a strictly
later **original** occurrence, so the tree
terminates. The trees for the finitely
many roots here are finite, though we have
not bounded them by the number of plans.
Give each use its own disjoint copies of
the reservations. Strict comparisons through
a passive mark are preserved. At every exit
the original history can supply this finite
demand together with all actual subsequent
requests, by the disjoint subdivisions above.
Thus the exact-prefix coverage of the
diagram and the lemma of section 4 give
all the tests.

A later exit need not have guessed the
additional forwarded marks as original
births. Their comparisons are already
implied by the prefixes and costs of their
labels. No separate agreement of two
independently chosen diagrams at a join
was assumed.

## 7. Decision and return bound

For each retained choice of bounded data
make the diagram calculations from leaves
to root. At each exit section 4 terminates
on the current diagram. Keep the output
only on success. Apply the final tests and
require every payment settled. Sections
5–6 give both implications. One can also
read an upper bound on the extra tree
height from the number of node types on
each diagram. The size of that diagram
depends on the input and the number of
labels, which were fixed **before** the
closure.

On rejection use zero. On acceptance print
a solution or find it by enumeration after
this decision. Restore [the original lists,
the open or pure convention and inhabitation](uniform.md#1-scope-and-the-spare).
With the original list size Q and maximum
ground head count e on a branch of a long
body, use `Q Mᵉ` for M ≥ 1 bounding the
tests from a single row to one child as
in [the count](bounded_choices.md#6-decision-and-return-bound).
This completes the claimed sufficient
computable bound.

### Remaining obstruction

Two marks of one label can be early in
opposite orders on two words. Choosing
the earliest separately on each word
need not give a possible common payer.
In particular [two calls with the same
profile](payment_depth.md#example-requiring-different-plans)
can have incompatible plans for their
new debts. The proof needs a bounded
number of first payers, not a bound
on the depth of their plans, and does
not supply this number for arbitrary
shared marks. The Exit and initial-probe
restrictions remain separate.

## 8. Checks

Run `python3 -B payment_roots.py`. The
[controls](payment_roots.py) check 15,112
controller comparisons under cuts and list joins,
and 85,152 forwarding tests allowing repetitions.
There are 18,384 cases in which some later point
has the index outside the prefix but the first
point fails. Five positions read in reverse order
on another word are pairwise incomparable.

For the [growing layouts](payment_cycles.md#6-how-far-the-positions-can-matter)
freeze the layout just before the forest, with
a guard Gⱼ at Yⱼ for each j from 1 through n−1,
and G₀ before Z. Leave K gaps unused. These are
a subdisplay available after the calls of the
upper bound there. Take n from 2 through 65.
The least closure for a root paying Z first
succeeds at stage n in each case, counting B at
stage one. The program tests 6,240 selection
descriptions on the displayed lines. An x at
Gⱼ precedes the residual piece of Yⱼ. This
is one node for each of n−1 edges plus the
last node, consistent with the earlier lower
bound. This tests concrete orders and membership
of the closure. It does not implement general
diagram construction or check the argument
in Lean.
