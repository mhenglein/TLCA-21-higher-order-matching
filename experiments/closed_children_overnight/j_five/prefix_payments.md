# Paying simultaneous debts by advancing prefixes

**An extension of the computable bound at J.**
There can be useful positions before a guard.
A payment can need several slots in order,
with the *same* paying slot required early
on different tracks. We give a way to make
the earlier placements separately on each
track and combine them in one call. Other
calls used to make the placements can incur
further debts.

We keep a shared gap with its original
identity. The [three-test obstruction](two_orders.md)
to replacing such a gap by independent copies
therefore does not apply. This result for
[issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9)
is an ordinary proof for review. The finite
test in section 6 is sufficient. It still
has limitations, including a test on the order
of emissions in the numerical argument.

### Idea

On one track suppose a call B needs first
indices x,y,s in that order, and s must be
before a mark m. There are already suitable
placements for the call somewhere on the
track. Can we put s also just before m?
Not in general. It might then precede x.

Instead insert an extra **prefix**, for
example x,y,s, before m. The original
placements and these new ones can be
interleaved arbitrarily. The first indices
still have the correct order. A single call
can use several such insertions together.
In particular different tracks need not
obtain their early placements from the same
previous call. We must still meet all the
restrictions on any one insertion's other
readings.

A further issue is that when the first s
moves to an earlier place, a new gap made
there moves too. We use one copy of the
call for the original demands on its outputs.
The copy with the extra placements is for
paying this mark. We show how to finish
paying for **both** copies.

## 1. Passing intervals

Use the [first-reading rules](integer_points.md#2-a-passing-interval).
Here are the data we use.

* There are finitely many ordered tracks
  and sets. A gap can be split into
  consecutive pieces in a common order
  across its readers. Every piece retains
  all its set memberships and bits. There
  are also marks, each requiring one later
  payment. Each gap or mark occurs at most
  once per track.
* A passing call places indices at gaps.
  There is a residual gap before, between
  and after placements at one gap.
  On each track take the list of first
  indices. New gaps and marks are emitted
  at first indices, keeping first readings.
  On each set take just presence of the
  indices. For each index take the union of
  the historical bits at its placements.
  Include a presence flag if used. No
  other property of the selection enters
  the table. There are no independent
  initial emissions in this proof.
* A **profile** here specifies a whole
  call, including the operation, directions,
  first-index lists on all tracks, presences,
  unions, and all the resulting instructions
  on new sites. This is finite data. It
  does **not** specify where the first
  indices are. In particular the order
  and incidence of all the fresh sites of
  a profile among themselves are fixed.
* At a payment one index s has the required
  type and directions, occurs on all sets
  of the mark, covers all its bits and is
  read strictly before it on every ordered
  reader. The first s, not the marked use,
  counts. Eligibility ignoring just the
  order comparisons will be called the
  **label test**. Include in that test
  presence on all required ordered readers.
  Marks can be paid independently, with
  no capacity restriction on s.

These are the features of the
[matching scans](bounded_choices.md#5-scans-and-the-second-finite-test).
No test on the order of new gaps or on
the number of parents is needed until
section 6. The order of **first indices**
always matters.

A call can be repeated at residual pieces
of its placements. Repeating just these
placements recovers its profile, because
every old point has kept a piece, and
their comparisons on the tracks persist.
Different uses of one old gap use
different split pieces where needed.
There is no requirement to repeat any
of its old payments. Its fresh outputs,
including its debts, are new.

## 2. The finite prefix test

Suppose that one call A has taken place.
Consider the fresh gaps it has made,
using one residual piece of each. These
pieces have the same order as at birth.
In a later repeat of an available profile
B, we can try placing **additional**
indices at these gaps.

Use the following test on a proposed
list of additions. It applies equally
well to any other specified finite
family of available gaps with known
orders and incidence.

1. On each ordered track the sequence of
   first indices in the additions alone
   is a prefix, possibly empty, of that
   track's prescribed list for B.
2. For each inserted index all added
   set memberships, union bits and
   presence flags already hold for
   that index in B.

The additions use a single order at
each gap, read wherever the gap occurs.
A first s required in a particular
prefix can be tested by including this
condition on that prefix of the gaps.
For n tracks and k indices, at most nk
added placements suffice. Keep the
first of each index on each track.
Removing the rest preserves every such
condition and does not add costs.
The original selection for B will still
be present. If additions are used to
establish an earlier occurrence, one
of the retained first occurrences does
at least as well.

**Union lemma.** Any finite number of
separately successful additions can be
used in one repeat of B, which has
exactly the original profile.

**Proof.** Interleave the placements,
preserving each individual order. At
a common gap concatenate the proposed
words in any fixed order along with
the word of the original selection.
Use the same choice on all readers.
Consider indices i,j with i before j
in the prescribed first list. Every
occurrence of j has a preceding i
in its own proposal or its own
original selection. There are no
other indices on this track, and
the original selection supplies the
whole list. Thus the union has the
right first list. The other data
are unions with no new members.
A new emission may occur physically
earlier but its place among the new
emissions of this repeat is unchanged.
This proves the lemma.

One can thin the combined placements
afterwards, keeping the new physical
first occurrences and witnesses for
memberships and bits. Notice why the
hypothesis concerns every reader of
an added word, even when one wants
to advance an index on only one track.

## 3. A path for each ordered reading of one debt

First take just one passing interval. Fix
a finite set R of profiles for which
original selections are available. We
will repeat them only after they have
all been made. Let m be a mark made by
an occurrence of A. Choose B in R and
one index s in B meeting the label test.

Fix an ordered reader t of m. We keep
a finite state, consisting of

* one profile X, representing a particular
  occurrence and all its fresh gaps, and
* a prefix of its fresh gap list on t
  known to precede m.

Start at A with the gaps strictly before
m on t. Include all A gaps in the
description, not just this prefix. At
a state we can do either of the following.

**Finish.** Pass the prefix test for B
on the gaps of X with an s placed in
the indicated prefix on t. Save these
additions. Do not yet execute B.

**Take an edge.** Pick C in R and pass the
prefix test for C on the gaps of X. Look
at the additions at gaps in the indicated
prefix on t. Their first-index list is
an initial part of C's prescribed first
list there. Repeat C with the additions.
Move to C, with the prefix of its fresh
gaps triggered at these indices on t.

Indeed each of these indices occurs
strictly before m on t, even if its first
occurrence comes from the original
selection and lies **earlier** than the
one inserted. All the new gaps indicated
are therefore before m. We have the
whole ordered family of C's new gaps
on all its readers for the next action,
by the union lemma. No first reading
need be in the same old gap as an
earlier one, nor at the position of a
specified former occurrence of C.

Use ordinary finite graph reachability.
A shortest successful path does not need
to repeat a state. After choosing B,s,
require success for **each** ordered
reader t. The other tracks impose the
ordinary prefix test at each step, with
no position requirement on them. With
no ordered reading the label test suffices.

**Lemma.** With all these paths, a single
repeat of B after the intermediate calls
can pay m at s.

**Proof.** Use the paths in any order.
Retain pieces of all the gaps needed for
the saved additions. Old order, incidence
and the comparison of each such piece with
the unpaid m persist. At the end take the
union of all the saved additions for B.
By section 2 it has the prescribed profile.
Every ordered reader sees s before m by
its own path. All the other conditions
hold for this very B and s. Thus the
payment is legal. The intermediate calls
and B can of course have made further
debts. No other output of the extra calls
is required by this argument.

In particular it is legitimate to have
different intermediate calls for two
ordered readings of the same mark. Using
different **paying** calls on those
readings would not follow.

## 4. Finishing the repetitions

Guess which profiles occur in the interval,
a set P. Require a selection of each in
an original calculation. The following
saturation is on finite sets of profiles.

* Begin with R empty. Add any profile in
  P all of whose new marks have the proof
  of section 3 with the present R. This
  includes every profile with no new
  marks.
* Iterate to a fixed point. Give each
  added profile its first positive stage
  as rank, keeping its proofs using only
  smaller ranks. Call these profiles
  **available for repetition**.
* Even for a profile outside this set,
  a particular mark can have a proof
  using the final R. In this case we can
  omit the demand for this payment from
  the original calculation. Call this
  a **deferred** mark. Defer all new
  marks of the profiles in R, using their
  saved proofs.

**Lemma.** Suppose a finite original
calculation has been made with all
profiles in P and no others. All the
deferred payments can be made, with only
finitely many additional passing calls,
preserving all still needed old gaps
as residuals and all old orders.

**Proof.** For each deferred mark use
section 3. Every repeat in its proof
has rank. Pay its new marks by their
saved proofs. These create only repeats
of strictly smaller rank. Branching
is finite and each path decreases rank
after its first proof. All the original
selections remain available throughout.
No new pending requirement at the end
is created by a rank-one repeat.

This is effective also as a count.
For example let c bound the number of
marks per call, n the number of tracks
and l the number of states used for
any of the path tests, including the
initial state. A proof uses at most
`L = 1 + n l` repeats before charging
their new marks. With r stages a
bound per omitted payment is

```text
N(0) = 0
N(i+1) = L (1 + c N(i))     for i < r .
```

Use N(r). When r = 0 no payment has
been omitted. This counts extra calls,
not the size of the original calculation.

### A simple way to establish coverage

For any given set P try all orders of
the **last occurrences** of its profiles.
In one such order, a new mark at the last
A has to be paid by a strictly later
profile if paid in this interval. A
payment cannot come from the same last A.
Discard an order impossible even by the
label tests. In particular, if for every
remaining order each mark at a last A
has a proof of section 3 using only
strictly later profiles, all profiles
of a successful interval are in R.
This follows by induction backwards in
that order. One can include other finite
necessary tests on occurrence of profiles.
The last-occurrence argument is only
for establishing a hypothesis. In
printing we neither postpone a required
use of a point nor assume that two
occurrences with the same profile had
the same positions.

For example if every new mark has its
private guard and every possible paying
index is first on all the mark's readers,
the added word consisting just of that
index at the guard suffices. More generally
one can use the whole required prefix there
if that word is a legal addition on all
the readers, sets and bits. Section 7
shows a use of other gaps and of paths
longer than one step.

## 5. Payments in a later interval

Consider now the bounded tree of
[intervals, cuts, scans and joins](integer_joins.md#2-finite-data-shared-by-the-whole-calculation).
For each passing interval guess its
own P. Compute R simultaneously on
pairs (interval, profile). A proof
can still use section 3 in its own
interval. It can also use a strictly
later interval J on the path towards
the root. We describe two versions.

### A test using just the guard

Use a protected last piece of the
guard G of m. Carry the type and
allowed directions of m through the
intervening steps as in [the label
rule](bounded_choices.md#the-marks-and-their-labels).
Carry an upper bound on its readings,
memberships and bits. Ignore losses
at cuts and stops and use the fixed
union and membership rules at joins.
Keep all previous bits. Thus every
possible actual reading, membership
and bit of this mark at J is included.
The same is true for the last piece of
G. Do not assume its presence on a
track where m is absent.

At J make the path tests with just
this one gap, with the upper data,
in place of the initial family of
section 3. For each specified reader
its prefix consists of this gap.
All other states are unchanged. Use
the label test for payment with the
upper data. All the calls used,
including the payer, have to be
available in J at a smaller rank.
For an individual deferral outside R
use the final R as before.

In the execution protect the last
piece immediately before m throughout.
If necessary make an extra split.
The remaining pieces are free for all
other purposes. At a scan the piece
passes or disappears with m. A cut
through G leaves this piece on the
same side as m. At a join the two
take their first reading in exactly
the same contributing word, or are
both absent. They have the same
set memberships and historical bits.
These statements concern the last
piece alone.

Use paths only for **actual** readers.
At the first addition of a path some
other tracks might read nothing
instead of the indicated word at G.
This still passes the prefix test,
since the empty list is a prefix.
It adds no further costs. On the
reader in question the addition is
indeed before m. The first repeat now
has its full prescribed profile by
section 2, and the rest of this path
uses the original proof. With no
actual readers the payer alone still
meets all the other demands. In
particular an invisible debt does
not acquire a free payment.

### A stronger finite option

At birth set aside a piece of **each**
new gap of A, ordered with m. Keep
them unused until the chosen interval.
We can take a finite overestimate of
the possible data of this small
family on entry to J. Start with
the actual birth lists, retaining
only these names and m. At a cut or
stopping scan take all possible
prefixes, keeping m with its protected
guard. At a join use the prescribed
list instructions on the restricted
family with first readings. Include
the exact updates on sets, bits and
directions. No insertion can permute
the old family during a passing
interval. Every actual restriction
therefore occurs among these finitely
many cases. This uses fixed instructions
at each bounded step. No common order
on new sites at different triggers
is needed here.

For **each** case require the payment
proof, starting with these data in
place of A's fresh lists, including
the label test for that case. The
payer B and its index can depend on
the case. They are still common to
all its readers. In the real schedule
use the proof for the case encountered.
This option also works with the guard
alone. One may choose the later interval
in advance for a debt, or test all
joint histories of the reserved
family along the path and allow a
different interval in each history.
For the latter, fix how its cuts are
taken before inserting the additional
calls. See below.

### Scheduling

Start with a legal finite schedule
except for the omitted payments.
Run the extra calls for an interval
**at its end**, before any next bounded
step. Work from the leaves up. Queue
each omitted payment for its chosen
interval, including any new debt
introduced by a repeat. Make all the
payments owed here, recursively
including those owed immediately.
First occurrences in old selections
and their orders are preserved on
residual pieces. In any fixed
subsequent scan the extra sites
receive no placements of the old
selection. The original sites still
have exactly their old readings in
the projection deleting the extra
sites and keeping the designated
pieces. The scan gives its old
outputs in that projection. At a cut,
extend the cut of the projection to
the full list, keeping each unused
last guard piece with its mark. At
a join the extra names are distinct,
so deletion commutes with taking first
readings of old names. Support tests
are preserved for old sites. New
sites bear their own additional
charges, covered by the payment tests.
Unused gaps get the empty word.

More explicitly, plan the subsequent
bounded steps on a copy of the current
lists with the old selections and
without any more repetitions. Each
extra piece reserved in the current
lists can be followed through them.
One can take a cut in the first
allowed space after the required
prefix of the projection, retaining
the prescribed pieces at a split.
Any later insertion into these lists
allows a lift of that cut preserving
this choice for the existing sites.
Only pairs of an unpaid mark and
its last guard piece must remain
together. They have no required
separation. If part of a guard
must be retained and the mark
discarded, separate that part first.
Thus a planned joint history for
a new reserved family can indeed
be respected. Other debts do not
compete for its sites. A simpler
option throughout is to use one
interval that works in every case.

All extra calls have strictly decreasing
ranks along the ancestry of payments,
even across intervals. Use the count
of section 4 with maxima over the
finite tree, including the possible
extra start states in l. This also
proves finiteness when later intervals
pay many debts from different branches.

## 6. A sufficient bound at J

Use [the conventions and hypotheses
for integer positions through joins](integer_joins.md#1-the-result).
In particular o has order one, the
order of an arrow is the maximum of
one plus the domain order and the
range order, and J is
`λg:(o → o) → o.g (λv:o.v)` of
order four. The unknowns have order
at most five. Use simultaneous
capture-free substitution and αβη
equality, with no linearity assumption.
Use the same preparation, Exit
condition and finite libraries as
there. Retain the restrictions on
empty probes, stops and the existence
of a common order of new gaps at
each trigger. We can weaken the
**first guard** test as follows.

### The input test

Fix any of the finitely many bounded
trees and its discrete data, including
the bounded operations, lists and labels.
Keep enough finite data to apply
section 5, without any integer positions.

1. Guess the sets of profiles used in
   each original ordinary interval.
   Here record full selected lists even
   when they stop. Include the original
   outputs up to each stop. As usual
   [the finite placement bound](bounded_choices.md#placing-indices-and-paying-marks)
   suffices. We can discard guesses
   incompatible even with a necessary
   finite condition. For instance order
   the last occurrences in an interval.
   For each new mark there must be a
   later possible payer of the required
   type and directions, in that order
   or beyond the interval, including
   exceptional scans. A mark at a last
   occurrence can only be paid later.
   No need to discard any guess if
   these checks are not used.
2. List all possible sets of pairs
   (original profile, passing variant)
   for the [projection of stops](integer_joins.md#5-projecting-out-repeated-stops).
   For an overestimate retain any
   prefix of the indices on a clipped
   track that passes, including the
   empty prefix. Retain all on an
   uncut track. Copy all set inputs,
   unions and presence flags, retaining
   also placements with no remaining
   reading. Use the actual table for
   this variant. Keep directions and
   the identity of every new mark
   including invisible ones. Require
   some pair for each used original
   profile and no pair for an unused
   one. When no stop occurs on a
   track in the original interval use
   no cut on it for this projection.
3. For each joint choice in 2 use
   the second projections as the P's
   of sections 4–5. Compute which
   individual marks can be deferred.
   Exempt a mark of an original
   profile from the first guard test
   if it can be deferred in **all**
   pairs for that profile, in **all**
   these joint choices. The proofs
   themselves may vary. No exemption
   is required.
4. Check the [two local conditions](integer_points.md#two-local-conditions-for-coverage)
   on the original lists, applying
   the second condition only to
   nonexempt marks and their guards.
   All guards are still gaps in the
   first condition. For instance
   several exempt marks can occur at
   one index after the one protected
   initial guard, if any. Their guards
   still immediately precede them.

Require success for all retained
possibilities in the coverage test.
The same original data and the same
discrete choices are used throughout
one calculation. When the chosen
projection shortens a list, keep the
same finite support and direction
rules at later bounded operations.
Use the overestimate in section 5 or
all the histories there, including
losses introduced by the projection. There is no test on
the size of an unknown witness. This
is a finite condition, possibly very
costly. In the absence of ordinary
stops there is no variation in 2.

### Theorem

Under these conditions a sufficient
bound on simultaneous local returns
at J is computable.

**Proof.** For each retained choice
use the [integer record test](integer_joins.md#2-finite-data-shared-by-the-whole-calculation)
with the following changes.

* Restrict the ordinary records to
  the passing profiles P chosen for
  their respective intervals. Demand
  at the root one actual record of
  each of these profiles, even if
  nobody asks for its outputs.
* Omit the payment link for each
  ordinary mark certified for deferral
  for this choice. Keep all others,
  including the payments for marks
  at bounded births. Keep all gap
  outputs, including the guards of
  deferred marks.

This still uses only a bounded number
of fields and requirements per record.
The [finite record lemma](integer_points.md#1-finite-sets-of-records)
uses the nonemptiness theorem of
[Demri and Quaas, LMCS 2025,
Theorem 4.16](https://arxiv.org/pdf/2302.05327#page=23).

For soundness, [execute the records](integer_joins.md#3-from-the-records-to-a-legal-schedule).
Leave deferred marks pending with a
last piece of each guard. The proof
for other payments including repairs
at equal keys is unchanged. There
is no link requiring a particular
position of a deferred mark. Protect
the additional pieces of its gaps if
using the second version of section 5.
One can omit all these extra pieces
and deferred marks from the numerical
projection. No actual points of
the records are lost. All P profiles
have their original selections from
the root requirements. Insert the
extra passing calls by section 5.
This gives a legal finite schedule
with **all** debts paid. A paid mark
can be restored in the actual term
because it repeats the same index
earlier on every ordered reading
and already present on each required
set. This is the [printing argument](bounded_choices.md#6-decision-and-return-bound).
No ordering assumption on the new
gaps of the extra calls is used in
this direction.

For coverage take the schedule of
a written solution with its reserved
guards. Make the windows and all
variants of [the original coverage
proof](integer_joins.md#4-from-a-written-solution-to-positions).
At each ordinary trigger give every
nonexempt guard the left endpoint
as required there. Exempt guards
take windows as ordinary gaps in the
common order. They too can stay unused
until their concrete payment. Their
single use there can take their
entire own window. It need not have
the left endpoint of the *trigger*
window. The argument on input points
only uses the containment of the
chosen key in the trigger window
and common subwindows for tied
readings. The boundary before the
stopping reservations still exists,
since no retained site is emitted
at a stop. A surviving unpaid mark
still has its own guard window.

Take the sets of pairs actually
used by all the variants. They
are among the choices in 2.
All points, including later uses
of exempt guards, have their
incoming links by that argument.
Root demands for each profile use
these same variants. For every
link still required at a new
ordinary mark we have a nonexempt
guard. The [payment proof with
carried lower bounds](integer_joins.md#why-the-debts-still-have-simultaneous-witnesses)
therefore applies with its original
left endpoint, including the extra
readers after clipping. The paying
record itself may use an exempt
guard of some **other** mark. In
this argument it can take the left
ends of its own placement windows
as usual. Their availability does
not require any deadline at the
birth of that other mark. At
bounded births keep the original
fixed positions. This supplies
every required link, proving
coverage.

Consequently rejection permits
zero. On acceptance print the
solution, or find one by enumerating
the original syntax after this
positive decision. Restore the
open or pure convention including
inhabitation. If Q is the list
size, M ≥ 1 bounds the number of
tests to a single child from a row
in the original rules, and e is
the largest ground head count along
a branch of the resulting long
body, use `Q Mᵉ` as in [the original
count](integer_joins.md#6-the-count).
This is a computable bound on a
sufficient witness on this class.
It makes no assertion about the
sizes of arbitrary witnesses.

## 7. Examples and checks

These are examples of the finite word
problem. They test steps of the argument.
We do not claim these are libraries
of matching inputs. In particular
new names in the matching calculation
start without historical bits. For
these examples one can instead use
one set per bit and ask for the same
unions by index presence in those
sets.

### A solution lost by the old record test

Use [the one-track example](integer_points.md#how-the-test-can-lose-a-solution).
An initial gap a supports the one
index of A. At it A emits W,G,m in
that order. B requires x,s in order,
with x only at W and s only at G.
Use separate bits on a,W,G with
exact unions. Only B at s can pay m.
Require at least one A, for instance
to supply W. The old record test
would need an A with least key.
Its payer would need an x strictly
before this key, impossible since
x must come from another A.

With the new test B has rank one.
At the last A a B must occur later.
For each A add x at its W and s at
its G in a repeat of B. These are a
legal prefix, so A has rank two.
Thus omit the links from A to B.
There is no least-key problem for
A any more. For example make two
A records on keys 1 and 2 and one
later B taking x from the first W
and s from the second G. Repeat B
to pay the two debts as above.
A physical two-call solution also
exists. The separation is between
the tests, not between solution
sizes.

### Different routes to the same payment

Here is the two-track table in
[the checks](prefix_payments.py).
All costs are bit masks with exact
unions. A dot denotes the empty list.
Each call emitting names has just
one trigger on each emitting track.
The letter immediately preceding a
mark is its private guard with the
same bits.

```text
       first lists    index costs     fresh lists    gap costs     payment due
A         k  k        k128             WGm  WGm      W1 G2         m at B.s
B        xs  ys       x4 y8 s14          .  .
C         r  r        r1               XHc  .        X4 H16        c at D.z
E         r  r        r1                 .  YKd      Y8 K32        d at F.z
D         z  .        z16                .  .
F         .  z        z32                .  .
```

All the calls already have selections,
but the old B selection is late on
both tracks. In A's gaps alone x
and y cannot be placed at all. Even
ignoring bits, at either shared gap
x would be visible on the second
track and y on the first. Just s
would be too early in the first lists.

Repeat C with r also at W. Then X
precedes m on the first track. Repeat
E with r also at W. Then Y precedes
m on the second. Add xs at this X
and ys at this Y in a **single**
repeat of B. It still has the other
placements making up the full costs.
This pays m. C and E each have a
debt of their own, paid using z at
the corresponding guard in D or F.
Thus B,D,F have rank one, C,E rank
two and A rank three. Deleting either
intermediate or either terminal for
the intermediate debts prevents this
rank proof for A.

Run `python3 -B prefix_payments.py`.
It checks 14,490 interleavings with
words of length at most four on up
to three indices. It computes the
paths and ranks on both tables and
the four deletions. It executes 11
calls on two tracks, paying all five
marks. It checks 5,760 cuts and list
joins, 3,552 retaining the protected
pair. These finite tests do not
implement the full record decision
or verify the argument in Lean.

### Remaining question

A selection from an unrelated source
can have a needed index early while
relying on other positions outside
the displayed family for its preceding
indices. The prefix test places extra
requirements on such a payment.
A failed path search is inconclusive.
The general return bound at J remains
open here. In particular incompatible
orders of emissions at a common trigger,
new emissions at a stop and the
Exit condition still need treatment
outside the cases covered by this
and the other tests.
