# Using passing calls at the end of an interval

**An order-five bound with arbitrary orders
at a placement and arbitrary emissions at a
stop.** This uses a finite test on the payments
introduced by repeated operations. Unlike the
[integer argument](integer_joins.md), it does
not use any condition on the first gap of an
emission or on the order of gaps in it. It
still needs the earlier Exit condition and a
restriction on initial probes. These are
ordinary mathematical results for review
on [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).

Suppose a step A inserts a slot at a gap.
Save a small piece of that gap **after**
the insertion. Do this for every insertion.
At the end we can still use those pieces.
If the slot stopped one track, the saved
piece is gone on that track. It need not
be gone on others. A repeated selection
made at all the saved pieces now passes
everywhere, even when the original A
did not.

This gives a finite supply of profiles
of passing calls that must be possible
at the end. We test if these calls can
be used to pay for all the unbounded
operations by [advancing prefixes](prefix_payments.md).
If so, we can run the calculation for
ordinary gaps without these debts and
restore them only on printing. The
proof has to account also for the
bounded operations, whose own debts
need not have this property.

## 1. Scope and word operations

Use [the preparation and finite tree](bounded_choices.md#1-lists-holes-and-observations).
The atom o has order one, arrow order
is the maximum of the range order and
one plus the domain order, and
`J = λg:(o → o) → o.g (λv:o.v)`
has order four. The unknowns have order
at most five with arbitrary repetitions.
Use capture-free simultaneous substitution
and αβη equality. A prepared before test
wants g I, an inside test a ground pin p.
There is a spare b. The term being sought
cannot use g or p. Use [the same conventions](uniform.md#1-scope-and-the-spare)
for extra names, pure inhabitation and
restoring the original lists.

Use the reduction with the **Exit**
condition of [the word calculation](bounded_choices.md#2-the-finite-tree-of-operations).
Take its finite tree of bounded operations
and ordinary intervals. Fix the discrete
choices including the finite instructions
at joins. Between bounded operations:

* There are ordered words W, sets U,
  historical bits and allowed directions.
  A gap can give any number of consecutive
  pieces in common order. Marks with
  guards are debts. A payment uses one
  slot at one later step on all readings.
  Use the [exact rules](bounded_choices.md#placing-indices-and-paying-marks),
  including payments for marks now invisible.
* A step selects positions in gaps, with
  one index per position. On ordered tracks
  it consults the first indices and emits
  at them. On each set take presence and
  for each index take the union of the bits
  at its placements. Record also whether
  the index has a placement. Use these
  for the [profiles](prefix_payments.md#1-passing-intervals).
  Include the **full** first lists on input
  even beyond a stop. Keep new names and
  their profiles even when not read.
  Try all selections of size at
  most `k(n + u + f + 1)` for k
  indices, n words, u sets and f
  bits. One first reading per word
  and one witness per set, bit and
  presence flag suffice per index.
* Only inside words that may end in b
  can be stopped or shortened. A prefix
  on one such word determines the scan
  through it. On other words and sets
  the result does not depend on shortening
  this word. In particular a test in U
  using the full ordered W has a W that
  cannot be shortened. An actual stop
  here has endpoint b, since the bounded
  live steps have been separated.
* Assume that ordinary empty probes
  pass and have no emissions. A free
  common first gap, with no membership
  costs, can be reserved at entry as
  in [the earlier transfer](integer_joins.md#the-exact-features-of-the-words-used-here).
  We do not assume this of a compulsory
  fresh mark. All other ordered emissions
  of an ordinary step, even those on a
  stopping index, are unrestricted. A
  name can first occur at different
  placements on different tracks.

Call a mark made at a leaf or bounded
operation **fixed**. Their number over
the whole tree is bounded before the
calculation. All other marks are
**ordinary**. A fixed mark can depend
on the choice of operation and its
finite data. We do not yet know its
payer.

## 2. What can be repeated at the end?

Take a finite run through one interval,
including arbitrary stops, in the
original rules. Keep unselected gaps
and their residuals. No step in an
interval changes the label or set
memberships of an old gap. Each gap
can always leave one piece for later,
even when none of its ordered readings
survive. It suffices here to consider
the concrete histories in coverage,
without identifying two different
gaps as an intermediate operation.

### Residual lemma

For every call in this run there is
a selection at the **end** with the
following properties.

1. It realizes the same operation,
   directions, set inputs, bit unions
   and placement flags.
2. On a word that never stops or is
   shortened it has the same first
   list as the original selection.
   On any other word it has a prefix
   of that list. The selection passes
   everywhere.
3. All these end selections can be
   supplied simultaneously, in one
   display, with separate positions.

**Proof.** Split each selected gap
at every placement in order. Just
after each placement keep a residual
piece, before the next placement if
any. Keep it **after** the output
at this placement. Reserve it against
future placements by splitting again
as needed, retaining the original
filling on the other pieces. Use
one and the same reservation on all
readers. Do this even for a placement
in a private guard at payment.
No guard is needed here as a supply
before it is actually used.

On a word the positions after the
placements have the original order.
At a stop the residual at the stop
itself is already lost. All later
ones are lost too. Any subsequent
cut can only retain a prefix of
those still read. Thus the first
indices at the surviving reservations
give an initial part of the first
list, through **passing** indices only.
There can be other new gaps up to
and including the stopping emission.
They need not be reservations.
Whether or not the ordered reading
of a reservation survives, it still
has its original bits and memberships.
This proves 1 and 2. The reservations
were separate throughout, proving 3.

The lemma does not say the new call
would reproduce the stopping emission.
We only need a selection for its
**passing** variant. Nor does it say
the new selection satisfies all the
old deadlines in earlier intervals.

### A useful additional comparison

If a mark that **was** paid during the
interval is kept as a passive position,
and is still read on a track at the
end, the reservation of its payer's
first paying index is earlier there.
Indeed the supplying placement preceded
that mark. A stop there or a subsequent
cut removing its reservation would
also have removed the passive position.
The reservation can be chosen between
the placement and that position even
in its own guard. This is an observation
about the concrete run. We will not
presume the same comparisons in a
different realization of the output.

## 3. A finite test for the new debts

For each interval guess a set H of
original profiles. Use only the
finite data of section 1. Guess
which words are allowed to shorten
during this interval. Include the
words with an actual stop. A word
known never to shorten can be
protected. Use the original dark
endpoints and the required passes.
These are guesses for coverage,
including every possibility needed
by a solution.

Write H′ for the following finite
enlargement. For each profile keep
all prefixes of its first lists on
words allowed to shorten. Take any
combination, retaining all other
inputs including placement flags.
Recompute the outputs by the table
and keep just legal profiles.
Include the original. The enlargement
has this property:

> Shortening inputs to retained
> prefixes on the allowed tracks,
> preserving placements even when
> invisible, keeps a permitted entry
> with the same outputs through
> the prefixes. No set or bit input
> changes.

This follows from section 1. A
concrete prefix can cut between
two occurrences of an index. The
list of first occurrences still
shortens to a prefix.

Choose a set T of **passing** profiles
from H′ with at least one passing
projection of every member of H, as
in section 2. There can be several
choices. For coverage one can retain
the pairs giving T. Additional copies
of a profile do not matter. For an
empty H take T empty.

### Rank test

Use the [repetition calculation](prefix_payments.md#4-finishing-the-repetitions)
on pairs (interval, profile in T),
including the option of [payment in
a later interval](prefix_payments.md#5-payments-in-a-later-interval).
These repetitions will all take place
**after** the original run of their
interval and will all pass. Therefore
the same-interval rule for their debts
requires no change.

Require, for **every** ordinary mark
that can be made by a member A of H′,
a payment proof using the resulting
available profiles R. Apply this test
with the following starting data.

* At birth take the fresh lists of
  A, the gap data and the chosen
  mark. Keep reserved pieces of the
  gaps. At interval exit allow
  **all** shortenings of these lists
  to prefixes on the allowed words.
  This includes clipping just after
  some emission at a stop. Treat the
  last guard piece and its own unpaid
  mark together. Keep the same bits
  and sets.
* Test each of these cases, including
  a possible invisible mark. Start
  the [path proof](prefix_payments.md#3-a-path-for-each-ordered-reading-of-one-debt)
  with that restricted family and
  its prefixes before the mark.
  A proof can also use a later
  interval by the same rule as at
  a regular birth. In transferring
  to later intervals allow losses
  at cuts and stops everywhere
  along the path. The guard-only
  upper estimate there suffices if
  the stronger family rule is not
  used.

No other mark becomes exempt by this
test. In particular we still test the
payments of fixed marks directly.
The count of repetitions for one
omitted payment is bounded by the
[rank recurrence](prefix_payments.md#4-finishing-the-repetitions)
using the additional initial states.

### Which cases must pass?

Require this rank test on all retained
choices over the bounded trees. It
is enough that for every successful
concrete run some covered choice
passes. For an input check one can
simply take all the finite possibilities
above, discarding only choices violating
**necessary** conditions. Here are
examples of such pruning.

1. Enumerate orders of the last
   occurrences of the profiles of H.
   A mark at such an occurrence must
   have a later compatible payer.
   In this test include exceptional
   scans where permitted. Keep even
   a payer whose reader comparisons
   are not yet known if it meets
   the necessary directions. A mark
   cannot be paid by the step of
   its own birth.
2. In the absence of stops or cuts
   in an interval, a payment there
   must pass all the label tests,
   including sets, bits and required
   index presence. Then T is H.
   In particular if all ordinary
   debts are paid within the interval
   and every compatible later choice
   works by the prefix test, induction
   backwards through the last occurrences
   suffices. Such induction says nothing
   about the order at a single trigger.
3. With stops, an occurrence of a
   profile known to come after the
   last loss on a word has its full
   list there in its end projection.
   The last occurrences and last
   stops involve only a bounded
   number of named steps. One can
   keep the corresponding constraints
   on the pairs used in forming T.

We will give a terminating test of
existence under the rank hypothesis.
Even without that hypothesis the
construction is sufficient for a
**positive** result if one choice
passes and has the required run.
Rejecting only those choices would
not give a negative result.

## 4. Removing the ordinary debts for the calculation

Provisionally erase every ordinary mark,
keeping its guard, all free gaps and
the actual instructions on the choices
at its split. Do not erase fixed marks.
Use H′ for the calls within intervals.
There are three requirements besides
the usual tests of the bounded tree.

* Pay all fixed marks.
* In the display at the end of each
  interval require a selection for
  every profile in its T. Ask for them
  together, before actually running any
  of these repetitions. At this point
  they are tests of positions only.
* Use all the union tests on selected
  indices, including earlier charges on
  positions now missing some readings.

These are sufficient checks. To see
this, first make the indicated finite
history with its old payments. Alongside
it put back the still unpaid ordinary
marks and protect their last guard
pieces. Keep a private extra piece of
every other gap needed in a path proof
at its birth. Think of these additional
pieces as having empty filling for
the old selections. Keeping a piece
does not require a position strictly
between two consecutive occurrences
of a filled letter. A free gap splits
even if it has empty filling.

At interval end **use** the selected
passing profiles for T once each on
the indicated pieces. Old positions
remain available. All the new marks
of these calls have their own proofs
by the rank test since T is contained
in H′. Use the [schedule of the prefix
argument](prefix_payments.md#scheduling)
for all outstanding ordinary marks,
including these. In particular a
profile used as a repeat in one of
the proofs belongs to R and uses its
strictly lower ranks for its own debts.
Walking from the leaves to the root
works also for earlier marks assigned
to a later interval. The end selections
and all protected pieces are in the same
calculation. We have not made separate
choices of positions for different
payments of a fixed mark.

During ordinary steps before a payment,
the reserved pieces of one birth and
its unpaid mark keep their order. A
stop can remove only a suffix on a word.
At bounded steps they behave by the
rules of the prefix argument. Thus the
actual cases needed at interval exit
and on crossing bounded steps are among
those tested in section 3. This includes
a cut immediately after a selected
position in a guard. Its remaining last
piece and the mark then disappear
together there. If a cut is taken in
the calculation without ordinary marks,
extend it to the full list, retaining
all the required old pieces. A private
piece and its attached mark can always
be kept on the same side of the cut.

Conversely take the concrete schedule
of a solution before any extra repetitions.
Ignore the ordinary marks and their
payments. No earlier condition on the
indices or their bit unions changes,
by the [extra diagonal at each mark](bounded_choices.md#placing-indices-and-paying-marks).
Section 2 gives all the terminal tests
for the actual pairs of original and
end profiles. These are among the
choices of section 3.

It remains to decide the calculation
without the ordinary marks. We give
the details because replacing sets by
ordered tracks, or treating one debt
at a time during a join, can otherwise
lose information.

## 5. Ordered tracks for the other data

For an interval of unbounded length
with no change to any fixed mark use
the [calculation with arbitrary passing
orders and stops](common.md#2-decompose-a-concrete-interval).
We explain its exact use. We invoke
its lemma for word diagrams only.
Its assumption of one common erasure
for the **earlier term reduction** is
not imposed here. The operations here
come from section 1.

### Adding tracks

Include permanent, nonstopping auxiliary
words as follows.

* One for each set and each historical
  bit, reading exactly the gaps with
  that membership. Any previous order
  can be used. Tests ask for the
  presence of indices, ignoring the
  order. Their results are the required
  unions.
* One word reading every gap. This also
  implements the presence flag. A gap
  with no real readings or charges
  still has a position.
* One additional word with a special
  gap d. At the entrance put d on
  every auxiliary word, including the
  last, with no ordinary reading. No
  real gap is put on the last word.

Give each table one more index j.
Use one placement of j at d each
time. A copy for the next use can
always be saved by a split. Require
the j point to have just these auxiliary
readers, and no real index to occur on
the last word. The extra index is
ignored in the real costs. At the
first j on each auxiliary word emit
**all** the new gaps required there
in a fixed order. Emit none in the
special last word. Now every ordered
emission has a triggering placement,
even if it represents just a membership
in U of a name absent on W. It is
permitted that these lists depend on
the selection on other **uncut**
words. In particular they may depend
on the complete W of any before pair.

An arbitrary finite demand of old
gaps can be lifted with the needed
copies of d. Use common ordered
copies of d and fresh distinct
positions. If a minimum combines a
copy of d with old names, the result
still has the last reading, hence
can never give a real placement.
For a use as j its other components
do not matter. In forgetting auxiliary
words, omit the j placement, keep
every prescribed ordinary emission
and give all new gaps exactly the
indicated real memberships and bits.
For an ordinary placement no d has
entered its support. These observations
give both the interpretation of
the extra tracks and its converse.
Strip off the special points at an
interval boundary. Keep the track of
all real gaps, to avoid losing empty
types. A new d can be inserted at
the next entrance.

### Minima and unfilled pieces

In the word diagrams we can give
several ordinary gaps one common
**future word**, taking the first
position per track. This is a minimum.
A selection in a minimum means using
the same placement in corresponding
pieces of all its constituents.
First indices on each W and the
presence and union bits are unchanged.
The same statement holds for a split
of that point, using a common subdivision
on its constituents. A later copy of
the same placement on a track is
redundant. Even on a stop we keep
the gap data where the reading is
lost. At a join the new membership
and bit tests on old names are
unions of specified incidences, so
their updates also commute with
taking such common fillings. In a
concatenation take the first contributing
list and the earliest contributor
in that list.

Here is a physical interpretation in
the presence of the private pieces
of section 4. Keep the actual old
gaps and their pieces. Use a minimum
only as an instruction for the
displayed pieces. Protected pieces
are **additional**, outside that
instruction. Each use of the displayed
minimum can put its placements at
all its constituent pieces. Keep
the private pieces untouched, in
particular a last piece of a guard
immediately before its own unpaid
mark. A prefix cut can be lifted
by cutting at a boundary of the
required first readings. Repetitions
after the boundary never supplied
a first reading in the retained
prefix. Data on the auxiliary words
do not disappear. Thus protected
pieces keep an actual ordered history
as in section 4, though their fate
need not be determined by the abstract
minimum. Under a join inherited bits
are taken before any identification
of outputs. A virtual point needed
on several tracks uses a **single**
union of payment bits, even if no
one constituent has that union.

## 6. Deciding the calculation with fixed marks

Partition each word into finitely many
pieces. A fixed mark on a word is a
separator between pieces. It cannot
be selected. Gaps can be selected
before or after it, including in
the line of its guard. Record the
fixed marks on sets and their labels
separately. On a track an ordinary
payment of a fixed mark is checked
by comparison to the separator,
before stopping or cutting at that
step. For a set and for historical
bits use the actual unions.

### How many extra individual steps?

In each interval isolate every step
at which some fixed mark is paid or
loses an ordered reading while unpaid.
This includes cuts deleting such
readings. Each fixed mark is paid
at most once. In that interval
each of its ordered readings can be
lost at most once. No new fixed
mark is made in the interval. Thus
with `a` fixed marks present at entry
and n words, at most `a(n+1)` steps
have to be isolated. Keep all their
ordinary births classified as ordinary,
including at an isolated payment.

In the intervening subintervals no
fixed mark changes. Keep the pieces
on each side. A prefix cut has to
preserve all separators. Require a
pass through the last one. If a
word is permitted to shorten, its
last retained position after the
last separator may be a gap in any
later piece. We can also guess an
empty such suffix, clipping to the
separator at entry. With no separator
this permits the empty word. No
ordered name can arise in a later
piece without a placement there.
Thus in the empty case shortening
at entry is valid. All placements
are kept on the auxiliary words.
In the nonempty case drop pieces
beyond the last retained piece
and trace the last retained gap
in that piece, as below. Stable
old separators require no motion of
a position through such a piece.

### The interval lemma being used

We recall the needed content of
[the calculation on pieces](promote.md#5-keeping-several-pieces-in-a-word),
[the joint projection](common.md#4-the-projection-argument)
and [the lemma for passing steps](restore.md).
They use a finite diagram with
ordered lines. Some lines can be
indexed by an ordered dense set of
keys with finitely many colours,
and this can be iterated to a
bounded height. A point is a gap
with one position per reading.
A bounded joint comparison records
its finite paths, colours and weak
orders including ties. It is finite
data. The promise of a diagram is
that **every finite disjoint demand**
of its point types in a specified
comparison can be supplied together.
There are finitely many possible
output diagrams from an interval.
Conversely every concrete finite
run is covered, retaining the
orders and readings of the requested
points. This is the word lemma, prior
to its previous applications to
terms. We check its assumptions
for the present calculation.

1. Use a separate track of the
   diagram for each piece. Consult
   first indices on a real word in
   the order of the concatenated
   pieces. Put a new reading in
   the piece that gives its first
   trigger there. No step needs to
   see an unselected position.
   The complete orders of a bounded
   selection on the pieces determine
   its validity and all first emissions.
   The extra tracks of section 5
   are pieces too. The number of
   indices times the number of
   pieces, plus one for the special
   placement if needed, suffices.
   Keep the first placement of each
   index on each piece. Removed
   placements can still give separate
   residual pieces by free splitting.
2. A real word can keep the first
   occurrence per piece or keep only
   its first contributing piece for
   each point. In the former convention
   the later readings are redundant.
   If a cut removes an earlier one
   it also removes every later one.
   The auxiliary words have no cuts.
   In particular a single index
   selection always uses one gap on
   all its pieces. There is no
   independence assumption about
   their keys.
3. On passing portions the lemma
   uses the whole comparison of the
   selected points. Its [restoration
   steps](restore.md#5-proof-of-the-simultaneous-assertion)
   reproduce those orders on every
   piece and the supports of each
   selected point. Thus all the
   union, flag, index, auxiliary
   and H′ tests still hold. The new
   positions inherit the routes of
   their triggers, including j on
   auxiliary words. Several children
   can have opposite orders at one
   site. No step here invokes a
   common-order test.
4. When a real word must be shortened,
   follow its last retained gap back
   in the chosen last piece. Each
   reading of a new gap has one
   parent on that piece, even if
   the name has different parents
   elsewhere. At a split use the
   undivided gap. Other pieces of
   the prefix pass. Shorten this
   piece through its traced reading.
   This keeps the prefix of the
   whole word. With N pieces the
   [change count](common.md#2-decompose-a-concrete-interval)
   is at most `N(N−1) + max(0,N−1)`
   for loss of tied readers and
   separation of the traced sites.
   These traces are distinct from
   the fixed debts.
5. The calculation of a stable
   portion shows a traced site and
   hides the others, or hides them
   all. Hiding can shorten a word
   only on a permitted last piece.
   Any retained placement sees the
   old first-index prefix there.
   On all other pieces the relevant
   comparisons persist. Every old
   real placement has a reading on
   the auxiliary track of all gaps,
   even if hidden everywhere else.
   The special placement remains
   available. The tag, unions and
   flags persist. The permitted
   profile property of section 3
   applies. The fresh lists on the
   auxiliary words are the same
   even when an inside word is
   shortened. No restriction asks
   for an index **after** a hidden
   position to enable this shorter
   comparison.
6. In particular the [all-hidden
   calculation](common.md#an-operation)
   still supplies the additional
   readings on all auxiliary words
   of a gap made by an isolated
   production. At a shown site
   a new name can have a required
   first emission even at the stop.
   Its other possible readings must
   lose to the indicated earlier
   positions by [the rule on offers](offers.md#using-offers).
   This rule requires winners on
   **every** track with a possible
   extra reading. The auxiliary
   readings are no exception.
   The [transport of a finite
   comparison](offers.md#transport)
   preserves the orders and the
   profile tests as in 3. Thus the
   bounded changes and the finite
   path calculation used between
   changes apply with these tracks.
   The special d is an ordinary
   resource outside traced sites.
   If split, different activations
   use different copies.

It follows that each subinterval
has the stated finite diagram
calculation. We are not assuming
that it implements a particular
chronological list of profiles.
It may produce a different list,
each in H′, with different numbers
of stops and different debts.
That is why section 3 tests every
possible ordinary birth in H′.

### Boundaries and joins

For each isolated step or bounded
scan use [the individual comparison](dense.md#7-bounded-individual-steps-between-intervals)
on the pieces. Guess the selected
positions and their joint orders.
Compare with every fixed mark to
be paid, including all its positions
on all readers. Split lines at the
selected coordinates, keep the part
through each stop and remove exactly
the fixed readings lost. Insert new
lines per fresh gap, common to its
readers with their stated orders.
Insert new separators for fixed
births only. An isolated cut can
also be taken between pieces, on
either side of a separator.

At a join concatenate the specified
input pieces and separators in order.
Take first contributions to each
fixed mark. Give each copy of a
piece its own track, with the **same
keys**, as in [the piece rule](promote.md#5-keeping-several-pieces-in-a-word).
For membership and bit updates use
lists of the contributing pieces as
auxiliary words. Their order does
not matter. A repeated copy can be
retained on its own track. Update
the fixed marks separately by the
same membership rules, including
new allowed directions. A gap with
no reading in the new lists is still
on the track of all gaps. At a
join this last track can concatenate
the old such tracks and any fresh
gaps. These operations use boundedly
many pieces. They never convert
an unordered test into an ordered
test of a child supplying a word.

For completeness of the boundary
calculation use the concrete selected
positions. A split in a gap can
distribute copies in order to
distinct nearby numbers on its
shared lines. For soundness take
a finite demand from the new diagram.
Lift each old point to its old type
with the chosen comparisons at the
cuts. Hidden coordinates can be
chosen disjointly, preserving ties
within one point. Fix all keys
affected by a cut before separating
the remaining open intervals.
These are the [finite comparison
and extension rules](runs.md#operations-on-these-descriptions).
Fresh lines have independent common
subdivisions across their readers.
The incoming demand includes the
selected points themselves. At an
interval exit include also the
selections for T. They have no
cross-comparisons to meet with
other requests. They can be lifted
together by using fresh numbers
and a common split if necessary.
Thus the old simultaneous promise
gives all choices together. No
particular key of an arbitrary
earlier witness is named by the
finite algorithm.

Finally test the root requirements
and that all fixed marks, including
those with no remaining readings,
are paid. Their total number,
the number of extra individual
steps and the finite tree are
bounded. This proves termination.

## 7. Consequence and limits

**Theorem.** Under the hypotheses of
section 1 and the finite rank test
of section 3 a sufficient bound on
simultaneous local returns at J is
computable.

**Proof.** Section 6 decides the
calculation of section 4. A positive
answer gives a legal fully paid
schedule by section 4 and therefore
a term by the [printing proof](bounded_choices.md#6-decision-and-return-bound).
A solution gives one of the covered
choices and an accepting calculation
by sections 2–4 and coverage in
section 6. Use zero after rejection.
After acceptance find a witness by
printing or enumeration. Restore the
original conventions and count on
its long body. For list size Q,
branch ground head count e and
M ≥ 1 bounding the number of tests
from one row to one child, use
`Q Mᵉ` by [the original move rules](tokens.md).
Take finite maxima and sums as
needed when undoing preparation.

This proof does not impose the order
conditions of [the integer test](integer_joins.md)
or the position condition of [the
one-parent test](bounded_choices.md#the-input-test).
Conversely those arguments need
no guarantee of paying *every*
ordinary debt by a terminal
repetition. A mark paid in a
solution might need a particular
earlier position outside the
reserved family and its prefixes.
It could also rely on a bounded
payment unavailable for repetition.
Neither possibility has been
excluded in general.

### One control combining the effects

Use a word problem with three tracks
t,u,v. Only t can stop. There is a
set U. Two operations are permitted
with these prescriptions.

* A uses k on u and v and can use
  k on t. It has no k on U. At k
  on t put w,x and stop. At k on u
  put x,w,G,m,K and pass. At k on
  v put w,x,G,m,K and pass. Put
  G,m,K on U. The mark m requires
  s of B.
* B has one index s required on u,v
  and U. It passes everywhere with
  no new names.

Require all debts paid, with no
other possible payer. When an A is
used in a successful interval the
last A needs a later B. Every end
variant of that B has s on u,v
and U. At any birth by A including
its projected variants the single
addition s at G works with this
B. There is no t reading of G even
when w is emitted at a stop. Hence
the rank test succeeds. Nevertheless
the u,v orders disagree, G is not
first, and a stop emits new names.
The w can have two unrelated parents.

To see these effects at once take
n copies of gaps a,b, with t reading
all b then all a, and u,v reading
all a then all b. U starts empty.
Make n calls of A using one a and
one b per call. Take the a's in
increasing order and the b's in
decreasing order. The first k is
at b on t and at a on u,v. Each
stop leaves the next required b.
Then one B can use all the G's.
The end reservations of every A
now give a k absent on t, still
present on u,v. Use one such A
again and the end B selection.
A further B with s also in the
new guard pays the extra debt.

This is an example on the word
rules. We do not assert that
these are exactly the available
entries of a matching input.

### Checks

Run `python3 -B end_calls.py`.
The [checks](end_calls.py) include
62,313 cases of residuals, 36,720
with stops. In 5,055 cases the
whole list emitted at the stop
is retained. They include 81,333
comparisons to passive payments.
Among 86,016 incidence tests,
17,860 would lose information
without separate tracking of
the bits. The control above is
run for n from 1 to 64, paying
2,080 original debts and 64
additional debts. These are
finite tests, without a full
implementation of the diagram
calculation or a Lean proof.
