# Integer positions through joins and cuts

**An order-five bound at J, with [multiple parents](integer_points.md) and the tests below.**
This extends the argument for a passing interval to
a whole input of [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).
The new test concerns **lists at one trigger**, even when
a name in such a list has readings elsewhere. No
selector telling these readings apart is needed. We
use the decision of [Demri and Quaas, LMCS 2025,
Theorem 4.16](https://arxiv.org/pdf/2302.05327#page=23)
through [the finite record lemma](integer_points.md#1-finite-sets-of-records).
This is an ordinary mathematical proof for review.

The two issues in applying that lemma are these.

* A single exceptional call can change the orders
  of the words and test their supports. A mark
  born far below this call can still have to be
  paid above it. Choosing its payment separately
  in two words is not legitimate.
* A track can stop many times. On moving a cut
  to the start of an interval of calls, some
  placements lose readers. A debt created in
  the **same** interval must still have a valid
  payment after the change.

We deal with the first by sharing finitely many
choices across the records. For the second we
use several spatial realizations of the same
call, each with its own input points, and give
the resulting debts common lower bounds on
their positions.

## 1. The result

Use the [order-five setting and preparation](bounded_choices.md#1-lists-holes-and-observations).
There is one atom o of order one,
`ord(A → B) = max(1+ord(A),ord(B))`.
Use simultaneous capture-free substitution,
αβη, long forms, and

```text
S = o → o     I = λv:o.v     J = λg:(S → o).g I .
```

J has order four. The unknowns have order
at most five, with repetitions allowed. The
prepared question for one unknown asks for a
ground term on its globals and a spare b. A
before test wants `g I` and an inside test
wants a pin p. Neither g nor p is available
in the term. Use the [opening and closing
conventions](uniform.md#1-scope-and-the-spare)
including the extra inhabitation check for
pure substitutions. In particular the result
covers unrestricted substitutions on the
stated inputs. As in the earlier bound,
initial inside tests can be converted to
before tests.

Use [the bounded tree of choices](bounded_choices.md#2-the-finite-tree-of-operations),
including the Exit condition, the bounded
exceptional steps, ordinary dark scans,
placements, guards, paid marks, bit checks,
sets and ordered words there. Keep the original
private triples together at birth. In this
proof use undivided sites, including undivided
private guards. Replace just the single-parent
test by the following conditions. Check all
ordinary entries needed in coverage, on all
finite choices of lists, memberships and
other entry data as in [the input test](bounded_choices.md#the-input-test).
An overestimate suffices.

1. Apart from a free common prefix, the empty
   probes pass with no emissions.
2. A stopping first index emits no **new**
   name on that track. Earlier emissions on
   the track are permitted.
3. At each index the new gap lists on passing
   tracks admit a common order. For every new
   mark there, its private guard is **first**
   in the corresponding list. Use the exact
   [two conditions on these lists](integer_points.md#two-local-conditions-for-coverage),
   including the private guard convention.

These conditions concern **ordinary** calls.
The bounded exceptions, including live steps
supplying a final p and joins of many words,
need none of them. One can also allow any
given computable bound on the number of
extra exceptional steps, if coverage supplies
that bound. This last option makes no assertion
that such a bound exists for arbitrary inputs.

**Theorem.** Under these assumptions a
sufficient bound on simultaneous local
returns is computable. The test need not
pass for an arbitrary list. In particular
we cannot just assume a nonempty earlier
part of an emission can be ignored when
paying a debt in it.

Here is the full argument. The [word
calculation](bounded_choices.md#6-decision-and-return-bound)
already gives soundness of printing a finite
legal schedule, and conversely a schedule
from a written solution, before any use of
the one-parent condition. For the latter use
private guard G at mark m with the single
extra diagonal of m's variable. Thus G is
unused before payment. Only that variable
is placed there, if still needed after
thinning. The residuals of G then have
empty filling. They are never needed for
another placement. There is no requirement
on the fresh names **emitted** at this
placement. Prefix cuts to recover a shorter
filled word can always retain or drop a
whole unpaid triple and can avoid a needed
split inside a guard. This is the [choice of
prefixes](bounded_choices.md#representations-and-guards)
in the earlier proof.

### The exact features of the words used here

For clarity, a gap is a place for a word
of older letters. A mark needs one particular
choice of a supplying index. Use an ordered
track W per colour. A before colour has also
a set U for the inner requirement. Its display
is `W (g (λv.U v))`. Inside we have W on b
or p. Only first readings in W matter.
Inside comparison is by preservation of
hits. At a before colour include its shift
to the inside level with g erased.

A step on one continuing child is read
from that child to the parent. Consult the
[first occurrence of each slot index](bounded_choices.md#reading-the-operator)
on a track. At a placement of the first s,
emit the new names for it, passing or stopping.
Several copies of s in the same or different
gaps are allowed. On a before colour the
whole W passes. Use its entire index list
and presence of indices on U in the inner
tests. Unselected old names retain their
memberships. The bits of gap labels are
historical support tests. Each index takes
the union of the bits of its placements.
These unions, its presence on sets and its
first readings determine its eligibility
to pay any number of old marks, as in
[the passing rule](integer_points.md#2-a-passing-interval).
Test all payments on the **input** even if
this very step will stop on some tracks.
A mark whose readings all disappear still
needs a payment.

A prefix weakening can be made on any
stoppable inside track ending in b. It
imposes no further test beyond the cut. An
inside endpoint required to pass from the
start, including a p needed all the way
through an interval, is protected. Never
clip a before pair. At a step that stops
on a track, earlier emitted names on that
track depend only on the retained earlier
index prefix. The [ordinary scan on a
dark operation](bounded_choices.md#bounded-live-steps)
can have only b at an actual stop.
Other tracks and inner tests do not depend
on the presence of a later placement on a
clipped track.

An arbitrary free prefix added at any time
can be handled by a single extra front gap
at interval entry, with all the ordered
readers and no other costs. Keep its first
piece until it is next needed. It stays
first, by 1. A diagonal already supplied to
a prefix goes in a piece **after** a prefix
added later in this reverse reading. One
can realize all such uses by splitting,
also after earlier placements of the same
index have been discarded. The new front
gap can itself be printed by prefixing the
whole term, with the usual later payment
of its diagonal letters by placements.
This permission is only for a truly free
common gap, not a compulsory marked cost.

## 2. Finite data shared by the whole calculation

Fix the bounded tree, its sites and colour
sets, including its list of exceptional
scans in order and the choices of endpoint
flags. Each edge of unbounded length is a
passing interval preceded, when permitted,
by one cut per inside track. We justify
this substitution in section 5.

Use the integer fields and finite labels
of the [record lemma](integer_points.md#1-finite-sets-of-records).
A fixed finite tuple of fields may be used
by **every** record. Copy it from the root
unchanged on every link. Here we use this
for the following choices, including the
numerical coordinates appearing in them.

* Give the input points and entries of all
  exceptional scans, with the union data,
  presence on sets and orders of indices
  checked as usual. Check these selections
  even if no other record asks for their
  outputs. Link each point to its supply.
* Fix every cut and every list instruction
  at bounded steps. The [joins](bounded_choices.md#3-compiling-the-bounded-operators)
  include the finite instructions testing
  union membership and recording bits.
  Fix all finite updates of labels including
  the allowed profiles for marks.
* Demand the later payment of every mark
  introduced at a leaf or bounded step.
  The marks introduced in unbounded
  intervals are handled at their own
  creating records.

The bounded tree itself need not be
recognized by the automaton. There are
only finitely many choices for it, apart
from these integer values. A bounded scan
is executed **once**. Numerous links to
it are allowed and do not make additional
copies of it.

### Coordinates

Only order and equality of fields are used.
Here is one explicit representation. For
each ordered track at each bounded stage
use a finite list of lines. Within a line
compare integer keys. Different tracks
can put the same lines in different orders.
For a newly available gap at a leaf or a
bounded step provide a new line with one
common initial key choice across all its
readers. This means a point from it can
ask for any key, using the **same** key on
those readers. Several different such
points can be provided by splitting.
An initial mark, or a new mark from a
bounded step, gets its own fixed position
between lines. The guard at a new bounded
mark has a line just before that position.

In a passing interval a new gap inherits
the first coordinate of its triggering
index on each ordered reader separately.
No new lines are needed. At a cut keep
an initial segment of the lines, possibly
through a key boundary on one of them.
Use gaps between keys by representing a
cut by an additional key distinct from
all keys that have to be compared with
it. The two extreme cuts are allowed.

At a bounded scan, put dividers at the
selected coordinates of the ordered input
on each track. These are distinct on the
track. The open regions between dividers
keep their induced order and old keys.
Within a divided line this amounts to
restricting the key to an open interval.
At the divider giving a first index put
the **new** lines and fixed positions for
its emissions on this reader, in the given
order. Allow also the prescribed initial
emissions. At a stop omit all later regions
and dividers. There is no ordering test
on the relative orders of new lines on
different tracks of this bounded step.
We do not use the dividers themselves for
passing old points. In particular later
uses of an old piece are represented by
a demand for an undivided old point
**strictly to the indicated side**, not
by assigning half of an old point at a
divider. Section 4 explains this choice.

At a join of whole lists, use their
concatenation with the prescribed fresh
positions and lines. Distinguish occurrences
of lists. For a name with several readings
in that concatenation take the first one.
This applies to an actual point, so among
the listed occurrences of its child tracks
the first one reading it supplies its
coordinate. Different uses of the same
child make no new choice on the same
point. No set is ever turned into an
ordered list.

Thus only a bounded number of tags and
integer fields per point are needed.
For example tag the pieces of a cut
line separately, guarding their old keys
by the strict comparisons. Old fixed
positions for marks can stay as singleton
pieces on the new tracks. Empty pieces
are harmless. All such changes and
comparisons can be written out by finite
case splits.

### Links for points

Use the ordinary action records with
times local to each passing interval,
as in [the record test](integer_points.md#3-the-finite-test).
Its list of input points must be
separated on each track. Use the same
requirement on bounded selections.
There is no comparison between the
whole selections of different ordinary
records. For each selected point request
one of these witnesses.

1. A new output of an earlier action in
   this interval, with the prescribed
   discrete data and all its coordinates.
2. A point present at the entrance. Trace
   it through the preceding fixed operations
   to its source. At an old point passing
   a cut discard exactly the later readings.
   At a bounded scan require strict comparisons
   with all its selected coordinates on every
   shared input track, and drop readings lost
   at stops. At a join update the position by
   the first-reading rule and update labels
   and sets by their instructions on the
   **whole** point. Use the accumulated union of
   historical bits, including any from
   tests no longer read. Source points on
   new lines at bounded steps have the
   common-key condition just given.

In 2 a point can also come from a previous
passing interval. The trace can skip every
interval through which it passes unchanged.
It can end at one action creating the point
in one of those intervals. This again needs
just one record link. Time there precedes
the use by the order of the finite tree.
The intermediate track data and comparisons
can all be in fields of the requesting
record. Retain invisible points when needed.
The first positions, memberships and bit
unions still allow the [placement count](integer_points.md#3-the-finite-test).

### Links for marks

Each creating record, or the root for
bounded creations, requires a payment for
**each** of its new marks. Choose one
supplying scan between the creation
and the root, with one index satisfying
the payment test, including the bits.
Inside one interval require a strictly
later time. At a bounded scan consult
the fixed selection. For an ordinary
payer request its record. The payer
need not know who asked for it.

Carry the mark's data along this
bounded path of intervals. At an
ordinary birth we may record an
**earlier lower bound** for each
deadline, in the same line and at
most the triggering key. This choice
can depend on the mark and the record.
On a track where this mark is not
read, also allow a fictitious
deadline, anywhere in the track's
lines. This adds a demand to
the payment link only. It may
give new bit requirements at
later joins. It creates no gap,
placement, or opportunity to use
a non-existing guard. Keep the
profile as chosen on all colours.
At a bounded birth start with the exact
fixed position. At a cut or bounded
scan which is passed without payment
require strict comparisons of each
carried position with the cut or the
dividers on that track. Drop the
readings beyond a cut or stop. At a
join use the first reading according
to the carried data. Record new
memberships and label bits according
to these same data. Use the ordinary
profile restrictions lifted through
the bounded steps. These rules trace
the original reader sets **or an
overestimate**, with positions no
later than the corresponding actual
positions. Their use is justified
below.

At payment take the first coordinate of
the supplying s at or before the carried
position. At a fixed position between
lines this is automatically strict.
The link uses one scan on all the
readers. Do not split this request.
At payment in an exceptional scan
this comparison is on the input.
There is no prohibition on equality
at this last comparison. Use no
position test on a set, just require
presence of s there. Require the
full recorded label tests even on
a mark now invisible.

This completes the finite prescription.
Rules having no links still have the
global data. A true existential choice
at a witness is sent to that witness,
not read from a guessed rival version
of a bounded step.

## 3. From the records to a legal schedule

Execute the actions and bounded steps
once as in the [passing proof](integer_points.md#4-soundness-especially-at-equal-keys),
with the given time orders within
intervals. For each initial gap or
fresh gap of a bounded step, prepare
a copy at every requested key by
splitting in common order. Include
any keys needed to supply earlier
portions of the traces. There are
only finitely many. Retain a last
piece for each private guard. Use
empty, unrequested pieces when
needed. An actual old gap can serve
several links by using one of its
residual pieces each time.

We maintain these assertions.

* Every point that must still be
  supplied along a chosen trace has
  a real representative, with exactly
  its data and coordinates. Only
  the portions of traces up to the
  current stage are asserted.
* The readings of an unpaid mark
  are contained in its carried data.
  On each actual ordered reader its
  position is no earlier than the
  carried position. This compares
  groups of positions. Its actual
  memberships and bits are subsets
  of the recorded ones, and its
  profile test is met by any recorded
  choice.
* A last piece of a private guard
  stays immediately before its
  unpaid mark, with the same readings,
  memberships and support bits.
  Reserve this last piece even if a
  placement is made there. At an
  inherited ordinary mark, its birth
  coordinate and that of its guard
  agree, and they inherit the same
  coordinate as long as they stay
  in ordinary groups. At a fixed
  mark between lines its guard can
  have several keys on its preceding
  line. We will only need an extra
  placement at equality.

The initial assertions follow by
the choices at leaves. In an ordinary
interval they follow from the same
argument as [for one interval](integer_points.md#4-soundness-especially-at-equal-keys).
For a payment with a lower bound,
if the first s might be physically
late the first s coordinate, the
lower bound and the actual mark's
coordinate have to coincide. Put
an extra s in the last guard piece
only in case of a physical delay.
Even on other tracks the placement
is immediately before the mark.
A different first index there,
already strictly before the first
s, stays before it. The s remains
on the same first coordinate on
every track. Indeed it changes
physical order only where both
it and the mark are in that very
group. At a fixed mark a first s
required in an earlier line is
already earlier. At a track where
there is no longer a mark, its last
guard piece is absent too. Membership
and bit unions are unchanged. Thus
every such placement is harmless
also in a selection paying many
marks.

Here are details at the interfaces.

**Bounded scan.** The selection uses
separated positions and the extra payment
rule just proved. Even if a first
placement changes, its coordinate and
all first-index orders stay the same.
Hence it makes exactly the prescribed
fresh names, including those at a stop.
No old point requested through the scan
is in a selected group on a shared track.
Before or after a stop its computed fate
is exact. Distinct keys on its new lines
are prepared as before.

An unpaid mark whose lower bound is
lost on a track is also lost there
in fact. An earlier bound remaining
on the track can overestimate the
actual readers. It is still correct
as a lower bound. To make the order
comparison precise, one may keep
the old members of a divider group
which were actually retained, before
or after its new outputs in their
actual order. These extra positions
are outside the open regions on
either side of this divider, in
between them. There is no need to
give them the key of a new output.
No request for an old point is at
this divider and no lower bound of
an unpaid mark is there. Even a
mark at one of these extra positions
is still later than its retained
bound. Its immediately preceding
last piece also survives if it does.
If there is a stop at a placement
in the guard, the last piece after
the placement and the mark are
both omitted. The same order
convention works for old unrequested
copies at any later stage. They
never have to be selected as points.

**Cut.** Keep the indicated prefix
of each affected track. One may
choose a cut in an empty region.
It suffices to order all demanded
and carried positions relative to
this cut with the strict comparisons.
Copies in an equality group at a cut
need not be requested and can be
dropped. The same reasoning as at
a scan applies to lost marks. In
making a cut in a guard, use a final
piece with the mark on the discarded
side. If necessary split again,
retaining all demanded copies before
the cut. This affects no placements
or union bits already made. Treat
such a cut as a prefix weakening of
the ordered display on b. No change
to the printed child is needed.

**Join.** Compute each representative's
first reading in the concatenation. Its
data were exact, so this is exactly the
prescribed reading. For a mark the first
contributing list can only move to a
later list, or the mark can disappear.
Within the same list the lower bound is
still valid. Every last guard piece and
its mark contribute together. The first
reading of the last piece therefore still
immediately precedes the mark. A union
of old memberships, including membership
in a test word, can only become smaller
for the mark. A support pair records
membership in two prescribed sets of
child names, not equality of two names
in different children. Consequently
each bit the mark has actually incurred
was also recorded in its trace. Use the
ordinary fixed profile update. These are
precisely the [monotone label rules](word_joins.md#label-conventions).

This proves the assertions inductively.
In particular an execution using only
one copy of a bounded scan satisfies
**all** links to its payments and its
output points. No additional test about
unselected positions was used. Every
old or newly created debt is paid.
The printing theorem in section 1 now
applies.

## 4. From a written solution to positions

Use the concrete finite history supplied
by section 1. Thin before numbering.
First give it windows on the original
words, including any ordinary stops.
We use these windows to choose the
records. We do not assume access to a
successful history in the decision
procedure.

Use [the window proof](integer_points.md#5-coverage-by-intervals).
Every reading of a gap has a nonempty
window with included left end. All
readers of a newly supplied line are
initially tied in one such window.
When one gap has several groups of
readers keep a window per group.
Subdivide in common order on tied
readers. Use space between different
subdivisions. Arbitrary further
subdivision within the finite history
is possible, for example over the
rationals. Keep windows disjoint and
ordered on each track. Coordinate
comparisons below are made before
renumbering to integers.

At each ordinary placement use the
common order for the new names
there. Different lists at **different**
placements can have any orders,
even the reverse of one another.
Use the matching rule for ties
of the *same* gap. At each ordinary
birth the private guard starts at
the very left end of the placement
window for its group. Use this left
end as the carried deadline, even
for other variants of the birth.
The guard is unused until payment.
At payment the single s placement
in G if needed can take G's entire
window. Ignore any empty residuals of
a used private guard, including at
a stop. There is no demand on them.

Here are the changes of windows at
bounded steps.

* At an exceptional selection give
  distinct disjoint windows to all
  the placements and retained pieces
  of an old gap, in their actual order
  on each tied group. The sole use
  in a private guard again needs
  no residuals. Take the left ends
  of the placement windows as the
  fixed selected keys for the scan.
  New outputs have new lines. Keep
  old windows on the appropriate
  side, with the corresponding line
  restriction. A later request in
  the piece on either side of an
  exceptional selection can therefore
  be supplied by **another key** of
  its very same old gap. No old
  point requested through the scan
  meets a divider on a common track.
* At an explicit prefix cut take a
  boundary in free space. One can
  first split an ordinary gap if
  needed. The retained and discarded
  areas then have separate windows.
  The private guard and its mark are
  never separated in this actual
  history. Cuts at the ends of
  whole words are also available.
* Take whole windows across each
  list instruction, at the first
  contributing occurrence for each
  gap. Keep the inherited group
  for the readers taking their
  information from that group.
  Thus given a choice of key for
  that output group we can extend
  it to the whole contributing
  input group. Even if the join
  repeats a list, one contributing
  input group gives only **one**
  group of any given output gap.
  For a permanent private G use
  the same first contributing
  list as its mark. An inherited
  lower bound at the left end of
  G goes with it. A fixed mark
  stays at its exact position,
  after the whole window of G.

When a track stops at an ordinary
step, keep the reservation for
the stopping placement in this
proof. There is no fresh name
on it on this track by condition 2.
Discard the later readings.
Windows of a tied name on other
tracks remain in use, including
at this placement if it passed
there. Continue with the
surviving windows. We deal with
the actual rejection of stopping
steps in the records next.

## 5. Projecting out repeated stops

Work on one ordinary interval.
Consider a track that stops.
Every final retained reading
has its window strictly before
the reservation of **every**
one of its stops. Indeed
immediately after each stop
all surviving windows on that
track are strictly earlier.
No new front line is needed
within the interval. Future
placements and emissions just
subdivide those earlier windows.
A surviving mark uses its
untouched guard and the indicated
position with it. Thus it too
is strictly earlier. These
statements include a stop
charging the guard itself.
Its empty residuals are not
needed, and that mark has
been paid.

Use one boundary after the
final retained positions and
before all those stopping
reservations. Include all final
positions used by the concrete
proof, including any unfilled
gaps still to be filled, all
unpaid marks and their private
guards. The finite gaps between
subdivisions allow strict cuts
as in the [early cut argument](dense.md#6-why-no-run-is-lost-by-cutting-early).
Do not separate any existing
private guard and mark **at
entry**. If they are later
discarded by a stop, choose
the cut before the guard.
For clarity, when such a
pair does not survive intact
there are three possibilities.

1. A stop strictly earlier
   removes the pair. The cut
   is already earlier.
2. The guard is used at payment,
   and its index stops there.
   Its window itself is then
   a stopping reservation.
3. Payment has occurred but
   not as a stop in G. If the
   placement there passed,
   final positions can lie
   **inside** its old window.
   In this case the chosen
   boundary may have to be
   within that window.

The last case requires care.
An inherited mark in 3 has an
actual use of s in its guard
or was paid strictly earlier.
When cutting a guard at entry
keep the retained gap pieces
and drop its following mark on
that track. Use the standard
split into a retained part and
a discarded last piece with
the mark. For a fixed mark
the carried position is itself
lost. For a mark with a lower
bound at the **left end** of
the window the carried position
may survive. This overestimate
is allowed. If the carried
position survives, the paying
s with its left-end choice
will still be there, as shown
below. Thus the instruction
not to separate a pair applies
to the last piece and mark.
One need not discard a required
earlier piece of G.

On other tracks do not impose
a cut. Choose all the boundaries
avoiding the finitely many left
ends used in the proof. At an
empty prefix allow a boundary
before the whole track. Carry
changing labels, bits and set
memberships as before. The
ordinary steps now have to use
**only passing scans**. They
will be records, not just
the original unmodified series
of selections.

### Which variants to include

Take a finite common set of keys
on each original line containing
every chosen left end, boundary
and selected key needed anywhere
in the finite tree. Use ranks,
keeping the order and avoiding
cut keys for active points.
For every ordinary step include
all choices of one such non-cut
key in each of its placement
windows per tied group. As in the
[one-interval proof](integer_points.md#recording-the-run),
use the same time for all these
variants. On a clipped track
omit a selected reading if its
chosen key lies beyond the cut.
Keep even a point now without
ordered readers. On a set keep
the original memberships.

All earlier placements on this
track remain whenever one is
included. Indeed the windows on
the track were disjoint and in
order. A cut through a window
can decide the presence of that
placement, but nothing before it.
No included placement can be a
stop, by the choice of boundary.
The entry at every retained first
index has the original emissions.
No suffix can introduce a new
first occurrence into the retained
prefix. The two before tests do
not consult the shortened inside
tracks. The other labels and bit
unions for the action are
unchanged. This proves legality
of the variants.

**Incoming links.** The following
more precise statement verifies
what a variant can use. Take
one current concrete gap and
an admissible key per tied group
within its current window. Start
with its concrete data, omitting
a reading on a clipped track
exactly when its key lies beyond
the boundary. There is a supply
for this point in the records
up to this stage.

This holds for fresh lines.
On old pieces use the same key
in the larger earlier window,
extending to the tied readers
there. For readers lost by a
stop give their former placement
or suffix piece its indicated
window. Every such window is
beyond the cut. If a tied group
continues elsewhere, any key
from the continuing subwindow
also remains beyond that cut
on the lost reader. For a
new gap w choose in its creating
step the keys requested by w
at the corresponding placements.
All requirements on **one**
placement group agree by the
tie rule. Supply the remaining
fields from their own windows.
On each clipped track this
variant emits w precisely if
its required key is retained.
Indeed the placement is the
first emission there, and the
whole earlier prefix is still
present if that placement is.
A missing suffix does not
give w another reading. No new
name is needed from a stopping
index.

At the end of the interval the
required final window choices
have all their actual readers.
Extend the argument through
the bounded steps using section 4.
In particular for a demand
on an old name at a bounded
scan, go to the old window of
its requested piece. The
comparison with the actual
selected key is strict even
on a reader subsequently lost.
Discarded readers and repeated
lists at a join introduce no
new choice on one input group.
This proves the assertion by
induction, and gives every
selected point all the way to
its source. No uniform choice
of a physical representative
for **all** points of a
particular gap was presumed.

### Why the debts still have simultaneous witnesses

There is a small but important freedom
in specifying a mark. Give a record
**additional** ordered demands on a
track where its own variant did not
emit that mark. Include their
membership consequences at later
joins. Such a demand only strengthens
what the record has to prove. Do
not add the mark to the actual word
or create a fictitious supply of its
guard.

At ordinary birth take the indicated
left end of the concrete guard as
the carried bound for **every**
reading for which this end is on
the retained side, in every variant.
This includes readings lost when
that particular choice of trigger
key is past the cut. Every reading
emitted by the variant is included
since its key was in the placement
window. On each of these readings
the left end is no later than the
activation key. There is no comparison
to an absent activation.

A concrete reading lost at a stop
**before** payment cannot have a
retained demand. The stop was before
the entire unused guard on that
track. No earlier optional subinterval
of the triggering placement precedes
the guard. The cut before the stop
therefore excludes that left end.
For an earlier mark the same argument
uses its guard's left end or its fixed
position at entry. A loss **at the
paying stop** is checked on the input,
as below.

Conversely a mark reading still
unpaid and present at interval exit
has its entire untouched guard and
its carried position on the retained
side. This holds even if a variant
chose a key much later in the window
and did not actually emit it. Thus
for a mark continuing past an
interval we have **exactly** the
original exit readers in the demand
in every variant. Sets are unchanged.
At bounded scans before payment the
unused guard leaves the carried
position strictly on one side of
each divider. At explicit cuts we
avoided separating such pairs.
Hence this rule still gives the
actual reader data for passing
through bounded steps. At a join
take the first contributing list
for the guard and its mark. There
is no need to compare a later
unused occurrence of that name
against new selections. All
membership and bit data for this
demand agree with the concrete
history. This proves induction to
the interval or bounded scan of
payment.

Within the paying interval a
retained demand on a reader
still has the original reading
on the input to the concrete
paying step. There was no
earlier loss at a stop. An
entry cut removing a fixed
mark to keep part of its
guard can discard that one
demand. No new demand is
introduced for a bounded
birth. The same proof covers
a mark born and paid within
one ordinary interval.

Now choose the actual payer and
its first s, using **left ends
everywhere** for the paying step.
If the actual payer is exceptional
these are already the fixed keys.
On every concrete reader before
payment this s is at the guard's
left end or earlier, or strictly
before a fixed mark. This is
[the payment argument](integer_points.md#recording-the-run),
using that G was first in its
placement. When a track has been
projected, any remaining carried
bound lies on the retained side.
The first s with this choice is
therefore still present on that
track in the paying record. This
also works if the original s
caused a stop. In that case the
cut excludes the whole stopping
placement. An s **needed** at a
retained bound would have been
at or before the bound and could
not have been excluded. Thus this
case has no such retained demand.

Sets in the current operation do
not consult clipped tracks. At
the bounded steps the selected
points used in coverage have the
original bits and membership data,
by the incoming-link proof.
Hence the prescribing s also
meets every retained set and bit
demand on this mark. Use the
original directions throughout.
One and the same paying record
works on all the remaining readers
of this debt. This provides its
link without any induction on
which marks a payer itself creates.

We have now supplied the required
finite collection in the positive
case. The construction used ranks
of finitely many rational keys.
No density or arithmetic beyond
order is required in the decision.

## 6. The count

For each finite choice at preparation
and each bounded tree run the
[finite record test](integer_points.md#1-finite-sets-of-records).
All choices are effective and use
boundedly many integer fields per
record. Sections 2–3 give a
successful legal schedule from
a yes. Sections 4–5 give a yes
from any written solution. These
two implications are what permit
using zero on a rejection.

On a yes find a finite system of
records, execute the indicated runs
and print the term. Alternatively
enumerate the original terms to a
verified witness on this now decided
positive case. Restore the original
representations and the required
pure or open convention. If e is
the maximum ground head count on
one branch of the resulting long
body, Q the original list length
and M at least one bounding the
number of child tests for one
row at a single [original move](tokens.md),
then

```text
Q Mᵉ
```

bounds all simultaneous returns
for that list. This follows on
the original derivation by depth,
as in [the earlier count](bounded_choices.md#6-decision-and-return-bound).
The bound may be very large. It
is computable from the inputs
on the stated class. Take the
corresponding finite maxima and
sums in undoing preparation.
This is not a decision for
arbitrary order-five lists at J.

## 7. A placement the selector cannot handle

Use the [two calls](choice_words.md#the-expression)
with two binary slots f,r and one unary u,
first arms in the comparison. Write L,R
for the two binary projections, D for
`λx.b` and `K x = λz.x`, z fresh.
Use the following specialization.

```text
Y c       = c L (λx x′.c R R (K x)) D
A f r u   = w (f b (u b))
M f r u   = f (a (λv.r₁ v b) (λv.r₂ v b)) b .
```

Here r₁ and r₂ are two placements
of r in different old gaps. The f
placement is shared. Only w is
a fresh gap. Take the globals Y
and `a : S → S → o`. The three
inputs for a are

```text
inside    a k l = k p
inside    a k l = l p
before    a k l = g k .
```

Y has order four, a order three.
The displayed open body abstracted
over its globals, b and w has
order five. The two inside results
are `w⁶ p`, the before result is
`g (λv.w⁶ v)`. These powers are
literal counts before dropping
repetitions. They hold with the
intended weakened supplies and
with the actual ones.

On the two ordered tracks w is
first emitted at r₁ and r₂
respectively. On the before
track its only cost is under g.
This entry satisfies the tests
above. Yet even the [stronger
query on the placements](locate_site.md#6-more-queries-when-some-readings-are-only-under-g)
has no answer. Both f queries
return the common placement.
Both r queries miss on the
shifted before input. At that
input a is constant b. The
entire dark tuple including
all these query columns is
therefore **below both other
tuples**, with no additional
mark columns. Whatever result
hole a selector promises there,
giving p to that hole alone
must still yield a hit on
both other tuples by monotonicity.
They require two different
projections and have no other
source of p. This is impossible.
The integer calculation can
carry w with its two coordinate
parents directly. This is a
separation of tests on one
entry. It is not a separation
on all implementations of a
closed equation.

### Reproduction and remaining limit

Run `python3 -B integer_joins.py`.
The [script](integer_joins.py) uses
[the typed normalizer](../check.py).
It checks six open results and
24 probes in the example.
It also checks 256,000 cases
of order and membership after
cuts and list joins, including
31,000 with an earlier contributing
list in the overestimate. There are
216 choices for the ordered trigger
and two boundaries in the example
with a lost mark reading, including
60 retaining just one reading.
A small removal test checks 2,400
early cuts. In each corresponding
control the final required name
is emitted **at** a stop and
the same strict cut is impossible.

These are finite tests of the
arguments used by the reduction.
They do not implement the tree
automata or run an unbounded
decision procedure. Repeated
stops with new names, the order
and first guard conditions, and
the earlier Exit condition are
real limitations of this route
as stated. The [one-parent
method](bounded_choices.md)
and its [query extension](locate_site.md)
do not have these restrictions
on the order of a list at a
trigger or on the names at
a stop. Neither argument
settles the unrestricted bound.
