# Passing calls with several parents

**An ordinary decision theorem for the words in [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).**
A call can make a new gap at unrelated
old places on different tracks. There
need not be a query distinguishing
these tracks. We give a decision for a
class of such systems with simultaneous
deadlines and arbitrary repetition.
This is a lemma for [the problem at J](bounded_choices.md),
not a Lean result.

We use Stéphane Demri and Karin
Quaas's [tree constraint automata,
LMCS 2025, sections 3–4, Theorem 4.16](https://arxiv.org/pdf/2302.05327#page=23).
Their theorem is about nonemptiness.
The work below is to make the
correspondence with actual calls,
especially when a producer needs a
later payment using its **own**
outputs. The [earlier placement
argument](dense.md#6-why-no-run-is-lost-by-cutting-early)
uses dense intervals without these
payments.

### The problem with reading time in just one direction

A gap can be used only **after** it
was made. A debt created when making
that gap has to be paid **later**
still. If we follow a payment, the
paying step can ask for that very
gap. So verifying a finite run by
following its requirements can give
an *infinite* tree.

Use one integer for time and a few
more for the positions of a call.
Copy a lower and an upper integer
bound along the whole tree. Do
not specify their values. The
automaton allows the infinite tree
but requires a single finite range
of times and positions. The result
can be folded into finitely many
records. We use the time inequalities
to run the calls. We need no
ordering of the records by the
directions in the tree.

One spatial number is used for a
whole group of positions. This is
why simply reading off a strict
order of all the positions would
be incorrect. In particular equality
at a deadline needs a proof.

## 1. Finite sets of records

Here is the exact consequence of
the cited theorem that we use.

Fix finitely many record kinds,
each with a bounded number of
integer fields. A record has a
finite choice of rules. One rule
can test its own fields and require
a bounded list of witnesses, each
another record of a prescribed
kind. It tests each witness's
fields against the requesting
record's. Use Boolean combinations
of equalities and strict orders.
Links need not be injective. We
can use the same witness several
times. All tests on the finitely
many discrete labels can be made
by choosing the rule and kinds.

**Lemma.** It is decidable if
there is a **finite** collection
of records with a required root,
meeting all witness requirements.
In the positive case one such
collection with choices of witnesses
is computable.

**Proof.** Take one location per
kind, using the root for the
initial location. Pad all records
to a common length. Put two
additional integer fields lo,hi
in every record. Require lo ≤ hi
and every ordinary field between
them, inclusive. Use the same
bounds at parent and child, by
two equalities on each edge.
Use a one-letter input alphabet,
all locations accepting and a
fixed branching degree at least
one and at least the longest list.
Pad unused children with a
permanent dummy location which
just copies fields. Encode each
rule by a transition, putting
the local test on an edge even
when there are only dummy children.
The constraints compare a node
only with one child at a time.
When two witnesses have to agree,
copy the required fields into
extra fields of the requesting
record and test against those
copies.

A finite solution supplies bounds
and unfolds to an accepting tree.
Conversely in an accepting tree
the bounds at the root hold
everywhere. There are only
finitely many kinds with field
values in that interval. For
every occurring pair of kind and
field tuple take one occurrence
and use its rule with the tuples
at its children. These records
work, since requirements do not
consult the choices made **by**
the witnesses. Drop dummy links.
Demri and Quaas decide whether
the tree exists. After yes one
can also find a finite solution
by increasing the range and
enumerating finite choices.
With just order and equality one
can renumber a range from 1.
This proves the lemma.

This method does not give a
test on all pairs of records.
In particular one cannot require
from the lemma that all records
with a certain time give exactly
the same tuple of spatial choices.
We will not need that property.

## 2. A passing interval

We specify the assumptions so
that the result can also be used
without a lambda calculus.
Use the [first readings and cost
tests](bounded_choices.md#placing-indices-and-paying-marks).
The initial data are finite.

* There are n ordered tracks and
  u sets. Each ordered track
  has a list of distinct names.
  Names are **gaps**, for arbitrary
  insertions, and **marks**, for
  debts. Each can have readers
  on several tracks and can be
  present in any of the sets.
  A name can also be invisible.
  Each has a finite label. A gap
  can be split into consecutive
  copies with the same label,
  readers and memberships. Their
  order must be the same wherever
  read.
* Choose one of finitely many
  operations with at most k slot
  indices. Insert indices at
  gaps. Several occurrences can
  be inserted with one order at a
  gap, splitting it into residual
  gaps before, between and after.
  Use a placement wherever its
  gap is read. Every input list
  continues through to its end.
  Old names other than split gaps
  and paid marks persist.
* The entry consults just the
  first-index list on each track,
  the indices present on each
  set and, for each index, the
  union of designated bits of
  the labels of its placements.
  It can also see if the index
  has any placement. All data
  have fixed finite bounds. For
  the moment assume no insertion
  at the start independently of
  the placements.
* At each first index the entry
  prescribes a list of **new**
  gaps and marks on that track.
  This index is their trigger
  there. Use only the first
  emission of each new name per
  track. A new name can have
  different triggers, even with
  different indices, on all of
  its readers. Its label and set
  memberships are part of the
  entry. They need no parent.
* One index s can pay an old
  mark m if the entry and m's
  label allow it, s is present
  on all m's sets, its bit
  union includes m's bits,
  and the **first s** is
  strictly before m on every
  track reading m. Marks can be
  paid separately. One s can pay
  any number of them. New marks
  must wait for a later step.
  No step can require that a
  certain mark is or is not
  paid. These are monotone
  requirements on readings,
  memberships and bits.

Thus, for instance, adding another
s at a gap whose readers already
read s, whose memberships and
bits are already included for s,
and where no first-index order
changes, has no effect on the
entry. For a flag recording mere
presence include an extra bit
at every placement. We can
instead omit that flag if it
is unused.

Initial marks use their exact
initial positions. Every **new**
mark m has a private new gap G
immediately before it on each
of its ordered readings. Use
exactly the readers, memberships
and bits of m for G. A private
guard at an invisible mark can
be included too. Guards count
as gaps. These are the [extra
diagonals](bounded_choices.md#representations-and-guards)
of the matching application.
The term 'private' just says
which gap is attached to a mark.
It need not be used for payment.

For a bounded list of required
final gaps we may prescribe
their labels, readers, memberships
and orders among themselves.
One tuple is required. Extra
gaps do not matter. Multiple
requirements at a gap can be
represented by different copies.
With no final requirements use
the empty list. Require all
marks paid, including invisible
ones.

### Two local conditions for coverage

On a track, keep one list of
the new names for each first
index. Impose both conditions
below.

1. For the **same index** on
   different tracks the lists
   of new gaps, ignoring marks,
   extend to a common order.
2. If such a list has a mark,
   its guard is the first gap,
   followed immediately by the
   mark. There is no other
   mark in this list. In the
   common order require all
   guards first. More precisely,
   on tracks reading different
   guards at this index, place
   their guards in the same
   initial group, with no two
   members of this group on one
   such list. All other gaps
   follow it.

For 2 count as guards in the
group only those triggered here.
A guard read at this index
always has its own mark here
too. This last assertion is
part of the private gap rule.
The tests are finite. It is
enough to compare the lists
sharing one **placement** of
the index, if the check is made
on every possible selection.
The stronger index test is
convenient since the positions
of the actual first placements
can change when paying a debt.

The coverage below assumes a
run that **reserves** each G
until payment. This means there
is no placement or split there
before the paying step. At that
step use no placement or just
one of the paying s there.
Neither G nor its remaining
pieces are used for later
placements or in the final
tuple. Fresh **outputs** at the
paying placement are unrestricted.
This condition is needed only
to get the records from a run.
For an arbitrary word problem
it would be wrong to assume
all solutions have it. The
[matching construction](bounded_choices.md#placing-indices-and-paying-marks)
supplies precisely such runs
by taking the guard filling to
be the extra diagonal alone.

**Result.** There is a terminating
test which is sound for existence
of an unrestricted passing run
and complete for every reserved
run satisfying 1 and 2. Thus on
any class where the reserve is
available for coverage it decides
the question. No rule for one
parent or for distinguishing
readers is used. The proof of
soundness in sections 3–4 does
not use 1 or 2.

## 3. The finite test

Give each initial gap its own
line. On a track compare different
lines by that track's initial
order. Within a line compare
integer keys. A coordinate is
a line and a key. A **point**
has the finite data of one gap
and one coordinate for every
ordered reader. A reader must
read the indicated line. For
initial gaps use one common
key on all readers. A point
can have no coordinates.

A list of input points is
**separated** if on each track
the coordinates of all the
points read there are different.
We need no comparison between
points not read together.

Use a root record for the
initial payments and the final
tuple. Use one kind of action
record per entry and discrete
choices below. Give the latter
an integer time. There can be
many records for one entry and
many actions at one time. Define
their tests as follows.

### Making an action

Choose a separated list of
points with one index per point.
Keep at most

```text
k (n + u + f + 1)
```

points for f union bits. A
word on one gap can first be
split into individual placements.
Compute the entry from these
data, reading by coordinates.
For every present index on a
track we know its first coordinate
there. For a new gap w prescribe
its data and give it on each
reader the coordinate of its
trigger there. This is **one**
output point for w, not a
separate one per reader.
Several different outputs can
have the same coordinate. For
a new mark prescribe the same
data, now using the trigger
coordinates as deadlines.
In particular G and m have
the same coordinates.

Use two kinds of links.

1. For each input point require
   an initial point or one
   **strictly earlier** action
   with a specified new gap giving
   exactly that point. Check this
   on all readers, the entire
   label and all memberships.
   An initial point has the
   initial gap's data and any
   common key. There is a link
   even for an invisible point
   used by the action.
2. For each new mark require
   a **strictly later** action
   and one paying index s.
   Check the entry, label,
   memberships and bits as
   before. On every ordered
   reader require its first s
   coordinate **at or before**
   the deadline. The same link
   pays on all readers.

At the root demand payment of
initial marks in any action by
the second rule, comparing the
initial mark with the **line**
of the first s. That line
must be strictly earlier. For
the final pattern use a separated
tuple meeting its specifications
with the first rule for each
point, from any time. An empty
target still requires all initial
marks paid.

These are the tests of section 1.
Each field of an output point
or a deadline either has a
finite value or copies a field
from one of the action's own
inputs. In particular only
one pair of records is tested
at a link. The local selection
bound is enough since on any
step one can retain a first
placement per index and track,
one per set, one per union bit
and one if necessary for mere
presence. Omitting the rest
has no effect on the entry,
the list of emissions at any
first index or payment of any
mark. Residual pieces can be
split again. For the reserve
convention an omitted placement
at G leaves all its residual
use empty.

## 4. Soundness, especially at equal keys

Consider a successful finite
collection. Split the initial
gaps at enough keys in order,
using one gap copy per key
used on its line. Unused initial
gaps can stay. On the initial
track retain the position of
each old mark between lines.
A coordinate now names a **group**
of positions, not an individual
position. All that matters is
that strictly earlier coordinates
are earlier on the actual track.
Every descendant at a placement
inherits its coordinate on that
track. New gaps inherit just
as specified in section 3.
Residual pieces keep all their
coordinates. There is no
restriction on the order *within*
a group.

Execute each action record once,
in increasing time with arbitrary
tie breaking. The incoming point
of any link is still available.
Indeed one can reuse any gap by
retaining a piece. A point needed
with several unrelated readings
has a single supplying name from
the linked action. Two distinct
input points of a record cannot
require conflicting choices at
the same actual gap. If read on
even one track they would have
the same coordinate there,
contrary to separation. Invisible
points can always be split. This
also covers reuse of an initial
gap. Put down the prescribed
placements. Their first-index
orders are correct by separation.

Now pay every old mark linked
to this action. For an initial
mark or a strict comparison on
every track there is nothing to
change. At equality the first s
could physically follow the
mark. In that case put one
**additional** s in the last
piece of the private G, just
before the mark. Do so also
if several marks make such a
request for the same s.

Here is the full check.

* The last piece exists just
  before the mark on all its
  tracks. Splitting and inserting
  at any gap preserves this
  property, with the last piece
  of G used throughout. It has
  the same memberships and bits.
  If the current choice includes
  that piece, put the extra s
  after the current placements
  there.
* The index is already present
  on each relevant track and
  set. Its union already includes
  all the bits. There is no
  change to that information.
  On each reader the new s is
  either later than the first s
  coordinate or at it. The first
  coordinate itself cannot change.
* All the **other** first
  indices have different
  coordinates on that track.
  Additional placements for
  other indices likewise come
  no earlier than their prescribed
  first coordinates. Thus the
  whole order of first indices
  is unchanged, even for many
  payments together. The actual
  first s is now strictly before
  every mark assigned to it.
* A first emission can move to
  a different physical gap. Its
  coordinate is unchanged and
  its memberships and identities
  are those in the very same
  entry. There is just one new
  gap across all its readers.
  This is why we use the actual
  [first-index rule](bounded_choices.md#reading-the-operator),
  not an arbitrary table that
  could inspect which physical
  placement came first.
  Thinning after these changes
  is harmless. Keep the **new**
  physical first placements.

The only new marks are those of
this very record. All their links
go forward. This proves induction
over the chosen execution order.
The output pattern is available
by its incoming links, using the
same separation argument. Multiple
links choosing the same supplier
do not add a capacity condition.
In particular there is no need
to unfold and then execute an
infinite tree of calls.

## 5. Coverage by intervals

Start with a finite reserved run
as in section 2, thinned as in
section 3. Give each gap reading
a window on its initial line.
Use nonempty intervals of rational
numbers with an included left end
and excluded right end. Initially
use `[0,1)` on every reading of
its own line. On each track keep
windows disjoint and in order.
Partition the readers of each
gap into tied groups. Each group
has one window common to it.
Initially all readers of an
initial gap are tied. In forming
a new gap group together just
the readers coming from the
same placement and tied group
of that input. Old residuals
inherit the old groups. Use
these rules for the windows.

1. Subdivide a gap's window for
   its residual pieces and its
   individual placements, in
   their common order, using the
   same subdivision at every tied
   reading. Do this separately
   for each different window.
   Keep the placement window
   even where the placement
   is not first.
   An unselected gap keeps its
   windows.
2. In one placement window put the
   windows of the new gaps
   first emitted there in a
   common order as in section 2.
   Use the same window for
   all tied emissions of one
   such gap. If a guard is
   emitted, put its window at
   the very left end of that
   placement window. Different
   guards there
   on disjoint readers can use
   the same window. They can
   subsequently be subdivided
   separately. All other
   windows there lie
   strictly to their right.
   If a name comes from several
   placements it inherits a
   group at each. It remains
   a single gap.
3. At the use of a reserved G
   its unique s placement may
   take the entire window of
   G, with left end included.
   Leave no earlier residual
   window since there is no
   future demand on those
   residual pieces. They can
   just be ignored. There is
   no such exception for a
   gap that can still be used.

Strictly speaking in 2 when
different guards use the same
window we require disjointness
only on a common track.
Occurrences tied by descent
through one placement share
its subdivision. Windows for
distinct names on disjoint
readers need not stay aligned
with each other. Tie groups
are defined by descent, not by
equality of numerical windows.
When no
reader is common the relative
subdivisions cannot enter the
proof of a track order.

### Recording the run

Retain the finitely many left
ends used anywhere on each
line. They can be replaced
with their ranks. In every
placement window allow every
retained key in that window.
For each actual step take
the family of records at its
step number given by **all**
choices of one allowed key per
placement group, independently.
This is finite. On any track
the selected positions are
strictly ordered, so this gives
the same entry throughout.
Use final points with the left
ends in their windows. We
justify both kinds of links.

**Production.** Follow a desired
point back along the unchanged
gap and its residuals to its
creation. For an initial line
all readers are tied and one
common key gives the point.
For an output w of a step,
each requested group key is
in the window of the very
placement group that produced
it. All requests of this one
point to **one** placement
group agree. Choose these keys
there and fill the other fields
arbitrarily within their windows.
The producing record is in the
family. For a name with no
ordered readers just use its
discrete data. There may be
different witnesses for different
uses of one actual gap. This
causes no problem since the
family contains all of them.
Use the same argument for the
final tuple.

**Payment.** Suppose an action
creates m, later paid by s.
Take the actual paying step
with **left ends everywhere**.
It is one common record, even
if it has to pay on many
tracks. Consider one reading
of m. If the first s is in
its guard, it is at the left
end of the guard window, hence
at the left end of the very
placement which made m.
Otherwise it precedes the
guard. Nothing could intervene
between the reserved guard and
m. In this case on the track
it is strictly earlier than the
left end of that placement,
since all later subdivisions
respect the windows and the
guard was first there. Thus
for every variant of the
creating record the chosen s
is at or before the coordinate
of the new mark. This is true
on **all** its readers at once.
Memberships, bits and labels
are unchanged. If there is
no ordered reading only the
latter tests matter. An initial
mark uses the initial line order,
which is preserved strictly.

Every resulting record has all
required links. The root can use
the initial payments and final
tuple. This proves coverage,
including when the payment uses
a point produced by the action
creating the debt it pays.

## 6. Examples and limits

### A necessary equality in the test

Start with one gap a read on
two tracks and an initial mark
d after it on both. Allow two
kinds of step.

* The first kind needs one
  index on both tracks and pays
  d. There it gives a guard G
  and mark m, in that order.
* The second kind can pay m.
  Require its one index to use
  a bit available only at G.
  Give G and m that bit.

Place the second index in G.
This two-step solution is
reserved. If we demanded a
strict coordinate comparison,
every first action would need
an earlier spatial value of a
first action to make the paying
point. No finite collection
could do it. This is compatible
with strict **time** in both
links. The first action makes
the gap before its use, and
the second pays m after the
creation of m.

For precision, if unrestricted
placements of one index at
different labels are allowed,
a bit at a separate **later**
placement could also furnish
the union. In this example
give a one-bit label of its
own to a, and **forbid that bit**
in the second step. This makes
the stated requirement on G
exact.

### Why one cannot infer physical order from equality

Use one line and two records
of the first kind at the same
key. Let the second kind request
just the G of the second record,
paying both m's. In a physical
realization one G may already
lie past the other's m. The
extra occurrence in the first
G repairs this. This uses that
the label and membership tests
on s are by union. Testing a
count of physical placements
would change this step.

### How the test can lose a solution

With just one reader, let the
first step instead produce

```text
w   G   m
```

at its index. Give w and G
separate bits. In the second
step require two indices x,s
in that order, x using just
w and s using just G, by
requiring their bits and
excluding the other bits.
Use s to pay m. Again a
two-step run works. Now a
record of the first kind with
the **least** spatial key has
no payment. The paying s would
have to be no later than that
key. The preceding x would
require a still smaller key
of some first record. Thus a
free gap before the guard is
a real obstruction to the
coverage proof. This example
addresses the test on records.
The [one-parent decision](shared_positions.md)
already permits that particular
one-track operation.

### A crossing with deadlines

Take the two lists `a b d` and
`b a d` with d initially due.
Use a first action with an index r
required to use both a and b,
permitting just their bits. Pay d
at r. On both lists at the first r
make G,m,w in that order, with a
new guard, mark and ordinary gap
each time. Permit a second action
to pay any m with its one index
s, using G's bit as above. Its
list has no other index.

Split a,b into two copies in order.
Use r once at a₁,b₂, then use a
fresh r at a₂,b₁. The first action
makes one w at a₁ and b₂ on the
two tracks respectively. The
second makes one w at a₂ and b₁.
Thus the two w's have opposite
orders, and each w was made at
different parents. A single s
at both G's pays both marks. The
separation needed for the desired
w's is available with two keys on
each line. The G,m pair on both
tracks at each call uses the same
key as its w on that track.
There is no demand to use one
call's G and w as different
points in a **single** selection.

### Checks

Run `python3 -B integer_points.py`.
The [script](integer_points.py)
checks the examples above on the
words. It also checks 48 small
ranges of records with a producer
at time 1 and a payer at time 2.
For that control it takes one
point per index in the payer.
It deletes records with no usable
witness until stable. The
least-key arguments above apply
even with extra placements and
arbitrary times.

Among 26,244 two-track choices
of orders and positions of three
guards relative to the three
paying indices, 23,940 need a
repair and 15,300 need more
than one. The corrected words
retain each first-index order
and coordinate, and pay each
mark strictly in time and space.
The word checks display just the
last unused piece of each gap.
They do not implement the
infinite-tree test. The examples
are on records and words. They
do not assert necessity of a
particular choice of calls in
a closed matching problem.

This proof so far treats one
passing interval. To use it for
a whole input we need to preserve
the coordinates and payments
through changes of track and
cuts, including a mark created
in one interval and paid in
another.
