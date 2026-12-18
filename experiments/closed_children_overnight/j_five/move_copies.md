# Moving insertions to bound the number of first payments

**A sufficient computable bound at order five.** A new
obligation can occur on several words, even at unrelated
placements. Suppose that in every ordinary interval the
placements triggering such obligations are in a bounded
list of entry gaps. A gap can be used arbitrarily often.
In particular the list does not bound the number of
placements in any gap or their possible permutations.
The [precise condition](#1-the-hypothesis) is only for
marks. There is no restriction on the origin of ordinary
output gaps, or on the placements supplying payments.

The conclusion is a bound on simultaneous local returns
at J under the Exit and ordinary empty-probe conditions
below. The count now depends on the supply of positions.
[Two fixed tables](payment_width.md) show why the number
of words and tables alone need not give enough first
payments. This is an ordinary draft for [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).
The hypothesis is not known for arbitrary inputs.

### Idea

It can be impossible to pay two old marks by one call.
Instead of trying to merge their payers, make extra
copies of the calculation. Interleave the placements
of those copies **within** each chosen input gap.
A few marks of the copies can now be earlier than all
the others in the relevant orders.

The copies have to be real calculations. Moving a call
may also move a position needed for another call.
We use passing copies at the end and retain the original
positions too. For a new gap that should follow the
move on one reader but stay fixed on another, take
the earlier of its new and old positions. For the
second reader the old position wins. At a cut even
this reasoning needs a qualification. A stop can
leave a new name but no surviving placement at
which to make it a second time.

## 1. The hypothesis

Use [the word problem and conventions](payment_roots.md#1-setting-and-two-earlier-lemmas).
At one atom o of order one take
`ord(A → B) = max(1 + ord(A), ord(B))`. The
target `J = λg:(o → o) → o.g (λv:o.v)` has
order four. Allow unknowns up through order five
with repetitions, αβη and capture-free simultaneous
substitution. Use the [bounded tree, Exit condition,
coverage and printing](bounded_choices.md).
Ordinary empty probes pass without fresh emissions,
apart from the already supplied free reserve.
We allow stops with emissions at indices, sets,
support bits, arbitrary first lists and bounded
joins.

An **entry gap** is one gap in the concrete input
of an ordinary interval. We use its placements
anywhere in the interval. Splitting the gap at a
placement leaves pieces before and after it.
All the pieces of this gap, after arbitrarily
many placements, are still counted as the same
source. A **new** gap emitted at such a placement
does not count as a piece. Positions at this source
have a common order on the readers of the gap.
Only prefixes of that order need survive.

Here is a sufficient condition with an effective
test. In each interval distinguish at most a
computable number l of entry gaps, for instance
fresh gaps of the preceding bounded operation.
Require at every ordinary birth with two or more
ordered readers that on **each** of them the
triggering first placement is in one of these
gaps. Different readers can use different gaps,
indices and placements.

One finite version tags the fresh gaps of the
preceding individual step or leaf by their separate
identities. Tag every other gap 'other'. On each
track keep the possible gap labels, reader sets,
bits, set memberships and these tags. Overestimate
by closing under all ordinary entries with the
placement bound and [finite input test](bounded_choices.md#the-input-test).
Allow loss of readers. Residuals retain their tag
and entirely new gaps take 'other'. At each
possible ordinary entry with a multireader mark
check that every first placement triggering it
has a distinguished tag. A placement belongs
to one gap. In the concrete run used for coverage
there are no optional identifications needed
for this test. Use an overestimate containing
every possible first placement, with at least
one per index and ordered reader where present.
Failure is inconclusive.

For a more general sufficient hypothesis it is
enough that **some** concrete solution schedule
when one exists has the following properties.
These can be hypotheses proved separately.

* There are at most l distinguished entry gaps
  in each interval. For marks with at least two
  ordered readings **surviving at exit**, the
  readings must be at the distinguished gaps as
  above. Keep marks passively even after their
  assigned ordinary payments within the interval.
  The number of other such marks can instead be
  bounded by a given constant E.
* One can also count a reading anywhere inside
  the block of a placement in a distinguished
  gap, even in a descendant insertion there.
  In this version bound by L ≥ 1 the number of
  such marks at any one placement on one reader,
  counting all its descendants. In the direct
  version take the maximum of one and the
  number of new marks per call.

All bounds can depend on the input and the
enumerated finite choices. Sections 2–4 work
with a concrete interval on separate physical
gaps. Section 5 explains the use of that local
proof through later intervals.

## 2. Pieces retained after all the ordinary calls

Fix a successful calculation for coverage.
On each gap keep separate pieces for placements,
including repeated placements of one index.
Treat a retained gap as permitting arbitrary
further common subdivisions. All old marks can
be retained passively until the end of this
interval, with every actual loss of a reading.
Omitting a paid mark was justified by an earlier
occurrence of the same index. Its passive position
does not change any selection or emission.

Retain the following finite data at exit.

1. After every placement, just **after** the
   entire insertion there, keep a piece of
   the gap used for the placement. Reserve
   it throughout the interval, even if it
   loses all its ordered readings. The
   [residual lemma](end_calls.md#residual-lemma)
   gives a passing selection for every old
   call on precisely these pieces. Call it
   the end selection. It has the same finite
   data except for removal of suffixes on
   cut words. Each new site in the end
   version has the original memberships
   and costs. A reading of a new site on
   a word is made by this version only if
   the reservation at its trigger survived.
   In this case the site was made there
   originally **before** that reservation.
2. Keep every gap piece needed for further
   operations. These can include any finite
   additional demands from the rest of the
   calculation. We can equivalently keep a
   piece of every residual gap. A gap seen
   in several orders is given the same
   subdivision in all of them.
3. In each distinguished gap order the
   individual placements made **in that
   gap itself** and all the unused pieces.
   At a placement, the insertion on reader t
   consists of the new first emissions there
   in order, with all their later insertions
   on t. This is an interval on that reader.
   It can be empty. A new name on t belongs
   to only one such insertion, via its
   first emission on t. On another reader
   it can have an entirely different origin.

### Dividing an entry gap

Reserve also a small unused piece just before
each direct placement at a distinguished gap.
Take the left and right reservations so close
that they bound the whole insertion and nothing
more. These extra pieces can be protected from
the outset, arranging all later uses of residuals
on the corresponding outer sides. On each
reader the surviving reservations and pieces
of this entry gap form a prefix. If its left
piece survives but the right does not, declare
this placement exceptional. This includes a
possible stop right there. An end cut at the
edge of an insertion is allowed to count in
the same way.

There is at most one such placement per entry
gap per reader. Set the whole placement with
its insertion and the two bounding reservations
aside on **all** readers when exceptional anywhere.
Divide the remaining sequence into consecutive regions where
the surviving readers are constant. Keep the
regions on opposite sides of a set-aside
placement separate. For n ordered readers
at most 2n+1 regions per gap suffice. Indeed
each reader can drop once, and there are at
most n exceptional placements. Include the
ordinary unused pieces in this division and
subdivide at each cut if necessary.

In a region every reader sees the whole
of each insertion there or sees nothing
of the region. This follows from persistence
of the right reservation through a prefix
cut and the fact that the left reservation
was already before the block. In particular
all the descendants of such a placement
on a surviving reader are retained. At the
very beginning of a nonempty region reserve
a further piece, on its exact surviving
readers, **before** its old positions. Split
the first unused piece there. If the first
event is a placement, use the reservation
to its left. At a change by a cut between
old positions choose the piece on the
correct side of that cut. None of these
subdivisions incurs new memberships or
bits for a placement.

We call positions in the regions, including
their insertions, moving positions. All
other positions are stationary. A site can
have both sorts of reading. On each word
a moving insertion has one distinguished
entry gap and one region. Different regions
have disjoint interiors on that word.

## 3. How to realize an interleaving

For each region choose an interleaving of
finitely many copies of its **top** sequence,
with the same copies on every region. Its
top items are the direct placements with
their blocks and the required unused pieces.
A block keeps all its contents together.
Different regions can use different
interleavings. Use only new positions in
the reserved part before the old positions
of each region. Thus a whole copy keeps
the old order separately on every word.
When an item moves on a word, its new
position is earlier than its original.
Within a single copy compare positions in
one moved block by their original internal
orders.

**Claim.** At exit one can append passing
calls for each of these copies with the
following properties.

* At an old gap piece needed for an end
  selection or for the future we obtain
  a placement at the copied position on
  every moving reader and at the old
  position on every stationary reader.
  This can be a placement repeated in
  several physical gaps. The statement
  concerns its first position on each
  reader. Its union data are the old ones.
* Each call in the copy has its passing
  end profile. On a moving reader its
  new marks are at the copied positions
  of the old marks. On a stationary reader
  a new mark can be absent. If present
  it is later than its old counterpart.
* Every internal payment of a newly
  copied mark works within that copy.
  The old gap orders and old marks can
  also still be used.

Here and below using an old position multiple
times means using separate small pieces of
the same gap, in any common order preserving
all the prescribed within-copy comparisons.
All the old **distinct** positions referred
to in a single selection are separate.
A comparison to a passive mark is strict,
so such subdivisions preserve it.

### Construction

In each copy replay the original calls in
their original chronological order, using
their **end selections**. The copies themselves
may be run one after another. The positions
from which they start are disjoint pieces
in the original layout. All new calls pass.
We describe how to supply the required
pieces at each step.

At an entry gap the construction is literal.
A required piece in a region uses its new
position in the chosen interleaving. A
piece outside the regions uses its original
place. A piece of a different entry gap
uses its own old place. In particular the
reservations after a placement can have
lost readers. No missing reading is
required on the copy. For a direct placement
in a region put the new placement at the
position for its block. Its post-placement
reservation, if also needed, is just after
that block. It has the same surviving
readers. This respects all first-index
orders on the entry gaps.

Now take a gap w made by a call A of
the original calculation. By the time it
is needed the copy of A has run. Denote
its output at this site by w′. Use the
following rule for a required piece of w.

> Place at the old piece **and** at a
> corresponding subdivision of w′.
> Use the same indices at both and take
> the first reading on each word.

Choose the order of the subdivisions of
w′ by the original subdivisions of w.
Keep it on every reader of w′. Include
separate pieces for all the later
placements, their residuals and requested
future positions. On a moving reader a
placement with insertions is made at the
location for the corresponding block,
as at an entry gap. On a stationary one
the additional positions on w′ need not
give any first readings.

Here is the induction justifying this
rule. Suppose the placements of the copy
of A have the claimed first positions.
Through any retained first index the
end list agrees with the original list.
The original selected pieces are still
present wherever requested, so all
moved and stationary first positions
together realize the passing list.
The two cases below justify the step.

1. If the reading of w is inside a
   moved block, the trigger and its
   right reservation survived there.
   This is true also for a trigger
   further inside the block, since no
   suffix of the block was lost. The
   copy of A therefore emits w′ in
   exactly the corresponding insertion,
   with the same order among its
   siblings. The positions there precede
   the old w. All the new subdivisions
   on that reader are available.
2. On a stationary reader either w′ is
   not read, or its trigger is at the
   old reservation **after** the whole
   original insertion. In the latter
   case every surviving old piece of
   w on that reader is earlier. If w′
   occurs there, the whole original
   insertion survived on this reader,
   so no originally lost piece has
   gained a reading. In particular a
   cut through the original insertion
   does not cause w′ to be reintroduced
   after the cut.

For precision, the last assertion uses the
following fact. If a piece **inside** an
insertion ever lost its reading, the right
reservation of the creating placement was
also lost. This includes later placements
made on an already invisible part. In a
region with no surviving reader at all
the construction still retains the set
and historical data. Any costs of the
duplicate w′ are identical to those of w
at birth. They have remained unchanged
through this interval.

Thus the rule supplies exactly the required
first positions and unions. In computing
an end selection there may be several
placements of one index. Every required
piece has these first positions, and
taking first occurrences again over the
index gives precisely the transported
old order. The same reasoning for marks
gives the stated locations, without ever
using the mark itself as a gap. This
proves the induction. It would not be
enough to use only w′, since two stationary
sites of w and another gap could be needed
in the opposite order.

### Paying within the copy

For a copied m and its original internal
payer C at index s, take the copy of C.
It is later than the copy making m.
On each reader of the new m, the old m
survived and an end reservation of the
first paying s was strictly before it.
The position just constructed for this
reservation is still earlier than the
copied m, by transportation on a moving
reader, and by the old comparison and
the delay of m on a stationary reader.
This includes positions in different
regions of the word. The reservation
can be in the private guard. Sets and
old bits are unchanged, so the same
index of this one call works everywhere.
This proves the claim.

## 4. Counting the controllers

Use [the grouping by cost and destination](payment_roots.md#2-how-many-first-payers).
For ordinary births distinguish type, direction
requirements, memberships, bits and destination
interval, or the actual bounded step and index.
Use a computable bound g on the number of these
groups in the interval. A controller is a member
read at least where the other mark is read and
no later on each such word. This is a comparison
at the exit of the birth interval, carrying the
marks passively. Every comparison is within
the same group.

Take first the original marks with at least two
surviving ordered readings. Except for at most

```text
e = E + l n² L
```

of them, all the readings for one mark lie in
movable blocks. Indeed there are at most l n
set-aside placements. Each accounts for at
most n L such marks over all readers. The
word causing the exception might not itself
read the affected marks. In the direct version
a placement makes at most L marks in total,
so `E + l n L` would suffice.

For the remaining marks refine the groups by

* the nonempty reader set,
* the region for each reader,
* the order with ties of their top placements
  in each region.

A mark gives one coordinate per reader, its
top placement in the indicated region. A block
for the order lemma consists of all coordinates
in a common region, sorted in the specified
order. In particular several coordinates can
be the very same placement. At any one point
in a region, a fixed coordinate can belong
to at most L members. This is exactly the
multiplicity in [the interleaving lemma](order_copies.md#2-statement).
The number of regions is at most l(2n+1).
All refinements therefore range over a
computable finite set of at most h choices,
say, including the g possibilities.

Use that lemma simultaneously over the refined
families. Let T be a common upper bound on its
counts over dimensions through n, taking
at least one. At most `C = Tʰ` copies are
needed, with at most C covering members per
family. If there is no family we can simply
leave the schedule unchanged.

Run these copies by section 3, placing them
ahead of the original positions within each
region. For a member of a refined family all
its original surviving readings are moving,
and exactly those readings are made by each
copy. All costs and destinations agree. Strict
precedence of the covering top placements
implies precedence of the whole blocks there.
A covering member controls itself as well.
Every original member is later on every
reader than its counterpart in a copy. Thus
the covering members suffice for all marks
of these families, **including the originals**.
The positions of two marks inside one block
never need to be compared by the order lemma.

Keep each of the e exceptions and any copy
of it separately. For the remaining original
marks and their copies the number of ordered
readers is at most one. One earliest member
per reader in each group, and if necessary
one invisible member, suffice as controllers.
A bound for the ordinary births of this
interval is therefore

```text
h C + e (1+C) + g (n+1) .
```

The bounded births are counted separately
as before. The argument so far has not
moved any of the bounded steps or assumed
that their selections can be repeated.

## 5. Passing on the old calculation

We still owe the external payments and the
orders used above this interval. Here we
specify the output of the construction
on which to continue.

For every old gap position needed by the
rest of the calculation take its original
piece together with the pieces supplied
for it in **all** the copies in section 3.
Use one common filling there. On each
reader take the first of these positions.
The resulting projected word of old gap
names is exactly the old one. In detail,
on a stationary reading the old place
is first. On a moving one the first place
is in the interleaving, at a position
of that item in one of the copies.
For two different positions x before y
on this reader, each copy's y has its
own earlier x. Taking the first of each
over the copies preserves strict order.
This works for all positions, also those
in the interior of a moved block. A
physical duplicate with a later unwanted
reading has no effect. There is no new
reading of a lost piece. Sets and bits
are exact by union.

For each old mark still awaiting payment
above this interval keep the mark and
all its copies individually. Assign all
of them to the **same original later
payer and index** for now. Each occurrence
has exactly the old type and directions.
Every reading of any of them is on an
old reader. At every such reading, each
projected old gap position originally
before the mark is still strictly before
this occurrence. This follows from the
within-copy order or the stationary delay,
and taking minima of gap positions as
just described. Memberships and bits are
the old ones.

The following implementation also explains
why this suffices at intervening cuts or
repeated uses of a list.

1. Use the same later indices at all the
   physical pieces of one projected position.
   When a common filling is split, repeat
   its order at all its constituents.
   The first subpositions are at the
   earliest constituent on each word,
   with the same suborder. At an ordered
   scan the first-index lists therefore
   stay unchanged. At a retained mark
   the same earlier projected gap pieces
   and emissions at first indices persist.
   If there is an actual stop before an
   old mark, it is also before every
   one of its copies on this word. In
   particular none survives a stop at
   which the original would be lost.
2. For an optional cut project to the
   old gap positions and unpaid old
   marks. To see explicitly that the cut
   can be lifted, the **first** among
   each unpaid mark and its copies occurs
   in the very same old merged order
   with the projected gaps and other such
   first marks. On a moving reading every
   copy has it at the corresponding place,
   and on a stationary reading the original
   wins. Thus one can cut after the indicated
   prefix of first occurrences. Repetitions
   retained before that cut preserve the
   earlier comparisons. This first-occurrence
   projection also commutes with the scan
   in 1, since both are determined by the
   same first indices. When a bounded step
   pays a group, remove all the respective
   passive readings.
3. At a list join take each required whole
   word with all these pieces. The first
   readings after concatenating and projecting
   are the same as after projecting each
   word first. In particular every new
   charge bit or membership of an extra
   mark is also present on the projected
   old mark. Unions over the pieces of
   a projected gap give its exact charges.
   These rules include lists used only
   in support tests. No separate check on
   the number of copies of a name occurs.

It follows that the originally authorized
later payment covers every associated mark,
including the extra ones. On any ordered
reader the same index already had to be
before their first reading, and all the
needed bits and sets are covered.

### Several intervals

Perform the construction from leaves towards
the root. One may work on the projected
calculation at entry to each next interval,
then expand the gap placements in 1. To
avoid any hidden identification in coverage,
here are details. A common filling is a
list of actual pieces to receive a common
subdivision and the same placements. Use
all of them, putting nothing in unused
new positions. Points used for distinct
placements have separate pieces. At the
next interval a distinguished **projected**
gap has exactly its original readers and
order of subdivisions. For each reader
its first physical piece supplies this
order. A region can be filled at the start
of the indicated part of the subdivision
at every physical copy. Later occurrences
of the same indices cannot create new
first emissions. The same is true of the
duplicate placements on w and w′ of
section 3. This implements the moves on
the projected calculation by actual
placements. No order or membership of
the physical constituents individually
was used by the projected calculation.
One can retain every duplicate and then
thin to the required first and union
witnesses at each selection if necessary.

Incoming marks and their copies can be
kept apart passively. They do not affect
any first placement for the calls being
copied in this interval. Pay those due
here at their actual intended steps.
For those going further up, the preceding
argument continues with the minimum of
all pieces so far. In particular, one
need not duplicate a bounded step or
make independent choices of a cut for
two users of one layout. The new ordinary
births in this interval have exactly the
same first positions as in its projected
calculation. Hence the controllers proved
in section 4 are genuine controllers on
the expanded words. The order between
any two marks of this interval is the
same there. This verifies the hypothesis
of [the first-payment theorem](payment_roots.md#2-how-many-first-payers)
on a single successful schedule.

To see the distinction between the two
uses of copying, the construction here
is a change of the schedule for coverage.
The later algorithm of that theorem takes
its **own** end reservations in this
changed schedule, including reservations
at any extra calls just made. Its proof
requires only the bound from section 4
and ordinary legal placements. It does
not run the interleaving construction
again on its additional payment trees.

## 6. Decision and limits

By section 4 the number of controllers is
bounded before any search over the unbounded
ordinary intervals. Section 5 gives a coverage
schedule for this count whenever the hypothesis
of section 1 holds. Apply the [algorithm with
finitely many first payers](payment_roots.md#3-what-the-finite-procedure-guesses).
It imposes no controller condition on its
positive answers. The bound is used to know how
many labels suffice. Its finite least closure
handles additional trees on the computed
diagrams. Thus taking a maximum over the
bounded alternatives gives a decision under
the hypothesis. A rejection for a disjunction
needs coverage of every relevant alternative.

For simultaneous local returns take zero
after rejection. After acceptance obtain a
witness by printing or by enumeration, restore
[the original list and the pure or open convention](uniform.md#1-scope-and-the-spare),
and use `Q Mᵉ` with Q requests and maximum
branch ground-head count e in its long body.
Here M ≥ 1 bounds the number of child requests
from any one parent request by the [original
moves](tokens.md). Use finite sums or maxima
as in [the counting argument](bounded_choices.md#6-decision-and-return-bound).

In particular, with a finite initial layout in
one interval it suffices that on the ordered
readers of any new shared mark all its triggers
use initial gaps. This allows arbitrary previous
uses, fresh marks at these same indices and
arbitrary new positions used for the other
indices. The [two-word family](payment_width.md#1-the-words)
has this property, since the two triggering
indices use Y and V and all new gaps have
colour δ. The bound here can grow with that
initial layout. The family also shows that
calling the same table recursively, with
the same slot paying each time, need not
suffice for a constant count.

The limit is the number of demands at one
position of a distinguished line. An entire
subtree of later placements can lie inside
one inserted block. If it supplies many
mutually incomparable debts, they cannot
be counted by the number of **immediate**
outputs there. The proof also does not
give a bound on the number of different
entry gaps supplied by earlier intervals.
The other restrictions on the term reduction
remain separate.

## 7. Checks

See [the interleaving controls](order_copies.md#5-controls)
for the combinatorial lemma. For the movement
run `python3 -B move_copies.py`. The [word
simulation](move_copies.py) uses seed 210056
and 1,000 histories of nine calls on four
words, with three copies per history. It
builds the entire insertions before applying
end cuts. These can cut through a placement.
It makes no order assumption about the
emissions on different words. At each end
call it keeps separate physical occurrences
and checks the order of the first placement
of each selected piece before even merging
repeated indices.

There were 829 placements set aside, 10,212
readings of moved direct placements and
127,605 first indices in the end copies.
At positions inside earlier emissions the
new position won 35,007 times and the old
one 59,586 times. Only the old one remained
8,253 times. The test checked 228,321
earlier comparisons to newly copied marks
and 4,000 joins with cuts on the combined
display. These tests concern positions.
They do not implement the whole decision,
check all possible intermediate stops or
formally verify the proof in Lean.
