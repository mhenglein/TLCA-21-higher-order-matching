# A finite diagram can supply the entry gaps

**Ordering lemma for passing intervals.** In
[the bound with arbitrary readings](many_readings.md)
we can replace a bound on the number of entry gaps
by a finite diagram from which we may draw them.
Its promise must allow the whole finite family
of points **together**. The [next argument](successive.md)
checks how to use this with earlier payments in
the order-five problem at J.

The two-word [lower bound](payment_width.md) depends
on the initial layout. An arbitrary finite list
of positions with no freedom to make copies need
not have a small description of the kind used here.
The number of gaps in a display of a fixed diagram
can nevertheless be unbounded.

## 1. The input promise

Use the [passing word conventions](copy_regions.md#1-input-in-regions)
with the following additional input. Each of n
tracks has a finite ordered list of distinct
top slots of a [finite diagram with bounded
nesting](faces.md#2-ordered-positions-with-bounded-nesting).
Recall the properties used here.

* A slot supplies ordered keys with each of its
  allowed colours dense in the order. A bare key
  gives a single position. At a nonbare key a
  colour supplies its prescribed child slots on
  subsets of the readers, in a specified order
  on each reader. There is no repetition of a
  child on one reader. The same child can
  occur on different readers. There is an
  effective height bound, with height one
  allowing only bare keys.
* A point is one input gap. It uses at most one
  position per track and carries its membership
  and cost data. Its type fixes its paths and
  colours, and the weak orders, including ties,
  of its keys in each shared slot. All prescribed
  point types and their incidence restrictions
  are finite data.
* Any finite family of allowed points, disjoint
  at the bare positions, can be realized. Two
  different points cannot share a bare position
  even on different readers. At a nonbare key
  its children may be used by as many points
  as desired. Earlier hidden coordinates do
  not have to be chosen again independently.
  This is the [joint promise and extension
  property](runs.md#1-finite-descriptions-with-dense-sets-of-keys).
  A point can also stand for a common filling
  with its first position per track.

Take a finite display in this diagram and a
concrete history of passing calls on the display.
A specified group X of births has k marked
coordinates per member, all present on its k
specified tracks. Further coordinates are
allowed. As in [the central claim](many_readings.md#1-setting-and-claim),
we want a lift with boundedly many original
identities covering all current occurrences of
members of X on those k tracks. The lift can
expand the input to **another finite demand
in the same diagram**. It can include first
positions for any prescribed finite list of
unused output pieces and all old marks. The
number of representatives may depend on the
diagram, k and the operation bounds. It must
not depend on the size of the given display.

## 2. Which copies can be requested?

Initially take one region per top slot.
Expanding the input in the sense of
[whole copies per region](copy_regions.md#1-input-in-regions)
is allowed. On each slot put the top keys
of the copies in the indicated block order,
choosing disjoint keys with the old colours.
Use one key for each old nonbare key within
that copy and retain the orders inside.
Readers of this slot have the **same**
copy order. Paths and comparisons within
one point are unchanged, so the new input
is a valid demand.

A region can also be an open interval of
keys of one slot. The following refinement
of such a region will be used. Fix a key c
that occurs in a point of the current display.
Separate the intervals of keys on its two
sides. Use the following parts between them.

1. At a nonbare c use one region per child.
   Keep c itself fixed for all copies and
   readers. In each child choose the keys
   of the copies with their old internal
   orders and colours and the chosen order
   of whole copies for that child.
2. At a bare c there is only one point p
   using it. Use one middle region containing
   just its readings at c. Put different
   copies of p at distinct fresh bare keys
   of this colour in their common order on
   those readers. Keep these keys between
   the two side lists.

Expansions in the refined regions are
again legitimate demands. To check this,
take one point and any two of its readings.
If the two use different sides, or a
side and the middle, the order at this
slot is fixed by the parts. A tie at
a nonbare middle key remains a tie,
even when the readings are in different
children. At a bare key the readings
using it still take one common key within
each copy. Inside one part use the original
comparison of the copied point. Outside
the refined region no key across its
boundary has been moved through another
part. For disjointness use fresh bare
positions, including when old nonbare
keys are kept. Only finitely many choices
are required each time.

In organizing several refinements keep
the nonbare keys on the path to the
current region fixed, with the two side
intervals and all siblings separate.
After a lift the expansion can be
viewed in the **coarser** diagram again.
The old order of occurrences between
different lifted copies need not be the
order of copies of a whole original slot.
We only require an allowed finite display
in that slot, with each new point in the
same coarser regions on its readers.
The comparison test is within each point.
There is no mandatory coincidence across
different points at a nonbare key. A
new use of section 2 can therefore
expand the current display again in
the coarser regions.

A middle region made from a bare key
has exactly the central form needed
in [the passing estimate](many_readings.md#2-a-cut-that-survives-a-lift).
Its input copies have one common order,
the same label, and the same additional
region per other reading. A placement
can be subdivided further without
requesting a new point with a different
type. One may also put copies on fresh
keys preserving the order. Keeping an
old bare key frozen as an indivisible
site shared by *different* points would
not give this conclusion.

## 3. Descent by height and dimension

Start with rows all of whose k readings
lie in one current region, an interval
of a slot of height at most d. The
readings of each mark arise inside
insertions at input positions. Trace
each reading to the top key of this
slot used by its input position.
The region of a new reading is always
inherited from the first placement
on that track. It can differ on other
tracks. A group with one coordinate
uses just the earliest occurrence.
An empty group costs zero.

For k ≥ 2, among the last keys of the
rows choose the least one c. An
attaining row precedes every row
entirely to the right. No row is
entirely to the left. Refine at c
as in section 2, with two side
regions and at most a bounded number
of middle regions.

Classify the remaining rows by the
region of each reading. Region
membership is preserved by all lifts
used at this stage.

* If all readings are in one middle
  region from a nonbare key, apply
  the claim at smaller height there.
  For a bare middle use the central
  estimate. Apply these calls independently
  to the original display at this stage.
  If there are several nonbare children,
  a useful detail is needed to combine
  their answers, given below.
* If several regions are used, for
  each region solve the projection
  to the coordinates using it. Use
  the smaller dimension. The chosen
  representatives belong to this
  class. Give each projected answer
  priority on its own region, as
  below.

### Combining answers

Refinement can make an answer which
requires an arbitrary **finite demand**
within a region, rather than just
whole copies there. To combine several
answers, place their demands separately
within each of the current regions,
one whole answer after another. Use
the same order of answers throughout
each region. To see this is possible,
assign the finitely many keys in
that region used by each answer to
separate consecutive portions,
retaining all its internal colours,
orders and ties. The fixed keys
above the region stay fixed. The
argument of section 2 applies with
these different finite lists in
place of identical blocks. In a bare
middle region use separate runs of
fresh keys of the right colour.
The input points for the answers
are disjoint. Every position of each
answer retains its order on each
word. Thus we can run all the answers
on their respective points and have
a lift of the old calculation.

For the single-region tasks place
each answer first in its own region.
Every additional occurrence of a row
from that group in another answer
comes later on every relevant reader.
A representative for an occurrence
in the first answer suffices.

For one class of rows using different
regions, take for each region the
lift solving just its projection.
In the combined calculation consider
a row of the answer given priority on
region i. Use its representative on
the coordinates in i. On every other
region j this same identity occurs
in the answer leading on j. It is
strictly earlier there. This proves
coverage at the sum of the projected
costs.

Handle the classes using several
regions successively **after** combining
the single-region answers. At each
use take all current occurrences of
the class. The input is still valid
within the current regions. Previous
coverage persists on taking firsts.
In particular the attaining identity
covers the wholly right rows. This
proves the descent. For a group using
different top slots at entry, apply
the same argument without the first
refinement. It gives the claim of
section 1.

## 4. A count

Here is a direct computable estimate.
Fix n ≥ 1 and an initial number z ≥ 1
bounding the number of top slots.
Let H be a bound for all heights
and let a ≥ 1 bound the number of
child slots of a key. Let B(k,r) be
the [central estimate](many_readings.md#6-an-effective-recurrence)
on these tracks and labels with at
most r initial regions per word.

To avoid an implicit recursion through
a region count, let U(k,d,r) bound
a one-region task on a slot of height
at most d, with at most r regions
at the start of this call. The other
regions can have height up to H.
Use the following expressions.

```text
U(1,d,r) = 1
U(k,0,r) = B(k,r)                           k ≥ 2
s = r+a+2
V = max( {1} ∪ { U(j,H,s), B(j,s) : 1 ≤ j < k } )
U(k,d,r) = 1 + a max(B(k,s), U(k,d−1,s))
             + (a+2)^k k V                  k ≥ 2, d ≥ 1 .
```

Here height zero is just a numerical
base. A lower-dimensional call in a
side region can still have full height H.
The recursion first decreases k, or
keeps it and decreases d. Each
refinement adds at most a+2 regions.
As the bounds can be enlarged by
finite maxima over lower parameters,
use them also for smaller numbers
of regions or tracks. With several
top slots one may take

```text
z^k k max { U(j,H,z), B(j,z) : 1 ≤ j ≤ k } .
```

Take one for an invisible nonempty
group. The estimates are intentionally
loose. The number of prior points of
an outside region is not among the
parameters.

## 5. Words with several pieces

Use [one track per piece](promote.md#5-keeping-several-pieces-in-a-word).
The same slot can occur in different
pieces of one word. It still occurs
at most once per track. A gap can be
read in several pieces, with at most
one position per piece. In a passing
history all first placements and
first emissions are tested on the
**whole** word. Keep the selected
order on each piece, including any
placement which does not emit there.
An earlier reading in the concatenation
remains earlier. The lifts in the central
estimate and here preserve these
individual orders within each copy,
so they preserve the actual profiles
and the pieces of their new emissions.
They never require a different result
from a repeated placement in another
piece of the same word. A new mark
of an ordinary call has only its
first emission on that word.

For the estimate distinguish the
pieces of the readings in each
group. The finite number of possible
refinements can be included in the
bound. A witness earlier on a
particular piece is also early enough
in the whole word.

Additional saved tracks and copies
of prefixes can be included in n.
A saved track has no new emissions.
For an incoming label acquiring no
new marks, its prefix through a
passing interval follows the same
scan through the old prefix. It
has the real first lists up to its
end. Thus it is just another collection
of pieces, with a possible earlier
end and the corresponding emissions.
The entries must satisfy the prefix
property jointly. Here this is a
condition on the input diagram, as
explained in [the application](successive.md).
One may retain the order of old
auxiliary tracks without using it
for a set test. New set and bit
data are always assigned by the
real placement rules.

This application uses more than
an abstract bound on the length of
some description. In particular
nothing here justifies freely
permuting copies of a diagram
subject to arbitrary other tests.
We need the joint finite-demand
promise before those tests and the
preservation of all their required
orders afterwards.

## 6. Checks

Run `python3 -B diagram_readings.py`.
The [control](diagram_readings.py) uses
seed 210064. It makes 750 finite
layouts on four to nine tracks with
paths of height one to four and up to
six copies. It follows one chosen
path per layout. Other positions can
leave the path through a sibling or a
side interval. Sibling orders can be
opposite on different tracks.

For 180,860 copied readings the program
checks disjointness at the bare positions,
the old orders per copy, projection by
first occurrences and 352,864 within-point
comparisons. These include 107,208 bare
ties and 83,057 comparisons continuing
below a nonbare tie. The categories
overlap. The tests concern orders and
do not implement the full induction.
