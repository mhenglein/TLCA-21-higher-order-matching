# Several first emissions at a shared return

**Ordinary decision argument for review.** At the fixed
target `J = λg.g (λx.x)` consider the order-five search
with one common erasure before. In the [one-name
argument](centres.md) the same position can give a new
name on a mixture of passes and stops. We can allow
**a whole list** there under one finite test.

> At any one placement of an index, the lists of names
> first emitted there by the different readers extend
> to one order on their union.

Include stopping and passing readers in the same test.
There is no comparison of orders between different
placements, even of the same index. There is no
restriction on which readers stop, how often the
continuation is called, or the number of names in
a table. There is a computable sufficient bound on
simultaneous local returns under this hypothesis.

A new issue is that a name first emitted together with
the marked one on a track t can be read much **earlier**
on s. Choosing an independent position for it on t can
be wrong. Storing its required reading on s by a pointer
to an earlier block works. The pointer gives a latest
permitted occurrence. To move the actual reading
earlier we also require a witness supplying it there.
The [comparison of words with pointers](pointers.md)
proves termination. We do not infer that arbitrary
lists of pointers with equality on their targets form
a well-quasi-order.

## 1. Statement and example

Use [the conventions of the one-name proof](centres.md#1-what-is-bounded).
One atom o has order one. Arrow order is one plus
domain order or range order, whichever is higher.
Use capture-free simultaneous substitution and αβη
equality of long forms. J has order four, the unknown
has order at most five. On q ≥ 1 before requests
we want `g I` and assume the same tuple d on erasing
g to `λu.b`. On r inside requests we want p.
Use the spare b and the inside-only check and
implementation of h. Neither p nor g is available
in the answer.

The test concerns the finite [operation tables](insertion.md#3-read-an-operation-by-a-finite-table)
remaining in **ordinary intervals** after justified
reductions. On n current tracks the initial words
are common and already seen. Use a common first
reserve. Choose at most nk placements for a table
with k indices. At a placement on each track keep
only names not already emitted on that track, in
their order. A repeated index emits nothing. A stop
ends at b. For a finite sufficient test, at each
index allow independently on each track any of
its possible first-emission lists there or nothing.
Check acyclicity of the union of their precedence
relations. Alternatively enumerate joint layouts
of the first placements on all tracks. Allow arbitrary
orders and incidences, including the same index on
different placements. The proof uses compatibility
only for the concrete layouts it has to reproduce.
Boundedly many live and special steps have no test.

**Example.** Take `S = o → o`, `C = S → S → o` and
`y : S → S → C → o`. Write `K a = λx.a` for x fresh.

```text
        y f h′ c
d       c I (λx.f (h′ x))
t       c I (K (f (h′ b)))
s       c f h′
```

The two arguments f,h′ here stand for fresh names.
The probes for 12 give `f (h′ b)` on t and `f (h′ z)`
on s. The first emissions at 2 are `f h′` on t and
`h′` on s. At 21 the s order is reversed but at
**different** placements. All the indicated tests
pass. If t follows h′ through the stop at 2 while s
continues, f also needs a block before h′ on t.
Its earlier position on s is at the placement of 1,
which may be in an arbitrarily old block. This is
one of the pointers below. The orders of S,C,y
are two, three and four. Abstraction over y has
order five.

## 2. The geometric part of the proof

We give the changes to [sections 2–6 and 8 of the
one-name proof](centres.md#2-positions-and-passing-steps).
We will **replace** its finite automaton argument.

A diagram gives a list of distinct lines on each track,
one endpoint per track and a set of point types. A point
is one name with one position per reader. Its type gives
its readers, their lines, and weak orders of the numbers
within each line, with ties allowed. Different points
use disjoint numbers on each line, even across tracks.
Use rational numbers strictly between 0 and 1. A diagram
promises all finite disjoint families, simultaneously,
up to the allowed weakenings. For any fixed words of
blocks the diagrams here are finite.

Use the same passing closure P. For an operation passing
everywhere retain **one** of its output names at a time.
Use the first emitting number on each track. Also allow
minima, taking the first position of a common filling
on each track. The [simultaneous lifting proof](dense.md#why-several-points-are-available-together)
applies because each chosen output has its own disjoint
witness. For coverage of several actual outputs from
one tied position choose **distinct** subintervals there
in a compatible common order. Different numbers have
disjoint neighbourhoods. Thus every first emission
has its own inherited number, with ties exactly among
readers seeing that name at this same tied placement.
An output point in isolation has precisely the type
given by the passing rule.

### The number of changes

Trace the last positions and clip stopped tracks through
their marks with endpoint b as in [section 3](centres.md#3-the-last-positions-and-their-readers).
At a consumed mark keep the output list through the
chosen successor on that track. All earlier positions
are kept. The new positions on each tied occurrence
have the common order just described. At each centre e
write Lₑ for the nonempty set of marked tracks there,
Sₑ for all readers tied there in the clipped tuple,
and Fₑ for the other readers in Sₑ.

For each marked track its set of tied readers can only
shrink. If two marks at a centre take different successors,
the earlier reader no longer sees the later successor
there. This holds for a split and also for a list of
new names. For the latter it uses the common order on
the list. Therefore at most `n(n−1)` actions strictly
decrease some set. In a stable part, between decreases,
all Lₑ marks follow the same new name wₑ and **all**
Sₑ readers first see wₑ at that position. Consumed sets
Sₑ for different e can now overlap. If a track is in
both, the two names wₑ must be different.

### Separating the initial positions

Use [section 4](centres.md#4-separating-positions-at-the-start-of-a-stable-part).
Select the points carrying marked positions. Give each
distinct such position two consecutive half intervals,
the initial block on Sₑ and a right line Rₑ on Fₑ.
Clip Lₑ between them. On a separate copy of a selected
point we may keep any one of its centres in the lower
half with all other centres in the upper halves. Keep
also a copy with all choices upper, called a shadow.
This uses the distinct numbers of one point, never
separating tied readers. Take R to be the passing
closure on the ordinary intervals and right lines
with all these shadows. Each initial block supports
one type tied there on Sₑ with its specified positions
outside Sₑ. New blocks at e go just before Rₑ on Fₑ
and at the end on Lₑ. Thus **all** readers of a new
block line see the lines at this centre in chronological
order.

## 3. How to record one append

At a fixed centre e a word now consists of records.
One record appends several successive block lines.
Each has a nonempty set T within Sₑ of readers and
is present only on those readers. The last block in
each record has `T = Sₑ`. Earlier ones can have any
such subset. The number of blocks per record is at
most the maximum number of fresh names in a table.

The information for a block is T and a list of
**limits** on its additional positions. For each
track outside T give either no reading or the
line of a reading in the old diagram. We specify
the meaning precisely. The line gives a bound for
that particular track. We need not store a number
or an order between limits. First fix the rule
for comparing lines.

* A fixed line is compared only with itself.
* A variable line belongs to a known list in the
  order of an earlier word, or of the previous
  records in this word. A line is specified by
  the position of a record and the block number
  within it. We permit the **same block number**
  at the same or an earlier record in that list,
  provided the track reads that line. Section 7
  specifies the lists when there have been cuts.

Write `D(A)` for the calculus using the blocks of
a set A of centres, with all lines and types of R
always available. For centres in A include their
initial blocks. Close under P and this additional
rule, taking the **least** simultaneous closure.

> At a block in a record take the type of a point
> tied there on T. Require exactly the additional
> readers in the limits, on lines at or below those
> limits as above. Require a shadow in this closure.
> It has those same additional positions and a
> tied position on Rₑ on `T ∩ Fₑ`. It has no other
> positions. An empty shadow needs no premise.

The same additional positions means a single
consistent comparison with the same numbers on
these tracks. The right-line tied number of the
shadow can be required distinct from its additional
numbers on that line. This is the comparison we
use below. A shadow is one point, separate from
the new tied block point it will adjust. For
a fixed finite diagram all these comparisons are
finite. Other centres' blocks never occur as limits
at e, since the test for an append uses `D({e})`
alone. Earlier **parts** can supply variable lines.

### The append rule

Use `D({e})` with the record word so far. Select
a step and up to nk placements. Require one placement
x tied on Sₑ at the last block of the last record,
or the initial block if still empty. Its number
there is greatest in the selection. On Lₑ it is
the last placement. All scans pass except possibly
at x on Lₑ. Choose a name wₑ first emitted **there**
on every Sₑ reader. Clip the Lₑ tracks after wₑ.

Take a common order on the first emissions at
this tied number. Keep the names v through wₑ.
Make a new record with a block for each, in that
order. Its T is exactly the tracks seeing v at that
tied number, among the kept emissions. Outside T
use as limits the lines of the other first emissions
of v in this selection, recording no position if
absent. They are old lines. Another occurrence at
this very number would by definition be in T.

For **each** block require in the old `D({e})`
a shadow as above with precisely these outside
readers on the actual limit lines. Use the weak
orders of the selection for the additional positions
of that v. No simultaneous coincidence of numbers
between different shadows is required. This test
uses a selected comparison which *constructs*
the record. It does not inspect equality of the
targets of arbitrary old pointers.

### Why the conditional rule is sound

There are two different assertions here.

1. At production of a record we can have one
   permanent type per new block, tied on T with
   the indicated additional positions **on** the
   limit lines, in the specified weak orders of
   the additional positions. All such types together
   have the simultaneous promise.
2. Once these permanent types are available,
   every addition by the conditional rule in
   section 3 is an ordinary minimum using a
   permanent type and a shadow. This also works
   for shadows derived by later passing rules.

For 2, take a desired position on the block
line for the permanent type. On T this reading
wins against a shadow, since Rₑ is later on Fₑ
and the shadow is absent there on Lₑ. On the
additional readers the permanent type has the
same or a later line than requested. On equal
lines put its numbers strictly after those of
the desired shadow, keeping its own weak orders.
Use the shadow's positions. This gives exactly
the desired point, by minimum. All further
applications follow by the lifting proof for P.
Conversely a permanent type itself is enabled
by its production shadow, available from earlier
records. Thus for a word built by the test,
the conditional closure equals P on the permanent
types and base. The conditional rule will also
be defined on arbitrary words, without any
assertion that they have been built.

Prove 1 by induction on the production of records
across all centres. Assume the promise on the old
permanent types. Their passing closure includes
the append comparison. Other centres can retain
all requested positions, since their extra lines
are unselected. Request finitely many old points
and copies in the new block lines. For each new
copy reserve its production shadow in the old
closure, putting the additional numbers where
requested. Extend to the required Rₑ number
if any, avoiding all other requests. Disjointness
is possible even if a reader outside T needs a
position on Rₑ, since the extra tied number in
the shadow is distinct.

Choose the entire append comparison later than
the reserved numbers **on every old line**,
preserving its internal comparisons. The trigger
is last on Lₑ after all retained positions.
All old requests and selections are obtainable
simultaneously by the induction hypothesis and 2.
Apply the step and shorten Lₑ as specified.
No retained old position is lost. The new list
is in the prescribed common order at x. On Fₑ
it comes before Rₑ. A retained v on an additional
reader is at the old selected position, later
on its line than any of the prescribed additional
readings. Subdivide sufficiently small intervals
if several names are emitted together there.

Split each new v into the desired copies, in
their common order on T. Identify each copy
with its reserved shadow. On T the new position
wins. On the additional readers the reserved
shadow wins. Different block lines at the
trigger occur in the common order, independently
of the orders on the other lines. Names beyond
wₑ on Fₑ which are not needed for this append
can be given I. Delete all unused outputs.
This proves 1. In particular there is no appeal
to the availability of a later shadow in order
to build its own premise.

## 4. Covering a concrete stable part

Follow [the projection induction](centres.md#6-why-the-separate-words-suffice).
We give the details that change. In the region
of e place each earlier sibling of the current
mark in its block, and all its right siblings
on Rₑ on Fₑ. At a consumption put all names
through wₑ at the tied number in their new
blocks on the corresponding subsets T. Any
later ones at that number are only retained
on Fₑ and go first on Rₑ after the new mark.
Subsequent descendants keep the regions of
their actual first placements. The common order
at a tied number makes all these subdivisions
consistent even on just a subset of readers.

For every `J ⊆ A` show the following projection
is available in `D(A)`.

* A centre outside A loses its whole region on
  Lₑ and moves the entire region in order to Rₑ
  on Fₑ.
* A centre in A keeps all the earlier blocks and
  positions and uses Rₑ for the later ones. Keep
  the current mark visible exactly for e in J.
  Hiding the mark drops just that last occurrence
  on Lₑ and puts it first on Rₑ on Fₑ.
* Keep the remaining ordinary positions. Use
  one point for each name with a visible reading.

These are prefix choices on each track. A whole
region is final on its Lₑ tracks and a track is
marked just once. Its other regions lie earlier.
A track belonging to Fₑ keeps the whole e region
in order, even if clipped at a later centre.

Initial positions and splits use the proof of
[section 6](centres.md#6-why-the-separate-words-suffice).
For a split, take a different old projection if
necessary for each child. On each retained centre
earlier children need the shown position, later
children need the hidden choice. A tied group of
marked readers always chooses one common child.
Other surviving siblings and unmarked points stay
in their assigned lines. Disjoint weak orders of
the children are obtained by subdivision.

At a step let E be all consumed centres. Hide
them all, leaving the other choices fixed. Read
the old projected selection. It passes everywhere.
This gives, for **each** new name v, a point zᵥ
in the old `D(A)` where nonempty. Use P separately
for each one. In particular if no mark moves,
these points suffice. In applying P several
outputs from the same number have their ordered
subintervals as in section 2.

Now retain just e in E with its mark shown,
using `D({e})`. The actual selected occurrences
through the mark still give the desired step at
e. A track in Sₑ can be in Lⱼ for a different
consumed centre j. Its omitted positions at j
are then **later**, so its first emissions at e
are unchanged. All stops in this projection are
at the end of Lₑ. The selected mark is greatest
in its last block, since every later sibling is
on Rₑ or was clipped. This gives the append
comparison of section 3. For every new v through
wₑ in this list, hide e as well **while retaining
its earlier blocks**, in `D({e})`. The old selection
now passes. The first emissions off T stay at
the same lines and positions. On Lₑ a first
emission at x is lost, on Fₑ it moves to the
front of Rₑ. A number there from a different
placement is distinct. This gives precisely the
required production shadow. Thus each separate
append is possible.

### Restore one name across all blocks

Fix `J ⊆ A` again. For each v take the minimum of

* zᵥ, where nonempty, and
* its permanent point from each newly required
  block in the projection. These are the blocks
  for emissions strictly before the chosen wₑ
  at e in A, and the last block for e in J,
  in each case only when its name is v.

Here and throughout, take this minimum only if
there is a contributor. For a fixed v the tied
sets T of these blocks are pairwise disjoint.
Indeed v first appears only once on a track.
There is no such requirement between **different**
names.

On these sets T the block position is the intended
one. The hidden reading in zᵥ is absent on Lₑ
and later on Fₑ. Every other contributing label
has either this same right reading or none there.
On any remaining reader the desired position comes
from zᵥ. A label built with the other centres
suppressed can omit a coordinate in a suppressed
Lⱼ region. On Fⱼ it can move an earlier block
coordinate to Rⱼ. Otherwise it uses the same
line as zᵥ. There is no additional reader where
zᵥ is absent outside the required block sets.
These statements follow by applying the projection
rules to **the one first emission of v** on that
reader. Within equal lines choose the auxiliary
label positions later than zᵥ, preserving all
their own orders. This is possible also for
labels pointing to earlier blocks of their own
centre. The minimum has the required type.

Assign all actual positions disjoint numbers
using the concrete subdivisions. The individual
types just proved available therefore give a
simultaneous family. This proves the projection
induction and coverage with all centres visible.

## 5. Handling a change of readers

A split still needs just prefix cuts. At a step
with a strict decrease use the [separate selections
of section 8](centres.md#8-a-change-of-readers) with
the following list version.

Guess the comparison of the at most nk placements
including all consumed marks. Designate the old
centres e by their distinct numbers, giving Sₑ and
Lₑ as usual. On Lₑ that position is last among
the placements. Take the first-emission list there
through a chosen successor for **each** of its
marked tracks. All other tracks pass. At a
designated number take every name v first emitted
there on a reader after these clips and let Tₑ,ᵥ
be its nonempty set of such readers. Use the common
order for different names there. Each marked track
now sees the tied set Tₑ,ᵥ of its chosen successor.
Check for a strict decrease for some track. There
is no requirement that all Lₑ marks follow one name
on a change.

As in that proof split off neighbourhoods of
the distinguished numbers only. Clip Lₑ between
the lower and upper halves. Use the base R with
shadows of the selected points at their upper
choices, keeping also the ordinary selected points
with no distinguished number. All selected points
in this paragraph have their given comparison.
With all centres hidden the selection passes and
gives one point zᵥ in R for each name v with
a reading there.

For each e use a separate selection showing only
its own tied position, with the other ones hidden.
On Fₑ moving that position between the halves
cannot cross another selected position. On Lₑ
this adds the last event and the specified list
through the chosen successor. For every name v
emitted in these lists at e, including those seen
only on continuing readers there, put a block
line on Tₑ,ᵥ with the type tied there and with the
outside coordinates of zᵥ. Insert the lines in
their common order at e, before the right line
on Fₑ. Keep R and close under minimum.

This is sound. Prepare all separate selections
together and reserve a separate copy of zᵥ for
each requested block point, prescribing the
required outside coordinates. Its additional
number on Rₑ, if needed on `Tₑ,ᵥ ∩ Fₑ`, is not
tied to any of those outside numbers. Choose the
selection numbers later in their respective lines
than the reserved positions. There is one activation
per e. Its cut on Lₑ occurs after the retained base
positions. Other activations need no selected position
there in that neighbourhood, since their choices
there are upper and hidden. In particular on Lₑ
they see only the earlier ordinary portion. A
position generated for an earlier centre on such
a track lies strictly before this cut. Thus all
requested copies survive. Split the block names
and identify with the reserved copies of zᵥ as
in section 3. They give the requested outside
readings, while the newly ordered blocks win on
their designated readers.

For coverage, old survivors avoid the finitely
many neighbourhoods and keep their orders. For
each v take zᵥ and each of the v block points and
identify them with the block positions winning.
The sets Tₑ,ᵥ for a fixed v are disjoint across e.
All other readings retain their precise comparisons
as in section 4. The different indicated block
lines keep the exact ties of the new marked
positions. In particular this operation does not
reset a reader count by tying together all readers
of a newly created name.

## 6. Why the infinite state still has a finite calculation

It remains to justify a decision with no bound
on the record words. In particular the **old**
lines referred to by an append might come from
another, already completed, unbounded word.
We cannot replace all references to those lines
by equality to a pointer target.

We use [the positive tests on pointer words](pointers.md#2-effective-positive-tests).
Here is the representation. First guess the bounded
choices of intervals, exceptional steps and changes,
with their track sets. In each stable part use one
slot for the appended records of each centre. These
slots are in any fixed order. The initial blocks
do not consume records. Each centre's append
conditions depend on the earlier parts and its own
records only. All slots together form one word in
chronological order of construction.

All remaining line data have a **finite description
with positions as variables**. We give details to
check that only the permitted tests occur. Positions
of the history word are distinct from the rational
numbers within a diagram line.

## 7. Lines and cuts with earlier words present

In each track list keep two kinds of entries.

1. A fixed line, one of finitely many identities
   in the current finite choices. Such a line may
   stand for a particular line whose record position
   has been marked permanently at an earlier boundary.
2. A segment of an earlier slot, in increasing
   record order between fixed marks or ends.
   Read the blocks of a record in block-number
   order, omitting those not on the track.
   The segment can be empty. All its variable lines
   are identified by slot, record position and block
   number, even across tracks.

One coordinate is thus either fixed, or specified
by a slot, a segment, a position variable in that
segment and a block number. Membership of a variable
line in the track is a check on the finite record
colour. Equality and order of lines reduce to finite
choices and position comparisons. Within each line,
including a variable line, use finite weak orders
for any selected numbers. A whole point type or
a comparison of any fixed number of points uses
only boundedly many variables. If an inference
does not need a variable afterwards, forget it.

Here is a precise convention for the segments.
Keep a common subdivision on all tracks for each
slot. On a given track a particular segment is
either absent, or retains all its original blocks
read by that track in that segment. A later cut
can shorten such a segment. In that case mark the
record at which the cut is made and make **all**
its boundedly many block lines fixed. Treat the
parts on either side as new segments, on all
tracks. Remember the previous subdivisions for
the uses of earlier rules.

### Finite changes of lists

The descriptions hold at entry. Appending at e
adds just the new slot, with the indicated segment
in the same orientation on all Sₑ tracks. To take
an initial or split cut, to separate centres for a
stable part or a change, or to perform a bounded
individual step, choose the bounded number of
coordinates used by its comparison. Mark the record
of every variable line used, **including** lines
supporting selected nondistinguished coordinates.
Remember their records' letters, without requiring
anything of their pointer fields. Mark coincidences
by placing the marks together. The requested
comparisons are all between fixed lines after this
choice. Carry out the constructions of sections 2
and 5 or the [individual step construction](dense.md#7-bounded-individual-steps-between-intervals)
on these lines. Open subintervals of the split lines
and the newly introduced lines are fixed. Unmarked
segments are kept or omitted in each track as needed.
Tracks can likewise be projected out or put back
with fixed new positions.

A cut in a gap can use an interior number in a
line, leaving just unused room. At entry to an
ordinary interval the common front line is provided.
For a split one can put a cut just after the chosen
copy in its own line. An empty prefix or the full
list with changed endpoint uses no position if
needed. Thus no test for two consecutive occupied
positions or for emptiness of a variable segment
is used.

Every operation described here inserts a bounded
number of new fixed identities and marks, or one
new slot. The bounds grow by a finite recurrence
over the already bounded list of parts. For example
there are at most nk selected points with at most
n coordinates each at a step, or n selected points
carrying marks at initial separation. The per-record
number of new block lines is bounded by the table
size. Individual cuts use at most one additional
position per track. All finite choices of shape,
marks, colours on the marks, relative orders and
endpoint data can therefore be enumerated before
the calculation. Consistency of a choice with
an actual word is checked by the corresponding
positive tests at the boundary. Nothing is decided
from the failure to find an ordered pair of points
in a trial word.

### How limits are encoded

For each additional reader of a new block the
colour stores either the fixed limit line or the
slot, segment and block number of the limit.
In the latter case include one pointer to the
earlier record of the limit, in this or an
earlier slot. At production use the **actual**
old record position in the comparison. To apply
the conditional rule later ask that the requested
line be in the recorded segment, with that
block number, and that its position be **at most**
the field. This is precisely (1) of the comparison
lemma. In its original setting a segment is in
one increasing order on every track which reads
it. Thus, on every generated word, the point
requested this way occurs on an earlier or
equal line on its track. On a fixed line retain
equality using only finite data.

When a later boundary marks more records,
keep the interpretation of the earlier conditional
rule on the **old** lists. The new point relation
is computed by restriction of those earlier types.
For example if a limit pointed into an interval
later discarded, a previously admitted point
with an earlier occurrence can still survive.
There is no need to test where the old pointer
now lands, or to divide an earlier rule according
to its hidden pointer targets.

## 8. All predicates used are positive

For each required stage or partial word use a
predicate for possession of one point. Give its
support, the coordinate choices of section 7
and the weak orders of its numbers as parameters.
These are a finite choice of flags and a bounded
tuple of marked positions, allowing coincidence
of position variables with different block numbers.
Work over **all** words of the prescribed slots.
The interpretation need only be sound as a
construction on the words actually generated.
The following rules define the predicates on the
larger domain.

* For a restriction of an earlier diagram choose
  a point of its predicate and guess the comparisons
  of its numbers with the fixed cuts on each line.
  Include all hidden coordinates. The old and new
  coordinate descriptors on uncut segments agree
  on the same record positions. On a line made
  fixed at a boundary this is a comparison to a
  permanent mark. Guess the visible coordinates,
  including any needed ties. The tests are finite
  orders and equalities, followed by forgetting
  the hidden variables. Start types and separately
  selected shadow or block types at a boundary
  use its bounded comparison.
* For P choose the bounded number of premise
  points, guess their joint line and number orders,
  require disjointness, and read the chosen table
  or minima. For a given type and a given order
  of lines, disjointness is checked on the finite
  order of numbers. The result inherits its
  coordinate descriptors from the premise points.
  All premises are positive, with exact order
  tests only on marked positions and finite data.
* The conditional rule selects one position of
  a record in the current slot and a block in
  that record. Its data tests are finite, or
  comparisons of a marked position against a
  pointer as specified in section 7. It has only
  a positive shadow premise, or no premise for
  an empty shadow. Use the least closure together
  with P. Binary minima suffice. This description
  does not include unconditional permanent types
  at arbitrary record positions. They were used
  in the **soundness proof** and are enabled on
  produced words by the shadow test.
* Choosing placements at an append is a bounded
  comparison of these points. Require x at the
  end-marked record's final block, or on the
  initial block with empty slot. The greatest
  number test, all scans, the list order and
  the required production shadows are comparisons
  among a bounded selection. Any pointers to
  record positions in the new letter are assigned
  from the chosen positions. This is exactly the
  [append transition](pointers.md#3-generating-a-slot-by-appending).
  It does not require any universal test on
  unselected positions.
* The same finite comparisons suffice for each
  individual operation, including a change with
  several first emissions. For the final filling
  choose at most r points, one first constant
  per track that has one. Try the finite unary
  library and check the induced orders and
  endpoints. Only the selected points are used.

These are the finite conjunctions, unions,
existential projections and least closures of
[section 2 of the lemma](pointers.md#2-effective-positive-tests).
Testing the actual reader set of a point or the
absence of a reading **in a selected finite type**
is a colour choice. It never negates a predicate
of availability. An old predicate needed on a
longer list of slots can simply ignore the later
slots. Its generators use the earlier slots only.
New marks can be added in those slots even for
a comparison at a much later stage. Temporary
end flags are used when generating a slot, not
as hidden tests on previous slots.

First compute these predicates in the order
of the bounded parts. They apply to the whole
current slot, of arbitrary length, or to the
empty slot. No condition on the correctness of
a history is included as a premise of a
predicate. Then start with the terminal test,
use [the backwards calculation](pointers.md#4-composition)
on the last slot, eliminate its boundary choices
and continue to the initial diagram. This is
finite by the pointer lemma. An accepting sequence
uses the actual append rule at every letter, so
the promises of sections 3 and 5 all hold by
induction. Conversely the concrete decomposition
of sections 2–5 makes choices passing every
forward condition. Thus the use of a larger
domain for the upward predicates changes neither
answer.

## 9. Matching and the return bound

Apply this calculation to each [finite start](source.md).
Use the [bounded numbers of exceptional steps](dense.md#prepare-the-empty-probes)
and start the reader count anew on each ordinary interval.
On zero tracks there is no interval calculation. The
foregoing algorithm decides existence of a successful
choice of the stated search. For a positive instance
print one witness from the lifting proofs or by fair
enumeration of finite insertions after the decision.
Expand the implementations of the ground and unary
operations. Restore the actual supplies, use
[the closing and pure inhabitation checks](source.md#bound-in-the-original-rules),
and take the ground head depth D of this long normal
answer. With M ≥ 1 bounding the tests a row can
send to one child in [the original rules](tokens.md#2-a-smaller-kind-of-move),
the answer

```text
(q+r) M^D   on success,     0 on failure
```

is a computable sufficient bound. The justification
is the row multiplication on descending the printed
answer. The algorithm does not need to know D to
decide failure. Use [finite preparation for nesting](rows.md#3-removing-nesting-from-the-input)
where all needed alternatives are covered.

In particular the [case of several unary side
arguments](shadows.md#8-input-family-and-return-bound)
can now use the single test at the start of this
note. The erased before body of a transmitting y
uses a continuation c with a word of side arguments
at each slot. For a path into c instantiate each
side argument that transmits before by a fresh
name. Replace the constant ones and any slots
using them by the indicated constants as in the
linked proof. Check the resulting tables. Keep
the full finite source enumeration. There is
no assumption that the inside use of c is linear.
The example of section 1 meets the test, also
with either or both side arguments replaced by
the constants. The one-name result is the special
case where all lists are empty or use just the
same one name.

## 10. Small checks and what remains open

Run [lists.py](lists.py) and [pointers.py](pointers.py)
with `python3 -B`. The second program checks the word
algorithms as described [here](pointers.md#5-checks-and-limits).

For the example in section 1 use a source e taking
one unary argument a, giving `g a` before and `a b`
inside. Take n calls, numbered from the source outward,
with respective first arguments f₁ through fₙ.
The second argument of call i is the mark to be
expanded next. The initial mark is a. At block
j with `0 ≤ j < n` a later call i can put its
slot 1 before slot 2 of call j+1. Do this once
per i, at a chosen `j < i`. In the outside call
use one final h′ as the last mark. On t this
produces the f's in call order followed by h′.
On s it reads them by the chosen earlier blocks,
in index order within each, followed by h′.

To move one s reading earlier, use a separate call
at that stage with first argument the same fᵢ and
second argument I. Put its first slot at the earlier
block and do not use its second slot. This gives
the extra reading on s only. Place these early
copies first in their blocks. The program checks
235 open terms for lengths through four with
169 strict adjustments. It checks 15 probes,
198 closed rows in two evaluators and 66 packed
equations at J. Adding a **later** copy fails to
postpone the existing first reading, also checked
on three calls.

The finite list check uses two marked positions
and three tracks, both positions initially read
on all three. It tries 49,152 assignments of
first readings with prescribed compatible orders,
including repeated clipped layouts. In 192 cases
the reader sets stay fixed. It checks the separate
choices against the full comparison, including
the subsets shown or hidden in the stable cases.
It checks positions at the chosen sites and their
right alternatives. It does not implement the
whole saturation or verify the proof in Lean.

The test at one placement is substantive. If
two readers of a tied trigger both emit u,v
but in opposite orders, one subdivision cannot
represent both. Trying the two emissions separately
would assert neither required order for a single
joint construction. Conflicting lists and different
erased before inputs are open in this argument.
The scope is a sufficient bound for the stated
lists, without a general decision at J.
