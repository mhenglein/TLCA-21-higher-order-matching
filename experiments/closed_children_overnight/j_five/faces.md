# Opposite orders between passing readers

**Ordinary argument for review.** We give a finite closure
for a family of passing steps in the [insertion search](insertion.md).
It allows first emissions at one placement in the orders
`a k b` and `b k a`, even when a third reader uses a and b
elsewhere. It also permits a three-way cycle `ab, bc, ca`.
The earlier [common-order test](loops.md#1-scope-and-preliminary-reductions)
rejects both. The [restoration proof](restore.md) extends
this construction to arbitrary passing comparisons.

The main construction is local. It treats a portion of a word
which all the steps leave open for more readings. Section 7
gives the resulting return bound when every ordinary step passes.
We keep the separate [stopping construction](loops.md) distinct
here. The combination needs a check of how its hidden and
visible positions interact.

## 1. The test

As in [the reverse search](insertion.md#1-input-and-meaning-of-a-state)
use one atom of order one, arrow order
`max(1+domain order, range order)`, αβη conversion and
capture-free substitutions. At `J = λg.g (λx.x)` of order
four the unknown has order at most five. The q ≥ 1 before
requests for `g I` have the same long tuple d on erasing
g to `λu.b`. The r inside requests are for the pin p. Use
the spare b, the inside-only test and the auxiliary h
implemented there. Neither g nor p is a free name in the
answer.

Fix n tracked words with endpoints in an ordinary interval.
Use the [preparation of the empty probes](dense.md#prepare-the-empty-probes).
Allow an old name to be copied adjacently in the same order
on all its readers, or deleted. Giving several names a common
filling takes their first position on each track. Use only
first occurrences. Consider steps passing on all n tracks.
The table has k indices, at most nk selected old copies as
placements and a bounded number of new names. Scan the
indices as in [the probe calculation](insertion.md#3-read-an-operation-by-a-finite-table).
The initial names of the common empty probe are already
accounted for by a first reserve. Only the other names are
considered below.

One placement of one index can have several **sites**.
Each site ties a nonempty subset S of its readers at one
position. For a site x use the lists of names first
emitted at x, one list for each reader of x. First emissions
of a name on other tracks may be at different sites.
Include empty lists. Use these tests on all passing
layouts with all partitions into sites. This is a finite
test of orders and incidences.

1. If the lists extend to one order, accept this site.
2. Call a name **free here** if every reader of x first
   sees it at x and no other track sees it anywhere in
   the step. If two such names occur in opposite orders
   on two readers, accept.
3. Otherwise the free names occur in a common order
   `u₁,...,uₘ`. On each list remove them but keep the
   m+1 gaps they delimit, including the first and last.
   For each j from 0 to m consider just the lists in
   gap j. Require that **no name occurs in that gap
   on every reader of x**. When m = 0 this says that
   every emitted name at x misses a reader there.

For `a k b, b k a` with a,b also on a third track and k
absent there, k is free here. Gap 0 has a on the first
reader and b on the second. Gap 1 has the reverse.
The third test passes. On `ab, ba` with both names
also seen elsewhere there is no free name. The third
test fails. It would be unsound simply to use either
name as if it had no other readings.

The test concerns a **single site**. A fresh name may
have any number of other first emissions, subject to
the table. There is no condition on the order between
different placements or on the number of uses of a
bound variable in the witness.

## 2. Ordered positions with bounded nesting

Start with [a finite diagram](runs.md#1-finite-descriptions-with-dense-sets-of-keys).
It promises any finite disjoint family of its point
types at the stated positions. A point represents one
name with one reading per track in its support. Each
actual line has a dense order of numbers in (0,1).
A common key set can give a group of lines with fixed
orders per reader at each key. Its keys increase on
all its readers and each of finitely many colours
occurs densely. The order **within** a key may
depend on the reader. We allow iterating this
construction finitely often, with independent copies
below different keys. Here are precise conventions.

* A slot has fixed readers and a dense key set. At
  each key a colour specifies distinct child slots,
  each on a subset of the readers, and their order on
  each reader. A key can instead be **bare**, giving
  a single position shared by its readers. A terminal
  line of the original diagram is a slot with only
  bare keys. Call these the root slots for our new
  construction. The higher levels in the input
  diagram remain fixed.
* New colours will be added at the root slots and
  below them. New child slots always allow bare keys.
  Positions are always at bare keys. On a track use
  the order of keys, then the specified list at a
  key, recursively. Different points never use the
  same bare position, even on different tracks.
  They may use the very same nonbare key.
* A bounded comparison records all paths to the
  positions, including the colours on them. At
  each shared slot instance give weak orders of all
  its keys. At different instances no numerical
  comparison is made. These are finite data at
  bounded height with finite choices of colours.
  Extend a subcomparison by assigning keys from
  the top down. At a fixed key all its prescribed
  children are present. In open intervals use
  fresh keys of the required colours. In particular
  an invisible witness position can avoid any
  other finite set unless tied to a specified
  position of its own proof.

A useful partition is obtained by holding one path
down to a slot. At every key along the path separate
the open intervals of keys to its left and right,
and each of the other children of that key. Keep
the other top-level entries separately. Call these
the **outside regions** of this slot. They are
disjoint on each track. Make the same partition
down to a specified bare key x of the slot itself,
now including the two open intervals on its own
line. Every other reading lies in a unique such
region. A finite group of readings in any one
region can be moved together past all prescribed
keys there, keeping all comparisons within it.
Indeed move its top keys into a final open interval,
then retain their subcomparisons. This works
simultaneously on all its readers. There is no
need to move between different children at a
fixed key.

## 3. Colours and inferences

First allow the original point types at bare root
positions. Use the following least closure. Admit
keys by **colour** at a given kind of slot, meaning
the whole path of colours and child identifiers
down to it. Any admitted colour can be used at any
number of keys of that slot. A bare key is always
available. Its presence alone does not grant a point.

Use the ordinary point rules P from [the diagram
lemma](runs.md#operations-on-these-descriptions).
Take the minimum of disjoint points or choose
disjoint placements of a passing step and retain
one new name at the old positions where it was
first emitted. One output alone has no ordering
conflict at a site.

### Producing a key

Use any such passing selection. Focus on one bare
site x and let S be its tied readers in that selection.
The slot at x can have more readers than S.

* At a root slot make a colour with one child per
  name first emitted at x, on exactly the readers
  seeing it there, in the indicated orders. This
  is also allowed at a generated slot when every
  name at x misses a reader **of the slot**. Call
  this an ordinary block.
* At a generated slot with S equal to all its
  readers, two free names in opposing orders can
  instead make a **split**. Give the key two
  children. Put a reader in the child for whichever
  of the two names comes first on it. Both reader
  sets are proper and disjoint.
* At a generated slot with S equal to all its
  readers, in case 3 of the test make a separate
  colour for each nonempty gap j. It has one child
  per name occurring in that gap, with the actual
  orders and exactly those readers. Call this
  the block for gap j.

Record in an ordinary block or gap colour the
finite data of the lists, the reader sets and,
for each name at x, the **outside region at x**
of every additional first reading. Include the
gap number if applicable. In a split keep the
two groups. Keep the distinction between these
kinds of colours. We need not record earlier keys
in a colour. Empty blocks need no key.

After the root every newly generated child has
**strictly fewer readers** than its parent slot.
Hence there are at most n levels of new nonbare
keys along a path. The palettes are bounded
effectively from top to bottom. At each level
the description of the outside regions uses only
the finite path above and the original diagram.

### Using the keys

Here a later bare key always means later within
the very same slot. Require an available point
called the shadow in each of the following rules.

1. For a name v in an ordinary block take a point
   tied on its child at a bare position. Give it
   the prescribed additional readings in their
   outside regions. Require the point with those
   same additional readings and the tie moved to
   a later bare key of the parent slot.
2. For a name v occurring in one or more gaps of
   the same list data choose the corresponding
   gap colours at distinct keys, in increasing
   gap order. Use the child for v at each of
   these keys. On it take one bare tie on all
   its readers. The selected groups partition
   the readers seeing v at x. Give the point its
   additional readings in the prescribed regions
   relative to **each** selected key. Require
   the point with these additional readings
   and one tie on all the groups together at
   a bare key after the last selected key.
3. At a split take a point with one bare tie in
   each of the two children. Give it the outside
   readings of any available point tied on all
   of S at a later bare key. This last point
   is its shadow.

No extra reading may be added or omitted in
the shadow comparisons. In rules 1–2 there are
no readings on any other track. For rule 2
the different colours can be enabled by
different comparisons having the specified
data. The shadow must still exist.

All rules use finitely many premise types and
bounded comparisons. In rule 2 there are at most
m+1 gaps for m free names. Iterate with
premises from the preceding stage. Keep a first
proof of each colour and type. The finite height
and bounded palettes give termination.

## 4. Why the promises are simultaneous

We give the construction in some detail. At a
generated slot we have a supply of copies of a
name on all the readers of the slot in one order.
They can have unwanted readings on other tracks.
We keep the following precise conditions for a
finite list of requested positions.

* For an ordinary child, unwanted readings are
  later than all the displayed positions in
  their indicated outside regions.
* For a gap child for v at j there are also
  unwanted readings of v from other gaps at
  this activation. A reading from an earlier
  gap is later than every displayed position
  at smaller keys of the parent slot. A reading
  from a later gap is later than **all** displayed
  positions to the right in that slot.
* For a split child, the other group's readings
  of this name are later than every displayed
  position of that other child on its readers.

The names supplying these copies are physical
outputs of passing steps. The conditions only
compare unwanted readings with displayed ones.
We do not assert that they can be deleted on
just the unwanted tracks.

### From a display to points

A display is the finite set of keys and paths
required in a comparison, together with all
finitely many witnesses in the point proofs.
For the moment assume we can construct it with
these supplies. At bare root keys ask the input
diagram for the actual base points in the proofs.
At bare positions in a generated slot use copies
of its supplied name.

In rule 1 take the minimum of the copy and the
shadow. In rule 2 take all the indicated copies
and the shadow. In rule 3 take both copies and
the shadow. Exactly the required readings win.
In particular at a gap j, if v is wanted on a
reader in some other earlier gap, its earlier
requested key precedes the unwanted emission at j.
If wanted in some later gap, its later requested
key **still precedes** the unwanted emission at j.
This last inequality is the reason for using the
continuing name in the construction below.

Apply the ordinary P inferences on the resulting
points. All steps pass and leave other demands
alone. This proves the desired assertions by
induction on the point proofs. For disjointness
extend the proofs of distinct requests separately
as in section 2. Inherited bare numbers belong
to one parent. A shadow at a later key
can use a separate copy, and the readings of
that shadow prescribed on other tracks belong
to the same point proof. At a nonbare key
shared by different requests it is the copies
in its children that must be disjoint. One
activation will suffice for all of them.

### Building the display backwards

This is an assertion about **a finite display**.
The required resources are the disjoint input
points at the indicated bare root positions
and one copy of the corresponding supply for
each requested bare position of a generated
slot. Count that copy on **all** the readers
of its slot, even if some positions will be
dropped in the point proofs. Require the
inequalities on unwanted readings against all
the indicated positions on the relevant track.
There is no need for a supply on a line with
no requested positions. No point inferences
requested by the user of this display have
yet been performed.

Each new colour has a first admission stage.
Consider the finite multiset of stages of
the displayed new nonbare keys, counting a
common key **once**. Replacing one entry by
finitely many strictly smaller entries is
well founded. For example take the counts
from highest stage to lowest in lexicographic
order. The number of stages is finite. With
no new nonbare keys the input promise suffices.

Select a displayed nonbare key x which has
no nonbare descendants and no later new
nonbare key in its **own slot**. Such a key
exists. Start in any root slot with new keys,
take the last such key, and descend to a
child with new keys while possible, again
taking the last in that child. Other slots
and other parts of the display can still
have arbitrarily many keys.

Remove x and its child demands for the moment.
Use a witnessing selection for its first
admission. Expand the selection's point proofs
to their requested resources. Place these
resources in the same display as **all remaining
demands** as follows.

1. Hold the path to the slot of x. In that
   slot put the selection's bare trigger at
   x's location. Put its earlier keys after
   all the old displayed keys to the left.
   Put its later keys after all the old
   displayed keys to the right. Those old
   keys to the right are bare. Use fresh
   keys for the selection throughout.
2. In each outside region of the slot move
   the whole comparison's keys past all
   displayed keys in that region. Use the
   partition of section 2. Preserve colours,
   equalities and orders within the comparison.
   Keys of the held path have stayed fixed.
   In particular different parts of one
   proof on opposite sides of an ancestor
   key are requested **together**.
3. All newly requested nonbare keys are
   from strictly earlier stages. Apply
   induction to the resulting display.
   The preceding point construction now
   supplies the selection. It uses only
   its own reserved copies. Activate once.

Here is how to reinsert x. The outputs at
the trigger occupy that place in the old
orders. To supply each of its children split
the corresponding output into the required
copies, retaining the common order on its
readers. For additional first readings, the
selection was later in each outside region.
In the parent slot itself, an additional
reading before the trigger was after the
displayed left part, and one after the trigger
was after the displayed right part. These
are the required inequalities for an ordinary
block. For a split, the two free outputs have
exactly the indicated winning groups. Their
other readings lie after the winning copies
on those tracks. No other tracks see them.

For a gap j, earlier gaps of the activation
are after the displayed left part. If j < m,
take the following free output `uⱼ₊₁`.
Split it into as many copies as there are
**old displayed bare positions to the right**
in this slot. Identify each copy with its
respective reserved supply there, in order.
On the slot's readers this moves those positions
to just after the displayed children of x and
before every later gap. On all other tracks
their old readings remain exactly as before
because the output is free here. If j = m
leave those positions alone. This proves
the outstanding inequality for unwanted
readings from later gaps. A root slot never
needs this move. Its new keys are ordinary
blocks. For a generated slot all bare positions
to the right really are reserved copies on
the whole slot, which is why the choice of
x matters.

All old inequalities survive. A displayed
position added at x lies where the trigger
was read. That reading descends from a
displayed primary position of the smaller
problem on its track. Any old unwanted
reading required to be beyond that position
is still beyond all its replacements.
The bare copies moved on the right move
earlier, with their order preserved, and
their own unwanted readings are unchanged.
All statements here concern the finite
displays and their orders. There is no need
to insert a new key retrospectively into
an already fixed physical word.

This proves the induction. In particular it
avoids assuming that two independent runs on
the two sides of a cut can implement a name
spanning that cut. The comparison requiring
that name was reserved before making the cut.

## 5. Covering a concrete passing step

Keep a finite concrete family with its chosen
representation. Split names first to give separate
selected copies. A bare coordinate can be replaced
by any finite number of nearby distinct bare
coordinates in common order. Keep margins disjoint
from all other positions. This works even for a
name represented at several distinct sites.

When a selected site needs a split, first **change
its representation**, leaving the words unchanged.
Use the split key in its small interval and a
shadow of the original selected point at a later
bare key there. Rule 3 replaces the tied reading
by two separate ties. Other readings stay in
place. Use the same index at both sites, since
there is still just one placement. All orders on
each track are unchanged. Repeat as needed. For
the finite selection this terminates because
each split strictly refines a partition of its
readers. The test applies to the refined sites.

For the actual output proceed as follows.

* Where there is a common order, take distinct
  nearby bare keys in that order at the site.
* For a root or a site missing a reader of
  a generated slot one can instead use an
  ordinary block.
* For a gap production use, in order, each
  nonempty gap key and a bare key at each of
  the intervening free names. One key per gap
  suffices. Use the prescribed child positions
  and ties there.

In every case reserve upper bare choices after
all of these in the same small interval. Selecting
with upper choices at **all** sites supplies by
P the shadow of each emitted name for the rules
in section 3. Relative to any one site, the upper
choices at other sites lie in the same outside
regions as the original additional readings.
A different site cannot share the old bare
position. At a desired bare output we can also
use P directly, moving just this site's choice
to the required key. All the old selection
orders are unchanged.

For one new name v take one such point per
site that first emits it, with the other sites
at upper choices. Use separate upper copies
as needed. The minimum gives exactly the new
positions because on each reader just one site
first emits v. This also works for a name first
emitted in different gaps at the same site.
Names not consumed retain their positions.
This proves coverage through arbitrarily many
passing steps. Splitting a tie may change future
sites and does not change the common filling
of the name.

## 6. A typed example with a third order

Write `S = o → o` for a type locally. Let
`C = S → S → o` and `Y = S → S → S → C → o`.
Write composition from the outside in. The
supplies use `a,k,b′ : S`. Here b′ is an
argument, distinct from the spare b.

```text
        y a k b′ c                      e u v
q       c I (a ∘ k ∘ b′)                g (λp.u (v p))
t       c I (a ∘ k ∘ b′)                v p
s       c I (b′ ∘ k ∘ a)                v p
h′      c (a ∘ b′) I                     u p
```

The orders of S,C,Y are 2,3,4 respectively.
Abstracting over y and e gives order five.
In this example h′ is a track label. At the
first slot h′ sees `a b′`, and at the second
t and s see the two opposite lists with k between.
All these readings pass. The displayed operation
passes the test in section 1, including on every
subset of these readers. At 2, if both t and s
read the site then k is free here. If h′ also
reads the site its list there is empty, so no
name is common to all three at this site.

For any positive m take pairs `Aᵢ,Bᵢ` of
distinct unary names. Choose a sequence of the
events `Lᵢ,Rᵢ` with each left event preceding
its right event. Choose any third order of the
2m names. There is a term whose open first
readings are as follows.

| Input | At each left event | At each right event |
|---|---|---|
| t | Aᵢ | Bᵢ |
| s | Bᵢ | Aᵢ |

Input h′ reads the chosen third order. All
open readings continue. Here is a direct
construction using [the typed implementation](faces.py).

Use a call of y per event. The first event
is the innermost of these calls. Write u,v
for the two slots of each callback, with
distinct binders at each call. At either
event of pair i take `a = Aᵢ` and `b′ = Bᵢ`.
At a right event take `k = I`. At a left
event give k the composition of the v slots
from the following event through the next
left event inclusive, or all remaining
events if no left event follows. These are
in scope because they belong to enclosing
calls. Begin the second argument of e in
the same way with the segment through the
first left event.

On t at a left event this puts Aᵢ before
the whole continuation and Bᵢ after it.
On s the two are interchanged. At the right
event the already seen letter is repeated,
then the desired one appears. The deferred
copies from the left calls are now repetitions.
Induction on the remaining segment proves the
two listed orders.

For the third order add one enclosing call
per letter X in that order with arguments
`X,I,I`. The first argument of e reads these
extra u slots in the third order, then all
the original u slots. Append the extra v
slots to the second argument of e. This
gives all first readings on h′ as required.
On t,s the extra letters arrive after all
the events, so none changes a first reading.
With identity fillings the closed tests give
`g I` and p respectively. This family tests
the intermediate construction. It makes no
claim that all these calls are necessary to
solve the closed problem.

For the split case remove the h′ reader.
At one use of the second slot give a and b′
two orders of the same set of names and
give k the identity. Each of t,s keeps its
own first list. If, instead, two other
readers see respectively just a and just b′
at other placements, no use of the two
letters alone can supply a new name on t,s
and keep it absent from both other readers.

## 7. From passing closure to a return bound

For the decision consequence assume a sufficient
operation list for the prepared problem and
the following two conditions on the remaining
ordinary tables.

* There are no noninitial stops on the tracked
  inputs in ordinary intervals.
* The finite test of section 1 passes.

The first condition can be checked directly
on all the reduced probe lists. Neither
condition is imposed on the bounded live and
special steps. Use the finite starts of the
[source argument](source.md). At the beginning
of an ordinary interval provide a first
reserve. Use the closure above for that
interval, keeping the endpoints. At each
[bounded individual step](dense.md#7-bounded-individual-steps-between-intervals)
fix all keys along the paths of the selected
positions. This makes their actual terminal
lines fixed. At each level keep the open
intervals of keys as separate lists with
the same palettes. For the scalar positions
at bare keys use small neighbourhoods in
the order of the selections. The output
of a selected position may be a new fixed
list with its actual orders and ties. Prefix
cuts and restrictions lift together by the
extension property of section 2. In particular
a new cut can use a spare interval strictly
between any two displayed positions.

This gives finitely many finite input diagrams
for the next calculation. At the next passing
closure all the terminal lines, including bare
alternatives at interior key sets, can be given
new root slots. For a bare alternative replace
its position by a terminal line there. Copying
at that position is allowed. More precisely,
if a type uses that bare key, use one tie at
a fresh scalar in the line. When several points
now request different scalars at this same
formerly bare key, spread them in order to
distinct nearby keys of that bare colour in
the old diagram. Copy equalities within each
point and separate different points. This
preserves all comparisons required by the
old individual types. Other keys and their
descendants keep their order. Thus this
conversion preserves the simultaneous promise.
There are only boundedly many intervals.
Use [the terminal test](insertion.md#free-unary-operations)
at at most r points.

This decides the stated prepared lists. For
failure use zero. For success print a long
witness by the construction or by enumeration
after the finite decision. Use the [original
closing checks](source.md#bound-in-the-original-rules).
For long ground head depth D and M ≥ 1 bounding
the number of tests from one row to a child,
`(q+r) M^D` bounds simultaneous returns along
a successful derivation. This conclusion only
applies to alternatives satisfying the conditions.

## 8. Checks and open cases

Run [faces.py](faces.py) with `python3 -B`. For
three readers on three letters, including choices
of which common letters have other readings, it
checks 2,875 common orders, 1,362 splits and
3,234 choices using gaps. The test rejects
2,370 further choices. It checks 20 open
probes, 1,750 local choices for the displayed
table and 153 typed splits. For the third-order
example it checks 554 terms in 1,662 open words,
160 closed rows by two evaluators and 40 packed
equations at J. It tests all event orders through
three pairs and samples orders through six with
seed 211218. Two edits illustrate the need for
the outside-reader test and for carrying the
whole continuation.

These checks do not implement the general
closure. There is no Lean or independent review
of this proof here. A common child with
additional readings that cannot be separated by
free names is treated in [the next argument](restore.md).
The use of these nested orders with repeated
stops requires another argument. Different before erasures are a separate
question.
