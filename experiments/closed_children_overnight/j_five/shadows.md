# Repeating indices on the other inputs

**Ordinary decision argument for review.** At
`J = λg.g (λx.x)` with one erased before tuple, assume
that at most one inside input t can be hit by a unary
expression transmitting before. No bound on the number
of other inputs or of new local variables is needed.

The [earlier cursor proof](cursor.md) used two indices
and required a pin stop to be at the first index. We
remove both restrictions. This gives a computable bound
on simultaneous local returns in particular for the
following order-five family.

* In addition to globals of order at most three, and
  globals constantly b after erasure before, take any
  number of globals `y : S → (Sᵏ → o) → o`, `S = o → o`.
  Here and below powers in argument lists mean repeated
  curried arguments. Each k can be different.
* At the common erased before input take
  `y f c = c (f^a₁) ... (f^aₖ)` for any nonnegative
  exponents. The zeroth power is the identity.
* Inside supplies are subject to the hypothesis on
  unary expressions above. There is **no further
  restriction** on their use of the continuation c.
  It may be called again in its own arguments.

More generally we prove a theorem on the finite operation
tables with any number of new gap names, under one order
test in section 2. This test is automatic for zero or
one new name. The statement for actual input terms and
the passage back to the original rows are in section 8.

### What changes

Follow the position of the last required hit on t
backwards. Divide the t word into an earlier part and
a later part, with a boundary chosen just once. Keep
positions of the other inputs exactly while preparing
the earlier part. This uses a finite computation with
positions. In the later part we may need a **whole
word** of active positions, in order. An earlier index
in this word can be needed before another index is
allowed to stop or move the position of interest.

The main point is that each active position has a
second available copy **off the part of t we need**.
We call this copy its shadow. Inserting the same index
also in such a copy, earlier on every other reader,
makes the real occurrences on those readers redundant.
Their orders for a given step can therefore be chosen
afresh. We need only finitely many labels on **one**
word. Sections 4 and 5 give the reconstruction and
the stopping argument. Sections 6 and 7 prove that
the required copies exist, including at a change of
position shared by several inputs.

## 1. Search and protection

Work in simply typed lambda calculus over one atom o
of order 1. Arrow order is `max(1+domain order,range order)`.
Use αβη equality in long forms with capture-free simultaneous
substitution. J has order four. The unknown has order at
most five. On one [prepared list](rows.md#1-terms-and-levels)
the leading parameters of the unknown are the globals.
There are q ≥ 1 before requests for `g I` and r inside
requests for the fresh ground p. Erasing g to `λv.b`
and normalizing gives one common before tuple d. Here
b is a ground spare. Use I for identity on o, `K x`
for the unary constant at x, `H = K p` and `Z = K b`.
Neither g nor p is available to the answer.

Use [the starting list](source.md) and [exact
insertion](insertion.md). First solve the inside
requests alone, rejecting if impossible. The answer
to that problem implements an auxiliary ground h
with b at d and p inside. Use the [finite library](insertion.md#free-unary-operations)
Γ of unary implementations with I at d. This includes
I, composition and witnesses meeting every feasible
positive prescription on inside inputs. The finite
queries use the [projection-target decision](../../../research/observations.md#projection-targets-at-every-order)
based on Padovani's cellularization.

Let P be the set of inside inputs on which **no** such
unary implementation can give H. Require at most one
inside input t outside P. This is an effective hypothesis,
tested with the rest of the inside inputs unconstrained.

Here are the search conventions. Work with actual
supplies throughout, allowing arbitrarily many steps.
Use any finite operation list proved sufficient for the
prepared problem.

* Each input has a track, a word of unary gap names
  and an endpoint b or p. A name has one filling
  across all tracks. Keep only first occurrences on
  each track. Split any name into successive copies
  in the same order on all its tracks. Delete by
  assigning I. Add a common front name at any stage.
  Identification uses one filling for several names
  and keeps its first position on each reader.
* A step has k indices and fresh unary names w. With
  those names I it transmits `C I ... I` at d for a
  continuation `C : Sᵏ → o`. A table entry uses
  `C = λv₁ ... vₖ.ρ(v) z`, with ρ a list of distinct
  indices acting by composition from outside in and z
  fresh ground. It gives a word of the new names ending
  at z (pass), b or p (stop).
* Choose distinct copies of old names as placements,
  one index in each. These copies are consumed.
  Leave other copies in place. On each track scan
  the empty probe first, then copy old pieces and
  update at each first occurrence of an index, called
  an event. Emit at each update the table word for
  the indices seen so far, keeping only first emissions.
  At a stop take its endpoint and discard the suffix.
  Otherwise keep the old endpoint. This is [exact
  with re-entry](insertion.md#correctness-with-re-entry).
  Extra placements of an index after its first occurrence
  on every track do not matter.
* At the end fill by Γ. The first nonidentity on each
  track must be H, or the endpoint must be p when all
  are I. Each finite run gives one common term by
  [printing the steps](insertion.md#4-the-step-only-splits-a-bounded-number-of-gaps).
  For necessity we use runs without extra identifications
  except for a simplification of empty probes explained
  below.

Every s in P is [protected](protect.md#3-inputs-forced-to-transmit).
A p stop there would yield H by using its probe with
the new names I. Thus in a successful run its endpoint
starts at p, every scan on s passes, and it sees only I
in the terminal filling. Reject starts with b on P.
If no exceptional t exists or its endpoint is p, the
identities already suffice. Continue with endpoint b on t.

### Exact order on P

With the w's free, at d every step has the form

```text
W₀ (C (λx.W₁ x) ... (λx.Wₖ x)).
```

The W's are words on the w's. This is [open
transmission](transmission.md#2-a-context-which-transmits-an-arbitrary-answer).
Equivalently, giving the w's identity can only delete
unary heads from this long form, which must then be
`C I ... I`. Use first readings in the words.

Whenever a probe passes on s in P, its reduced word
is **exactly** the word at d. To see this, different
words ending at z can be distinguished by two ground
holes. For a difference in membership put one hole as
constant in that name and the other at z. For a reversed
pair use the two constants, one per name. Take identities
elsewhere. For the hole selected at d use the unary
input and for the other use h. This would give I at d
and H on s. See [agreement at d](labels.md#reducing-the-initial-outputs).
Hence on each passing P scan the output consists of W₀
and the successive Wᵢ at the chosen placements, interleaved
with surviving pieces, taking first occurrences. In
particular, for a noninitial w the position on P is a
minimum over placements with `w ∈ Wᵢ`. We must still
check the pass condition in the **actual order** on P.

## 2. A finite test on the new names

Discard any operation whose empty probe stops on P.
If the empty t probe ends at p there is immediate
success by identities after this step. If it passes
with a word different from W₀, the two-hole argument
gives an implementation hitting t and transmitting on
all of P, which suffices in the common front gap.

If the empty t probe ends at b with word A, the same
argument works unless A is a prefix of W₀. At the
first disagreement give the t letter the constant h
and the d letter the constant unary input. If W₀
ended first use the unary input for z. All earlier
letters are I. This works because P sees W₀.
For a prefix A ending at b remove this operation from
the search. Replace it in a witness by direct word
substitution from d, W₀ at the front and Wᵢ at
placements of i. The result agrees on P and can only
improve the t result `A b`. This statement is valid
for all later fillings. The substitution uses just
copies, common front and identifications.

For each remaining operation the empty words are
common and passing. Delete the W₀ names from further
lists and allow them in the common front. Apply the
same deletion to every Wᵢ. This is exact by first
readings. Equivalently set those names to I in the
operation and supply their word outside it.

**Test.** At each t event i, take the list A of
names emitted there for the first time, also when
the event stops. Require a decomposition

```text
A = U F        U a prefix of Wᵢ,       F disjoint from Wᵢ.       (1)
```

Use Wᵢ as just prepared, without removing names seen
at **earlier indices**. Check every possible ordered
prefix on t through its stop. The list U can be empty,
as can F. We need no bound on the length of the
prefix up to the event beyond k. In particular there
is no restriction on how late a p stop occurs.

**Theorem.** Under (1) and section 1, existence of
a successful run is decidable and there is a computable
sufficient bound on simultaneous local returns.

We first remove a small issue about syntax. One can
work for completeness without explicit identification
steps. A direct word substitution made above gives
copies which were to receive one future filling. Give
each copy a separate name and duplicate every subsequent
placement or split for that filling. In every track the
first such expansion has all its old effects. Further
copies of its indices and remaining letters are redundant
there. More formally, at each state the common substitution
identifying the copies recovers the old reduced words.
At a step the scans after identifying have the same first
readings, and cut at the same first stop. Split each
remaining copy in step with its original and give it the
same terminal filling. This also handles an improvement
on t by running with the improved continuation, using
monotonicity. Alternatively expand all removed steps in
the finite witnessing term first, treating the resulting
words as fillings of the preceding gaps in the reverse
insertion proof. Identifications retained by our algorithm
are sound by literal substitution.

## 3. A fixed supply of positions

Reserve one common front name at entry for all later
uses. Take its copies in reverse order of their intended
introduction, keeping earlier positions spare. After
section 2 every empty probe passes and emits nothing,
so these positions will survive.

Choose a starting name read by t, possibly this common
one. As in the [finite position construction](dense.md#3-finite-diagrams-of-positions)
use a separate line for each starting name. Each track
has the lines it reads in their given order. Numbers
on a line are rational and strictly between 0 and 1.
On the chosen line cut at `c = 1/2`. For the calculation
keep only the t positions **strictly before** this cut,
including the left open half of the chosen line. Keep
all the positions on P, excluding the number c of
the chosen line. There are no other cuts. The omitted
t part can still have concrete occurrences.

A point gives one position, a line and a number, on
each of some nonempty set of tracks. Its type specifies
that set, the lines and the weak orders of numbers on
each line, including comparison with c there. Different
coordinates of one point may be tied. Distinct points
must be disjoint, meaning that they share no number on
the same line, even across tracks. Treat each half of
the chosen line as an open interval in questions of
disjointness and order. All joint comparisons of a
bounded number of points are finite. Every consistent
extension of finite comparisons can be realized by
rationals with earlier specified values fixed. Extra
numbers can avoid any given finite list by density.

Use the following finite saturation of **ordinary**
point types, denoted by R. Start with the types of
copies of the initial names. Each copy uses one number
tied on all its readers and omits any t coordinate at
or after the cut. Drop points with no coordinates.
Close under two rules, using disjoint selections.

* Identify up to r points. Take the first position
  on each track reading any of them.
* For an operation with k indices use at most rk
  points, with one index per selected point. Require
  pass on every P input and on the **visible t part**
  of these selections. Add the type of any one new
  name. Its position on each reader is inherited
  from the point firing its first emission there.
  Ignore empty outputs. The bound follows by keeping
  just the first placement per index per track.

To keep multiple positions for later use we never
require multiple outputs from **one** witness for a
type. Use separate witnesses with disjoint numbers.

**Supply lemma.** Any finite disjoint choice of positions
of types in R can be prepared simultaneously. It has
the given orders on P and up to a boundary on t. A
point without a t position has no occurrence before
that boundary. No assertion is made about the concrete
t suffix. All P scans pass.

This is [simultaneous lifting](dense.md#why-several-points-are-available-together).
For clarity, realize a requested new point with the
chosen comparison of its parents. Its inherited numbers
fix part of that comparison. No two distinct parents
are forced to share a number. Place the rest disjointly
from all other witnesses and all retained points. Apply
induction on rounds to the union of these earlier points.
Perform each witness separately, leaving all others
unused. On t no stop can occur on the retained prefix.
An invisible placement might cause a later stop, which
loses nothing requested. The output retained on each
track has the required position. The same proof with
first positions gives identification. Initially this
is just splitting the starting names. If an unused
name occurs on the retained t part it can always be
given I.

### Shadows and labels

A label is a P-only type in R, or the empty type ∅.
For a t letter in the later part of the computation
we will store **only this label**, requiring its actual
P positions to have the indicated type. No ties or
comparisons between different such letters are stored.
A shadow for a nonempty label is a separate ordinary
point of that type, with no t coordinate. We may
demand as many disjoint shadows as needed. For ∅ no
placement is required on P.

We will need the following elementary freedom. To a
finite request of disjoint ordinary points with a
prescribed joint order, put an additional condition
that **all** numbers in each open interval be below
a given finite set of numbers in that same interval.
This can be done by rescaling the finite order towards
the left of each interval. Ties within a point stay
tied. On the chosen line use each half separately.
The strict exclusion of c matters here.

## 4. Use one word with these labels

First try accepting in the ordinary supply. Choose a
point on t with a Γ filling giving H there and I on
its P readers. Or choose an operation on ordinary
placements, pass on all P, and obtain a p stop in the
visible t part. Keep just first placements as before.
Both tests suffice with the other fillings I.

Otherwise try starting an **active word**. Use an
operation with disjoint ordinary placements, passing
on P. In the t scan choose the **last** visible
placement to be on the chosen line. Require an event
there, passing up to but not necessarily through it.
Take any nonempty subsequence of the names first emitted
there, in t order. Require the P positions of each,
inherited from their first emissions, to have a label.
This is the initial active word. At most rk placements
suffice. Ignore t beyond it and all unneeded outputs.
There are finitely many starts. A p stop can instead
end the calculation immediately.

The active word lies after an ordinary t prefix that
we can still use. Each letter stands for a distinct
name with the indicated P label. We can split a letter
into any number of consecutive copies or delete it.
There are two accepting tests.

1. Some letter admits a Γ filling giving H on t and
   I on its P readers.
2. The step below reaches a p stop on t.

In both cases take I elsewhere. At a step we use

* ordinary placements as in section 3, passing on the
  visible t prefix, and
* placements in copies of letters of the active word,
  giving each chosen copy one index.

For each active placement with nonempty label also use
a disjoint ordinary **shadow** with the same index.
Compare all ordinary positions and shadows jointly.
Use only these ordinary positions and shadows for the
P scans and require them to pass. Compute the t scan
using the ordinary t placements followed by the active
ones in their word order. The shadows have no visible
t occurrence. The successive events all belong to
**one** operation.

Copy unselected active letters with their original labels.
At an active event use the ordered list of new names
first emitted there on t, taking their P labels from
the calculated P scans. Do not keep an earlier emission
from the ordinary prefix in the active word. At a
stop discard the suffix. We may discard further letters.
One may explicitly check that every kept new label is
in the finite alphabet. In fact it always is. The
ordinary placements and the shadows give a passing
ordinary step, since its t part ends just before the
active word. Its P result is the stated one, and it
does not emit that new name on its t part.

The entire step needs at most rk placements counting
an active placement and its shadow as one. Retain one
first placement per index per P track in the predicted
orders and per index on t, using the full placement
list even past a stop. Deleting the other pairs changes
no first occurrence. One can use bound 2rk when the
two members are counted separately. The step can be
tested using only finite joint orders. The operations
may have different k.

### Realizing a finite calculation

Take one accepting path. For the start fix concrete
ordinary numbers respecting its comparisons. For
each successive step choose the requested ordinary
positions including shadows, **all earlier within
each open interval** than all ordinary positions
used for earlier steps and for the start. Section 3
permits this. Include comparisons between t and P
on a shared line. This works also for the ordinary
t part since the initial active event lies on the
last retained t line. Every ordinary t position of
a later selection lies before it. Positions on P
inherited from a placement may be understood as
small disjoint intervals about its number if later
there are several outputs or copies at that event.
Choose the intervals with margins before choosing
the next selections.

Use the supply lemma once to prepare this entire
finite disjoint family. At the start the unconsumed
ordinary t positions for later steps survive. The
new active letters have their specified labels on P.
Within a position one can assign nearby distinct
numbers to simultaneous outputs in their given order.
On P that order at any one placement is a sublist
of the same Wᵢ. Thus a tied coordinate on P has a
consistent choice of number for each new letter.
Splitting unselected or active letters uses smaller
intervals in the same order everywhere. In particular,
any finite number of such choices can stay above
all later reserved numbers in their intervals.

At an active placement, insert the same index at the
corresponding shadow. On **every** P reader of the
active copy, that shadow occurs strictly earlier.
The real active placement therefore has no effect
on a P scan. It is essential that first readings
suffice. We have not made independent substitutions
on the different readers. On t the shadow is absent
from the required portion, so the active copy has
exactly its intended effect. Any extra concrete
occurrence in a hidden suffix lies after **all**
required positions. If no stop occurs on the required
portion, that occurrence cannot change a first emission
there. If it causes a later stop, it cannot delete
any retained letter. Unused pieces can always be
assigned I.

This proves the invariant through the path. The two
acceptance tests therefore work with actual common
syntax. Notice why an arbitrary labelled order after
a step is legitimate. Its letters do have specific
positions on P, but every subsequent placement there
will be preceded by its own disjoint shadow. The next
step imposes no constraint on their actual relative
order. Only the labels and the availability of
strictly earlier shadows in the same intervals matter.


## 5. Termination of the word calculation

Use subsequence with equal labels. The alphabet is
finite. A word admitting success in at most j steps
remains successful in a superword by deletion. Store
such a set by a finite list of generating words. The
direct Γ test has generators of length one. For a p
stop at a step it suffices to test words with at most
rk letters, using just the parents of the selected
active copies.

For predecessors of the upward closure of a word
of length m, enumerate old words of length at most
`m+rk`. Indeed delete all old letters except parents
of selected copies and parents of the required old
survivors. There are at most m required survivors.
Their relative order, labels and all first events
remain as before. Each old letter needs at most
`m+rk` copies, counting selected and retained copies
together. Other copies may be omitted, including
those beyond a stop. Together with the finite
ordinary selections this computes all predecessors.
The bound for one operation uses its own k.

Close backwards under these rules, deleting generators
covered by smaller ones. The process terminates by
the [subsequence lemma](insertion.md#7-why-the-saturation-stops-under-this-test)
of Higman. Infinitely many strict additions would
give an infinite list with no earlier word embedding
in a later one. The resulting upward set consists
exactly of words admitting finite acceptance, by
induction on the number of steps. Check the finitely
many starts. Retain stage witnesses or enumerate finite
paths after a positive decision.

## 6. Why one cut suffices

We prove completeness. Use one actual successful run.
We may stop at the first p stop on t. Otherwise its
b endpoint requires some final H on t, and we need
only that one nonidentity. Every P track passes and
its final filling is I on all its letters.

### Trace

Separate the splits from the operations, using one
copy per placement. For H take the chosen final
position on t. For a p stop take the placement
triggering it on t, just before that step. Follow
the position backwards.

* At a split take its parent.
* For an unconsumed surviving position take itself.
* For a new name on t take its **actual triggering
  placement on t**, regardless of its origins on P.

Keep common front names as copies at the start.
Empty probes have been handled. This trace ends
at a starting position. Use its line for the cut in
section 3. Call the selected position at each stage
the cursor. We now follow it forward, with two cases.
Before going to the active word call the cursor
attached. Go to the active word at the **first**
step on the trace where the new cursor is in the
F of (1). If this never happens ordinary acceptance
suffices.

### Attached positions

While attached maintain the following data on the
actual words, with arbitrary small changes of positions
allowed subject to all orders.

* Keep all P positions and exactly the t positions
  strictly before the cursor as ordinary coordinates.
  Each noncursor name with at least one such coordinate
  is represented by a type in R. Names in the t suffix
  are therefore given only their P coordinates, if any.
* The cursor is at c on t. Its P positions, if any,
  may also use c. Different names are disjoint, with
  ordinary positions avoiding c. The following two
  variants of the cursor are available from R.

```text
left     keep the t position just below c
         move each P number slightly left

right    omit t
         move each P number slightly right
```

In each variant preserve all the ties, including
with the t coordinate in the left variant. A shift
from c lies on the indicated side. In particular
the left t position can follow all the other visible
t positions. A right variant with no P readers needs
no point. These statements are assertions about
ordinary types, which supply arbitrarily close
disjoint finite copies on the indicated sides. We
do not hold a register with value c in the search.

At entry these data come from left and right copies
of the starting name. Splitting an ordinary point
needs only small perturbations in its type. At a
split of the cursor use its two variants for earlier
and later siblings, keeping the selected one at c.
All coordinates of a single point on different
tracks tied on a line can be perturbed together.

### Project one attached step

If the cursor survives unselected, the visible t
placements all pass, since they precede it. Project
the selected names to their ordinary points, dropping
empty ones. The t scan is exactly the part preceding
the cursor. The P scans are unchanged. The ordinary
rule gives all output types with these coordinates.
A t occurrence only after the cursor is invisible.
For simultaneous positions at a selected point on
any tracks, use small disjoint shifts in an order
extending Wᵢ on P and the list on t. Condition (1)
permits this, since the new common letters are in
the same order. Give positions of the same output
coming from tied coordinates the same shift. The
points of the consumed placements are no longer
retained. Thus disjointness and the ordinary type
claims persist. The cursor and its two variants
are unchanged.

Otherwise the cursor receives index i and emits
the next cursor on t. Project the **old** cursor
by using its right variant for this placement.
The other selected points still use their ordinary
projections. The t scan ends just **before** i,
so it passes. On P the scans and first emissions
are unchanged since the shift preserves order.
We therefore have ordinary points for every output
of this projection. In particular any name first
emitted on t at i has an available P-only point
or has no P coordinates at all.

For precision, positions of all new names on P
are obtained from the first contributing placements,
as in section 1, using the actual orders. If a
number is not c on the chosen line, we can use
arbitrarily small perturbations preserving its
strict comparisons. A contribution from the old
cursor at c is for now moved to the **right**
of c. Earlier t events give the correct ordinary
prefix, with simultaneous positions ordered as
above. A name emitted earlier on t may have a P
coordinate from the cursor at i. Its type in this
projection then uses the right side for that
coordinate.

We need to place some of the new names at the
**left** of c as well. This is where the prefix
in (1) is used. For each w in U, take the ordinary
P-only point for w just obtained, if nonempty,
and identify it with a left variant of the old
cursor. Every P reader of that cursor must read w,
since `w ∈ Wᵢ`. Its first reading of w is at the
cursor or earlier. In the earlier case the minimum
takes the projected coordinate. In the cursor case
the minimum takes the left variant. All other P
readers just take the projected coordinate. On t
only the left variant is used. We have obtained
a left variant of the w position, tying t to all
its inherited c numbers and retaining all other
ties and orders. This proof uses **ordinary**
identification, not a new state transition.

If the new cursor lies in U, use the left variants
of the preceding U letters for the t prefix and put
the selected one at c. Its left and right variants
have just been proved available. All remaining names
use the projected types with no move to the left.
Here is the order check on P. At a c position the
possible list is Wᵢ with letters already seen removed.
Every letter through the selected one in U is an
initial segment of Wᵢ, so after deletion its surviving
letters are still first among that list. Put preceding
ones just below c, the selected one at c if present,
and every remaining one just above c, in order.
There is no omitted earlier Wᵢ letter which would
have to move from right to left. At numbers other
than c make the usual disjoint perturbations in the
indicated order at each contributing event. Ties in
a single point are exactly those inherited from one
placement. This proves the attached invariant again.


## 7. From the first F to the answer

Suppose the new cursor is in F. Use left variants
for **all** the U letters, now the end of the
ordinary t prefix. At c on P this moves precisely
an initial segment to the left, with all other
outputs on the right, by the same order check.
There is no further use of the exact number c.

Take as active word the F letters through the new
cursor in their t order. For each such letter w
the projection of section 6 gave a P-only type
or ∅. Moreover **no** P position of w comes from
the old cursor, since `w ∉ Wᵢ`. Hence these types
are the same even if in the original step we
use a **left** variant at i. Use that left variant
and the other ordinary placements for the start of
section 4. Its last visible placement on t is
exactly this i on the chosen line. All P orders
are as required. Use the indicated subsequence.
Thus the labelled active word is an available start.

For the remaining actual run keep the following
description.

* On t retain an ordinary prefix, then an active
  word through the traced cursor. Ignore all later
  t positions. Every nonactive name has ordinary
  coordinates for its P occurrences and any t
  occurrence in the ordinary prefix. If these
  coordinates are nonempty its type is in R.
* The P positions of active letters have labels as
  in section 3. Keep all P positions of all names
  in their exact orders as disjoint points for
  proving completeness. These positions no longer
  use c. They are witnesses for finite comparisons,
  not extra information retained by the algorithm.

We have established this at activation, including
the P coordinates of the names hidden on t. Splits
preserve it by left-to-right copies. Earlier siblings
of the active cursor stay active, later ones become
P-only points of the same label, or disappear.

At an operation take the ordinary placements and the
active placements up through the cursor. Represent a
placement beyond it on t by its P-only coordinates.
Use the positions of the active placements on P as
the **chosen positions of their shadows** for the
finite comparison. They are of available types.
Consequently the predicted P scans are precisely
the actual ones. The visible t scan agrees through
all events needed for the next cursor. This includes
the case where it stays unselected. The ordinary t
part passes, since the next cursor is at or after
that part. An active cursor newly emitted by the
step has its event at the previous cursor, by the
chosen trace.

Apply the ordinary rule to all ordinary placements
and these shadows. This gives the correct ordinary
t prefix and all the P coordinates. In particular,
an output first emitted on t in the active part,
or only beyond it, has an available P-only type
or ∅. At an ordinary event simultaneous coordinates
can be separated by (1) as before. At any other event
we require numerical positions only on P, where
the common Wᵢ order suffices. Use small perturbations
respecting every tie of a single name. This proves
the description for the next step. Delete unneeded
active output after the new cursor. If some chosen
points are now redundant, keeping the first readings
gives the bounds of section 4. When describing a
specific actual step one can also leave extra
placements in place. They contribute no first
emissions or surviving selected copies.

In the final H case we have the right P readers of
the cursor. In the p case the last scan on t agrees
through the chosen stop, and every P scan passes.
These are the active acceptance tests. If activation
never occurred, use the attached left variant for
the final position in the ordinary acceptance test
instead. For the p test all other placements retain
their ordinary coordinates and any hidden suffix
does not matter. This proves completeness.

The two uses of shadows are different. To **read**
an actual successful step, use its active coordinates
as the positions of the shadows in the finite
comparison. To **print** a successful computation,
position those same shadow types strictly earlier,
keeping all comparisons **within that selection**.
This is what allows all the computations to use
one real substitution.

## 8. Input family and return bound

Take the family at the start of this note. Keep the
full [finite source list](source.md), since a source
has separate obligations under g. For the preceding
operations use the [unary-side-argument reduction](marks.md#7-a-family-of-order-five-inputs)
with any number k of slots of c. Here are the details
needed for the general arity.

At a cleared boundary older unary locals are I at d.
A preceding head constantly b on d cannot transmit.
For order at most three and for a continuation into
the side argument f, there is no new functional
local. The [ground-hole construction](blocks.md#zero-new-inputs)
improves each such operation to a word in older
unaries and Γ. At a continuation into c the actual
side argument has value I or Z at d. It is off the
marked path before.

* For I, use that construction on its application
  to a fresh ground hole. This preserves I at d
  and meets all its positive tests on inside
  assignments, simultaneously for every choice
  of the old unaries. Keep the operation `y w C`
  with **one** fresh name for this word.
* For Z, replace it by `K h`. At d every slot
  with positive exponent has value Z. Replace
  that formal of the continuation body by `K h`
  too. This agrees before and improves or preserves
  every inside evaluation. Retain the operation
  `y (K h) (λv₁ ... vₖ.C vᵢ₁ ... vᵢₗ)`, where the
  listed indices are exactly the zero exponents.
  It transmits `C I ... I` at d and needs **no**
  fresh name. This includes zero surviving indices.

Use the replacements on actual supplies, imposing
no cap on live calls. There is no condition on
which parameter can be used in which side argument.
The eliminated words are expressed by insertions
at the earlier binders and final fillings by Γ.
Thus the finite operation list is sufficient, and
(1) always holds. The orders for k ≥ 1 are 2 for
S, 3 for `Sᵏ → o`, 4 for y, and 5 after abstraction
over y. A term using no such higher parameter can
have smaller order. J always has order four.

With several side arguments one may use the same
construction with a word at each slot of c on d.
Choose the I or Z case for **each** side argument.
In the continuation into c replace every slot
using at least one Z argument by `K h`. For the
others keep the corresponding indices. Use a
separate fresh name per I argument and test (1)
on the resulting finite operations. A continuation
into a unary argument still has no new functional
local. These are sufficient input tests, without
a general decision claim if one fails.

On a negative decision use zero for the bound. On
a positive decision reconstruct a finite witnessing
term by the supply lemma and section 4. Expand all
implementations and h, restore the actual supplies
and normalize. With d₀ its ground head depth, take

```text
(q+r) M^d₀
```

where M ≥ 1 bounds the tests one row sends to one
child in the [single-source rules](tokens.md#2-a-smaller-kind-of-move).
This bounds simultaneous local returns in some
original derivation. Follow the [pure inhabitation
and closing conventions](source.md#bound-in-the-original-rules)
before measuring the depth, with a pure replacement
for b if required. For nested inputs apply [finite
preparation](rows.md#3-removing-nesting-from-the-input)
and use the decision where the needed lists are
covered. All steps computing the bound terminate
independently of any prior guess of it.


## 9. A family that needs the second event

For n ≥ 1 use the [cursor family](cursor.md#7-exactly-n1-moves-may-be-needed)
with **only** y₁,...,y_{n−1}. Add a final parameter
`z : (S → S → o) → o`. Here z is a parameter name,
not the ground hole in a probe. There is one before
input q, one exceptional inside input t and protected
inputs s₁,...,sₙ. In full, use the following supplies.

```text
                 yⱼ f c                   e a k₁ ... kₙ
q                c I f                    g (λx.a (k₁ (... (kₙ x))))
t                c (K (f b)) Z            a b
sᵢ, i = j        c I Z                    kᵢ (a p)
sᵢ, i ≠ j        c Z (K (f (c I I)))      kᵢ (a p)

                 z c
q       D        c I I
t       T        c (K (c I H)) Z
sᵢ<n    O        c Z Z
sₙ      Q        c Z (K (c I I)) .
```

One may include a ground parameter with the entries
of h. The displayed witness already solves all inside
requests without it.
The y's and z have order four and e order three,
giving order five after abstraction. There is one
atom, and we use the same [pure product at J](../../../research/fixed_target/child.md#many-tests-one-equation).
The table for z has no new names. Write + for pass.

```text
        ∅   1   2   12  21
D       +   +   +   +   +
T       +   +   b   p   b
O       +   b   b   b   b
Q       +   b   +   b   + .
```

This step can end the t search at p **only after
two indices**. The single index 1 passes on t.
The other order fails there.

### Lower bound for arbitrary solutions

All the s inputs are protected. Use the [improvement
and erasure argument](cursor.md#protection-and-the-last-filling)
also for z. Its O,Q entries are below D on every
denotable continuation c. Indeed Q gives b on a
word starting with 1 and the endpoint on every
other word. The surviving parameter z itself
allows H on t. Use `λx.z (λu v.u (v x))`.

No unary implementation gives I at d, H on t and
I on sₙ. Use [the relation excluding three
hits](joint.md#3-a-relation-excluding-every-first-order-split)
on d,t,sₙ. For both yⱼ and z, the first argument
triple passed to the related callbacks has Z on
sₙ, the second has Z on t. This holds even for
the repeated calls in the table. The other globals
and spare preserve the relation by their b at d.
The forbidden unary tuple would send `(p,b,p)`
to three hits.

As in the [written-path proof](cursor.md#why-another-starting-syntax-cannot-evade-the-count),
we can take the displayed e as start and retain
only the yⱼ and z steps, each from a written
ancestor through its callback. The additional z
has one possible continuation, with both locals I
before. Only e can give the surviving g.

Initially every position of t is read by all s.
A yⱼ can remove only sⱼ from the list guaranteed
to read **every** t position. Indeed for i ≠ j
a reader sᵢ of the placement of 1 must already
see 2 when it sees 1, or it fails. This makes it
read the new name whenever t reads it. A z step
introduces no new name and cannot remove a
reader of a surviving old position on t. In
particular sₙ remains a reader of all t positions.
The relation therefore excludes a final H on t.
Its endpoint must become p. Only z can do this,
and it must do so with 12.

On each sᵢ for i < n, that z step cannot use
**any** visible index. In particular its t placements
must have lost every one of these readers. Hence
all n−1 parameters yⱼ have already been used as
steps. The total number of necessary callback
ancestors is at least n. On sₙ both indices occur,
so the pass there requires 21.

### A witness with n ancestors

Use the following templates with fresh binders and
composition written explicitly.

```text
B₀(a,k₁,...,kₙ) = e a k₁ ... kₙ
Bⱼ(a,k₁,...,kₙ) = yⱼ a (λu v.B_{j−1}(u,l₁,...,lₙ))
                   lᵢ = λx.kᵢ (v x)   if i > j
                        kᵢ            otherwise

answer = z (λu v.B_{n−1}(λx.u (v x),I,...,I,v)) .
```

There are n−1 copies of I in the answer's k list.
At q with u,v given I we obtain `g I`. The [induction
on the B's](cursor.md#attaining-the-count) gives
the following continuation words.

```text
t       u (v b)
sᵢ<n    p
sₙ      v (u (v p)) .
```

Thus t reads 12 and sₙ reads 21. The extra v
comes from the last k argument. This is precisely
a shadow for index 2. Without it sₙ sees 12 and
fails. For n ≥ 2, the t positions through this
step can be followed as an active word. The two
indices occur in copies of the same t letter.
Giving that letter two independent **ordered**
positions on sₙ without a simultaneous substitution
would have been unjustified. The displayed term
makes the additional placement. The n ancestors
suffice, even though the last hit cannot use a
unary filling.

## 10. Checks and remaining questions

Run [shadows.py](shadows.py) with `python3 -B shadows.py`.
It compares 20 probes and their scans, tests the
two argument triples at 2,700 choices, and checks
166 typed rows in two evaluators and 27 packed
equations for n from 1 to 6. Omitting each yⱼ
separately fails at sⱼ. Omitting the extra v fails
at sₙ. Of 4,225 pairs of lists from four names,
685 meet (1). The check examines 23,312 boundary
choices after P deletions. In 47,284 small orders
of real and extra placements on one P reader, the
extra placements always determine the first readings.
Removing them changes the prediction for Q in
17,676 cases. These tests are bounded. They are
not a mechanization of the decision proof.

For several fresh names (1) still restricts the
lists. For example `Wᵢ = a b′` and a t list
consisting of b′ alone fail. When b′ is the
cursor, the attached construction could require
an invisible a to be placed **before** it on a
P reader at c. The ordinary right copy cannot do
that. This is an obstruction to the stated proof,
not a negative instance of matching. An extension
also needs to handle more than one unprotected
inside input. Two independent active words cannot
simply be compared by separate subsequences, since
one and the same name may be required on both.
The unrestricted order-five bound at J remains
open here.
