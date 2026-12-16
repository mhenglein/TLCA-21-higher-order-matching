# Following a shared return through stops

**Ordinary proof for review.** Consider the order-five search
at `J = λg.g (λx.x)` with a common erased before input.
Suppose an ordinary insertion has **at most one new name**.
There is a computable sufficient bound on simultaneous local
returns. There is no test on its passing or stopping events.
A single name may first appear at the same index on any
number of inputs, some stopping and some continuing.

More precisely, use [section 1](#1-what-is-bounded) for the
table hypothesis. It concerns the steps left in intervals of
unbounded length. The [input family](#10-back-to-matching)
includes any number of transmitting globals

```text
y : S → (Sᵏ → o) → o,    S = o → o,
y f c = c (f^a₁) ... (f^aₖ)    after erasure before.
```

Here k and the exponents are arbitrary. The inside supplies
can use c arbitrarily. No protection hypothesis on any input
is needed. Several new names per ordinary step and different
erased before inputs remain outside this theorem.

### Outline

Think of a name as having a position on each input which
reads it. Positions from the same place can remain tied.
If two readers still follow the very same position they
must use the **same** copy and the same filling. Giving
them separate choices already fails on [two inputs](tails.md#10-a-false-positive-if-a-tied-stop-is-split).

Look back from the last position on each input that stopped.
For each position on this path record every reader still at
the same place, including readers which pass. The set can
only shrink. With n inputs there are at most `n(n−1)` changes
requiring a separate step. This counts changes of *place*.
A name can acquire new readers at other places arbitrarily
many times.

Between changes, each distinct place followed this way grows
one **word** of blocks. Each block has a letter describing the
name's other positions. We give a finite automaton for possible
words. The key is to reproduce an event at one such place while
leaving all the others intact. On a reader that continues past
another place we can put the corresponding copy just to its
right. On a reader ending there we can leave that copy out.
We prove this first for a single operation and then for whole
words. A final minimum restores one shared name.

## 1. What is bounded

Use the [prepared problem](rows.md#1-terms-and-levels),
one atom o of order one, arrow order
`max(1+domain order, range order)`, long forms, αβη equality
and simultaneous substitution avoiding capture. J has order
four. The unknown has order at most five. We use q ≥ 1 before
requests for `g I` with the same tuple d after erasing g to
`λu.b`, and r inside requests for p. Here I is the identity
on o, b the spare and p a fresh pin. The answer can use
its parameters any number of times. It has no free g or p.

Use the [finite starts](source.md), [exact
insertions](insertion.md) and [preparation of ordinary
intervals](dense.md#prepare-the-empty-probes). We repeat
the relevant conventions.

* A track is a currently required inside input. It has
  a word of unary gap names and endpoint b or p. Keep first
  occurrences. A name has one common filling. Ultimately
  each filling gives I at d and either I, constant b or
  constant p on each track. We need p on every track.
* A name can be split into arbitrarily many new copies in
  one common order, or deleted by I. We can identify names,
  taking the first occurrence on every track. This is
  implemented by a single future filling for those names.
  We can also shorten a track to a prefix with endpoint b.
  Success on the weakened data suffices by monotonicity.
* A step from the finite list has k indices. Select old
  copies as placements, giving each one index everywhere.
  Scan each track from the left. Copy unselected letters.
  Consume each selected copy, acting only on the **first**
  use of each index. The ordered list of indices so far
  determines the response from the table. On a pass continue,
  on a stop take the new endpoint and drop the suffix.
  Give each fresh name its first emission only. Use the
  [open probes](insertion.md#3-read-an-operation-by-a-finite-table)
  for this table, including any re-entry into a continuation.
  In an n-track scan nk placements suffice. Keep the first
  use of each index on each track. Other consumed copies
  may be deleted.
* Live steps carrying surviving pins and special steps
  changing the tracked set are individually bounded in
  number by [the earlier argument](dense.md#8-decision-and-a-computable-bound).
  We allow arbitrary tables there. On an ordinary interval
  the n ≤ r tracks are fixed. The empty probes all pass
  with a common initial word, treated as common front
  copies, its letters already seen. A stop has endpoint b.
  Keep a reserve of fresh common first copies from entry
  to serve all later front insertions.

**Hypothesis.** In each available ordinary step, apart
from those already seen, there is at most one name w
first emitted anywhere across the n tracks. This applies
after any justified reductions of the operation list.
An absent emission is allowed on any event. We impose
no bound on k other than the finite input tables.

**Interval theorem.** From a finite input diagram the
calculation below returns a finite union of output diagrams.
Every finite family in each output has a simultaneous
construction with the allowed weakenings. Every concrete
output required by the exact insertion search is covered,
up to unused copies. This suffices for composition through
the bounded individual steps. We need no completeness
for arbitrary applications of the extra weakenings.

## 2. Positions and passing steps

We use [finite diagrams](dense.md#3-finite-diagrams-of-positions).
Each track has an ordered list of distinct lines. The same
line can occur on different tracks. A position is a line
and a rational number strictly between 0 and 1. A point
represents a name with one position on each track of a
nonempty support. Record its type by the support, the lines
and the weak order of its numbers on each line. Within
one point equal numbers on the same line are **tied**.
Two different points cannot use the same number on the
same line, even for different tracks. Call this disjointness.

A diagram gives the lists, the endpoints and a set of
allowed types. It promises **every finite disjoint family**
of such points in the resulting orders. A tuple can start
with one line per name tied on all its readers. The common
front line is available first. A finite comparison is
effective by enumerating weak orders. A consistent order
can be realized with any prescribed numbers on a subset
having the indicated comparisons. We may avoid finitely
many other numbers by density.

Write `P(D)` for the closure of D under the following
operations on its fixed lists.

1. Take up to n disjoint points and add the type of their
   minimum, the first position per reader in their union.
2. Take up to nk disjoint placements of an ordinary step,
   passing on **all** tracks. Add the type of w if emitted.
   Use on each reader the number of the placement first
   emitting it there.

There are finitely many types. The closure preserves
the simultaneous promise. For each requested point use
a separate derivation of its type. At a single inference
fix the inherited coordinates and extend the witness
comparison, avoiding all other requests. A tie belongs
to one parent. All required parents are available together
by induction. Perform the steps separately. They pass
and preserve all other reserved points. For minima identify
the parents. This is [the lifting argument](dense.md#why-several-points-are-available-together).

When finitely many numbers are distinguished, split their
lines globally at those numbers. Keep the open intervals
as separate lines, rescaled in order. A narrow neighbourhood
of a distinguished number can have its own lines in the
same way. A prefix cut on a track drops coordinates beyond
it and sets the endpoint to b. Restrict the old types by
trying all comparisons with the cuts. Any finite set of
disjoint restricted points lifts together, restoring hidden
coordinates by the same extension argument. Restricting
the types further by discarding some choices is allowed.
No equality to a cut is necessary.

## 3. The last positions and their readers

Fix a finite concrete run without the optional identifications.
We may split before each operation so that each selected copy
is consumed whole. Handle splitting as its own action. Unused
copies may be kept. Reserve a common first copy throughout,
with no selected index on it. This is possible also when
new common front copies are needed, by splitting the reserve
and retaining a new first copy. We thus have a last position
on every track.

On each track that ever stops, trace the last final position
back through the run on **that track**. Take the split parent,
the unchanged survivor, or the selected position making the
first emission of the new name. Call the traced position
the mark on that track. Clip the track just after its mark
at each stage and use endpoint b. On tracks with no stops
retain the whole word and its endpoint.

This still gives the final words and endpoints. A step
cannot stop before the traced position. If the mark is
consumed, its successor must be w first emitted there,
on a pass or a stop. Otherwise a stop can only be later.
After splitting, right siblings beyond the chosen child
are dropped on a clipped track. All these restrictions
are to prefixes. No change of the selected part of a
scan can depend on omitted placements to its right.
The clips can be imposed by weakening, since the final
endpoint on each clipped track is b.

### Occurrences, as distinct from names

Give each initial number on its line a small interval,
the same one for equal numbers and disjoint ones in order
for unequal numbers. At a split give all children disjoint
ordered subintervals, using the same subdivision for tied
positions. For w inherit a subinterval of the actual
trigger on **each** reader. There is only one new name.
In particular two emissions from one tied position remain
tied. First emissions at different positions remain
different even when they make the same name. No other point
keeps a position of the consumed copy. We use one number
inside each current interval, preserving the ties.

Group marks at one tied position into a centre e. Write

```text
Lₑ = tracks marked there,
Sₑ = all readers of that tied position in the clipped tuple,
Fₑ = Sₑ minus Lₑ.
```

A track in Fₑ continues past this place or is uncut.
It need not have the same response to a step as a member
of Lₑ. A physical name can have several distinct centres
on different tracks and also have other positions. Centres
of that one name have disjoint sets Sₑ. Centres of different
names may have overlapping sets Sₑ.

For each marked track its Sₑ can only shrink. At a split
all readers follow the same list of copies up to their
own clips. At a consumption only a reader with a first
emission at this very position remains tied to the mark.
A former nonreader has no position there. In particular,
if marks in a centre choose different children at a split,
the reader choosing the earlier child no longer reads the
later one. This strictly decreases at least one set.

Call an action with a strict decrease a **change**. There
are at most `n(n−1)` changes, by summing the sizes minus
one over the marked tracks. Between changes the sets
Lₑ, Sₑ are fixed. Call such an interval a stable part.
When a step consumes a marked name in a stable part, it
must first emit w there on **every** track of Sₑ for
each of its centres e. Thus all the consumed sets Sₑ
are pairwise disjoint at this step, even if several old
names were consumed. On every track except the consumed
Lₑ sets the clipped scan passes. These facts are about
an actual run. The calculation will guess finite witnesses
and need not guess this run.

## 4. Separating positions at the start of a stable part

Here is a useful way to cut a diagram. Choose at most n
distinct points and distinguish some of their numbers,
at least one per chosen point. Guess their whole joint
comparison. Each distinguished number is a centre e.
Use as Sₑ exactly the readers of that number on its
line in the point. Choose a nonempty Lₑ within Sₑ with
the Lₑ disjoint. Require that for each t in Lₑ all
other chosen points read on t are earlier. Clip t just
after this position and give it endpoint b. Allow the
empty choice of centres.

Take disjoint small neighbourhoods of all distinguished
numbers in order. No nondistinguished number of the
chosen points is in such a neighbourhood. Each neighbourhood
is replaced, on Sₑ, by

```text
one initial block at e       then a right line Rₑ on Fₑ only.
```

Use respectively the lower and upper halves. Cut each
track of Lₑ between the two halves. No other track will
use these two new lines. Retain all ordinary open intervals
**between** the neighbourhoods, including the end intervals,
up to the respective cuts. For the unchosen points use
the resulting restrictions of the input types with **all**
coordinates outside the neighbourhoods. This suffices
for a chosen finite tuple by making the neighbourhoods
small. Later blocks at e will be inserted after the initial
one, always before Rₑ on Fₑ and at the end on Lₑ.

For a chosen point a provide these types.

* Its **shadow** has each of its centres moved to the
  right line Rₑ on Fₑ and omitted on Lₑ. Its other
  positions use their ordinary intervals. Discard the
  empty type.
* For each of its centres e separately keep the point at
  e tied on Sₑ in the initial block. Use the shadow choice
  at all its other centres. Its positions outside Sₑ
  are called the **label** of this block.

All these point types are simultaneously available.
For a separate copy of a, place each distinguished number
in the chosen half of its neighbourhood. Lift the remaining
numbers respecting the original comparison. Different
distinguished numbers on one line have **disjoint**
neighbourhoods, so the choices of halves for one point
are independent. The lower half keeps its ties on Sₑ,
the upper half keeps only Fₑ after clipping. Hidden values
can always be chosen disjointly. This proves the promise
by the input diagram. It would fail for a choice of half
made independently by different members of the same Lₑ.

Let D₀ be the diagram on the ordinary intervals and the
right lines, with the unchosen types and all the shadows.
Write `R = P(D₀)`. R is available together with the initial
blocks. In applying the closure the other positions
are simply unselected. For each e a possible block letter
is a label B, a type on the lines of R outside Sₑ,
possibly empty, subject to the following condition.

> Put the tied number on Rₑ on Fₑ, with no position on
> Lₑ, and include B unchanged. The resulting shadow must
> be in R or empty.

This is a finite alphabet. No label at e uses Rₑ, which
appears only on Fₑ. A label **can** use Rⱼ for j different
from e. Each initial letter meets the condition.

A list of block words Uₑ, one nonempty word for each e,
defines a diagram. Use the lines and types of R and insert
successive block lines as above. For every block of e add
the type tied there on all Sₑ with its given label outside
Sₑ. Call this the raw diagram. Its closure P is the full
diagram. Empty words on the lines themselves are always
allowed. The block word specifies only the available
types, with arbitrary finite multiplicities.

For use in the proof, if only a subset A of centres is
kept, omit all block lines and types of the others but
keep R with **all** right lines. Write `D(A)` for the
closure of that raw diagram. In particular `D(∅) = R`.

## 5. Appending a block

There is a separate test for appending to each Uₑ.
It uses only that word and R. In `D({e})` try a step
with up to nk placements. Require the following.

* One selected point x has a tied position on all Sₑ
  in the **last** block of Uₑ. Its number there is the
  greatest selected on that line. On Lₑ all other
  placements are earlier.
* Every track in Sₑ first emits w at this placement.
  Every scan passes except that a track in Lₑ may
  stop there.
* Take as B the type of the first emissions of w
  outside Sₑ, with inherited numbers. Check the
  shadow condition of section 4.

B uses only lines of R, since all block lines here
are confined to Sₑ. Append the letter B to Uₑ.
The test includes all relative orders of the selected
positions and allows the point x to have positions
elsewhere. The first placement bound still suffices
since x makes first emissions.

### Soundness, including arbitrary joint orders

Assume the promise for the current raw diagram with
all the centres. We prove it again after the append.
Request a finite family of old raw points and points
in the new block. For each new point reserve its
shadow from R, putting the outside positions exactly
where requested. On Fₑ use fresh tied numbers on Rₑ.
On Lₑ this takes no room. These requests are disjoint
since the new points themselves were disjoint and
Rₑ has no outside readers.

Take the selected comparison for the append. On the
last old block choose the triggering number after
**all** retained numbers on that line. On every line
of R choose the whole comparison later than all
reserved numbers there. This can be done separately
on each line preserving all its ties and orders.
The comparison takes place in `D({e})`. It can be
realized together with the other requests by passing
closure on the full raw diagram. The same proof works
with added unselected lines. If intermediate passing
derivations need even later positions, those are used
before the append.

Perform the selected step. On Lₑ a stop is after
everything we asked to retain. All other tracks pass.
On Fₑ the new occurrence of w is after all retained
positions of the last old block and before Rₑ.
On each other reader of w the new position is later
within its line than all the requested shadow positions.
Split w into the required copies in the requested order
on Sₑ. Identify each copy with its reserved shadow.

* On Sₑ the copy wins. The shadow is absent on Lₑ
  and is later on Fₑ.
* Outside Sₑ the shadow wins, with exactly the desired
  comparisons, including its ties. A reader absent
  from the label sees neither.

This also covers an empty shadow. In particular one
does not have to realize independently ordered copies
by a simultaneous split alone. The shadows supply the
independence outside Sₑ. Delete unused names. This
proves the promise for all words built by the appends,
in any interleaving of the different centres. Applying
P proves it for the full diagram too.

## 6. Why the separate words suffice

Take a stable part from section 3 in a concrete tuple
represented by the input diagram. Use its actual marked
points and tied numbers in section 4. At each consumption
of a centre e we shall append one block to Uₑ. We prove
that these words work. Without this direction the
separate tests could lose a common step.

### Locating the positions

At entry the neighbourhood of e contains just the
marked position on Sₑ. Within this region, as the run
proceeds, apart from the current mark and its tied
readers there are positions to its left and on Fₑ
possibly to its right. They need not be read by all
of Sₑ. Nothing can enter this region except by descent
from a position there. Indeed every first emission
inherits its own position on each track.

While e keeps its current mark, allocate a block
to it. Put earlier siblings from splitting the mark
in that block just before the remaining mark. Later
siblings go to the right on Fₑ and are clipped off on
Lₑ. On a consumption the new tied position starts the
next block. Earlier positions remain in their old
blocks. In particular on Fₑ a new block is before all
surviving right siblings, even those created long ago.
All nonmark descendants on either side retain the line
of their parent occurrence. These conventions agree
with the ordered subdivision of section 3. Multiple
positions in a line can always use a common ordering
of the corresponding distinct subintervals, including
positions on different tracks.

For subsets `J ⊆ A` of the centres use this projection.

1. For e outside A suppress the whole region on Lₑ,
   and put the **whole** region in its order on Rₑ
   on Fₑ.
2. For e in A keep the earlier positions in their
   assigned blocks. Put the later ones on Rₑ.
   If e is in J show its marked position on Sₑ in
   its current block. If e is outside J omit that
   position on Lₑ and put it first on Rₑ on Fₑ.
3. Keep ordinary coordinates. Keep the ties inherited
   within each line and the order of distinct numbers
   in it. Use the same name at all its remaining
   positions.

These operations on the words keep prefixes. Indeed
the whole region of e on an Lₑ track is final there.
All the other regions on this track are disjoint
and earlier. On Fₑ moving to Rₑ preserves the local
order when the relevant block positions are omitted
or moved as prescribed. In particular even if an Fₑ
track ends at a different centre, it still sees its
whole e region.

**Induction assertion.** For every `J ⊆ A` each
nonempty projected point has its type in `D(A)`.
Take their joint orders as just specified. They are
disjoint. This gives a simultaneous family by the
meaning of the diagram. We need this assertion
separately for each projection.

At entry take the shadow of a marked name and
one initial block point for each of its centres
shown in J. Their minimum has the requested type.
The block beats the right line wherever shown.
For the unaltered outside positions one can take
all auxiliary copies later in their respective open
intervals than the shadow, preserving each type.
The same rule with an empty shadow just uses
the indicated block points. The other names
use the ordinary types.

At a split consider each child in turn. For a centre
of the parent retained in A, an earlier child wants
the shown choice for the old mark. A later child
wants the right choice. The child at the mark uses
the current choice in J. These choices for **one**
child can differ across distinct centres of its
parent, even when they belong to the same physical
name. By induction use the old projection with
exactly these choices. Within one centre all the
Lₑ marks follow the same child by stability. The
types for the different children fit together.
For each old tied number place the children in
order in its small interval, separating left and
right as prescribed. If the whole region is moved
to Rₑ, use that same order there. At the chosen
boundary the mark is after all the left positions
and before all the right ones. No coordinate of
another point has this number. Thus no comparison
within a needed point has been changed. Deletion
of a name with no mark is immediate.

### One step of the induction

Let E be the set of centres consumed. A selected
name carrying several centres consumes **all**
of them. For each `J ⊆ A` read the old projection
with the centres in E hidden, that is with `J∖E`
shown. Use the old placements at their projected
positions. All scans pass. The only possible
stops in the clipped run were at consumed marks
on their Lₑ tracks and those placements have been
omitted there. This gives in `D(A)` the new w
with all its consumed centres hidden, if nonempty.
Call this point z. Every first emission kept by
the projection occurs at its actual placement.
A prefix cannot introduce an extra emission.
The Fₑ positions of the hidden marks are at the
front of their right lines. All unselected points
keep their types. This proves the assertion when
E is empty.

For each e in E now read the old selection in
`D({e})` with just e shown. It passes except
possibly on Lₑ at the mark. On Fₑ it still sees
the mark and has the same first emission there.
If an Fₑ reader is clipped at another centre,
that clip is later. More generally, all tracks
of Sₑ reach the required placement. They cannot
belong to another consumed set Sⱼ. The selected
mark is latest in the current block on all its
readers. No position of that block has a later
number, by the left and right convention.
Take B from this selection as in section 5.

Its shadow is the result of the preceding passing
calculation with `A = ∅`. Indeed hiding e as well
drops the whole e region on Lₑ, where w first
appeared at its very end. On Fₑ it puts w on Rₑ.
It does not change any outside position. Thus B
is allowed. This gives all the separate appends.

Return to `J ⊆ A`. Use z and the new block point
for every `e ∈ E ∩ J`. Take their minimum. This
gives the required type of the new w, as follows.

* On a shown consumed centre its new block wins.
  Its own shadow is absent on Lₑ and to its right
  on Fₑ. Other new labels there also use only
  these right choices or have no position.
* On the remaining tracks the positions of z
  give the desired readings. Each contributing
  outside label comes from the calculation with
  all other centres suppressed. It can lack a
  coordinate that z has on a left block of Lⱼ.
  On Fⱼ it can have a coordinate on Rⱼ where
  z has an earlier block coordinate. Otherwise
  any coordinate it has is on the same line as
  the coordinate of z. It cannot have one where
  z has none. This follows directly from the
  three projection rules applied to the actual
  first emission.

Choose the auxiliary outside numbers later in
each common line than all corresponding z numbers,
preserving each label's own weak orders. The
new tied block numbers have private lines, one
per centre, with no outside positions of that
centre there. Thus the minimum keeps precisely
the desired ties and order type, including for
a w which acquired ordinary positions on older
blocks of several other centres. Use binary
minima when n ≥ 2. On a single track one contributor
attaining the minimum suffices. This proves the induction.
With all centres shown the full diagram covers
the clipped tuple and retains the exact tied
sets at the marks.

## 7. Computing all stable parts

The words in section 5 have finite alphabets, but
unknown length. Here we give the termination argument
for their generation, with the passing closure included
in the test for an append. Fix e, and fix the current
last letter a of `Uₑ = V a`. The base and the last
line are now fixed. There is one more common ordered
list of lines, those of V at e. We must compute
`D({e})` for **all** V.

### Marked finite words

Encode a single point type by the following data.

* Keep its coordinates and weak orders on the fixed
  lines, including the last one.
* Write V marking each letter whose line is used by
  the point. The mark records the nonempty subset
  of tracks there and their weak order on that line.

The finite data outside V and the marked alphabet
are finite because n is fixed. At most n letters are
marked. One such description covers all descriptions
obtained by inserting **unmarked** letters anywhere
in V, leaving the rest unchanged. This is sound for
availability. Any inference on the shorter list
still works when new unused lines are inserted.
This includes inferences with a distinguished last
line since it stays last.

Compute a basis for the covered descriptions as follows.

1. Initialize it by the types of R and the last block,
   with V empty. Include also a one-letter V for
   each possible earlier block letter, with that
   line marked by its tied type and the other
   coordinates given by its label.
2. For each inference of P take the finitely many
   premise descriptions, allowing repetition. Enumerate
   their order-preserving interleavings, permitting
   letters in different words to use the same line
   exactly when the underlying letters agree. Keep
   just the union of the used word positions, including
   the **unmarked** letters of the premises. Its length
   is at most the sum of the premise lengths. Guess
   the joint weak orders on all common lines with
   disjointness between points and the required
   comparisons in each. Execute the inference. In
   the resulting word mark only the coordinates of
   the output point.
3. Discard a description covered by one already
   available, and remove older ones covered by a
   new addition. Iterate to closure.

To justify step 2, embed each premise in an actual V
and take the union of the images. That is precisely
one of the interleavings enumerated. The only omitted
letters are unused by all these embeddings. The
inference on that union gives the same result on
the retained lines. Conversely each interleaving
allows all its premises together on that word,
and any extension by unmarked letters preserves it.
In particular the enumeration does not require
equal numbers for **different** points using one
line. This proves exactness by induction on finite
derivations.

Termination uses [Graham Higman's word lemma](https://doi.org/10.1112/plms/s3-2.1.326).
For clarity, pass to a subsequence with identical
fixed data and the same number of marks. Embedding
as a subsequence over the decorated finite alphabet
then preserves every mark. Any infinite sequence
of finite words over a finite alphabet has such an
increasing pair. Use the minimal bad sequence proof of
[Nash-Williams](https://web4.ensiie.fr/~renaud.rioboo/Calculemus03/Proceedings/final.pdf#page=121).
Choose, if possible, a
sequence with no increasing pair, each time choosing
a shortest next word admitting an infinite such
continuation. No word is empty. Take an infinite
subsequence ending in the same letter. Replace the
sequence starting with the first of these words by
the chosen subsequence with its last letters removed.
A pair within the shortened part would extend to a
pair before shortening, and a pair starting in the
old prefix would also work before shortening. This
contradicts shortest choice at the first replacement.
Thus the sequence of strict basis additions is finite,
since no earlier addition can cover a later one,
even if the earlier one has itself been removed.

### Append tests and finite diagrams

Repeat the premise interleaving with the tests of
section 5, retaining the underlying word and forgetting
the point marks after testing. For each possible next B
this gives a finite union of subsequence conditions on V.
No new coordinate of B uses V. The last block is
distinguished independently of V. Store V's subsequences
up to the maximum length used in any of these conditions
for all possible last and next letters. This is finite.
When appending, move the old last letter into the prefix
and update the stored set by appending it to each old
subsequence that fits, retaining all old ones as well.
This yields a finite automaton emitting the successive
block letters, starting with the chosen initial block.
Any generated prefix after initialization may finish.

Convert the possible lists to finitely many diagrams.
Use the strongly connected components of this automaton,
including an entrance edge for the initial letter.
Within a component use one block line permitting every
letter on an internal edge. For an edge to a different
component use one line for its letter. Take all paths
through the finite acyclic graph of components to a
possible finish, keeping the choices of edges between
components. An empty contribution uses no positions.
Make these choices independently for each centre.
Use the raw types for the permitted letters on their
respective lines, then apply P.

Indeed within one component a finite list of internal
edges can be visited in any prescribed order, using
connecting walks with no requested points. One edge
can supply arbitrarily many ordered copies of its
letter. Thus any finite raw family on the merged
lines lifts to some actual word paths, preserving
the joint ordinary comparisons. In the other direction
place successive old lines in disjoint ordered
subintervals of the single merged line. This retains
all ties within each line and all strict comparisons
needed for a finite derivation by P. In particular
the tied readers of a mark are unchanged. This is
the [component argument](tails.md#5-a-finite-description-of-all-outputs-of-a-word)
applied **before** the final passing closure. No
unbounded word length is searched.

## 8. A change of readers

At a split where marks diverge use arbitrary ordered
copies and then one prefix cut per affected track,
as in section 2. Each chosen child inherits precisely
the tied readers of that copy still visible after
these cuts. Both the cutting construction and the
choice of new centres on the resulting diagram are
finite. No bound on the number of copies is required.

There is a subtlety at a consumption. Giving w just
one line tied on **all** its readers can tie together
positions that were distinct. Then the decrease
argument of section 3 would no longer apply at the
next part. We give a finite construction which keeps
the separate ties even if we must perform more than
one operation to realize it.

### The selected comparison

Select a step and up to nk points with indices,
including the selected marked points, from the
diagram of the preceding part. Include the centres
E of all consumed marks in the choice below. It
suffices to guess the following finite conditions.

* Designate distinct numbers of the selected points
  as centres e with Sₑ exactly their tied readers
  there. Give each a nonempty set Lₑ within Sₑ,
  the Lₑ disjoint. On each track of Lₑ the selected
  position is last among the placements and first
  emits w. It can pass or stop. Every other scan
  passes.
* Let S′ₑ be the readers in Sₑ first emitting w
  **at that position**. Thus `Lₑ ⊆ S′ₑ ⊆ Sₑ`.
  The different S′ₑ are disjoint. Require a strict
  decrease for at least one e.

The first-index bound includes every marked selection
needed here. A point selecting the same index as an
earlier placement on every reader could not first
emit w at a mark. The choices in a concrete change
therefore fit.

### Construction

Perform the separation of section 4 using these
selected points. This time some selected points may
have no distinguished position. For them take the
ordinary point itself as shadow. Use the base R and
the initial tied blocks only. Keep the base on ordinary intervals and the
indicated right lines. For other coordinates
remember the ordinary comparisons of the selection.
In the choice with **all** centres hidden, give the
selected shadows their indices, omitting empty ones.
This is a passing selection. It gives a type z for w
in R, possibly empty. Indeed on Lₑ it omits the last
placement, the first emitting w, while on other tracks
it preserves the entire scan.

For each centre e separately repeat the selected
comparison showing only its own initial block.
This means using the type from section 4 for its
point and shadows for the others. All other positions
of the point are as in its shadow. This has the same
ordered scans as the hidden choice except for one
extra last event on Lₑ. On Fₑ moving this selected
position from the upper to the lower half cannot
cross another placement. Thus the result is

* a position of w at the block on every reader in S′ₑ,
* on the other tracks exactly the first emissions
  in z, at the same places in the comparison.

In particular a reader in `Sₑ∖S′ₑ` either sees no w
or sees it at another placement, possibly even later.
On a track in some other Lⱼ the final event was
omitted and no earlier event emitted w.

Output the base R, with one new block line on S′ₑ
at the former initial block for each e. Use a tied
type there with outside label the restriction of z
to the complement of S′ₑ. Apply the minimum closure.
The right lines used in z still belong to the old
base. On a reader of `S′ₑ∖Lₑ` the new block is before
the corresponding right line.

### Why this is simultaneous

Prepare all separate selections together as in
section 4. For each requested new block point
prepare a separate full copy of z if nonempty,
prescribing its outside positions and extending
the remaining positions disjointly. A tied number
used on `S′ₑ∖Lₑ` in z cannot also be required by
its outside label. It came from that very right
line at the selected trigger, and every reader
first emitting at that number belongs to S′ₑ.
Extra positions of z on the other right lines
do not cross a block on S′ₑ. Put the selected
ordinary and right numbers of each comparison
later than the reserved requests within each line.
Prepare the entire finite family before any stops.

Use the separate steps in any order. A stop on
Lₑ is after the retained base positions. No other
step needs a selected position there in this
block. The other steps pass on this track, and
their own new names have no required position
there. One seed at e suffices. Split it into
ordered copies and identify each with its
reserved copy of z. On S′ₑ the block wins, and
outside it the desired earlier positions win.
This realizes the full raw promise. The minimum
closure is therefore sound.

Conversely all unconsumed concrete positions
are retained by avoiding the chosen neighbourhoods
and taking the indicated clips. For the new concrete
w use the minimum of z and the new tied point for
every e. The new lines win exactly on S′ₑ. Choose
the auxiliary positions later in the ordinary and
right lines as before. All other positions of w
retain their inherited comparisons with the old
positions. Distinct centres stay distinct. No new
tie was imposed on the concrete marked occurrences.
This proves coverage at a change, including a
step with several consumed marks of a single name.

## 9. The finite calculation

On each ordinary interval, make any initial prefix
cuts needed for section 3. Compute a stable part by
sections 4–7, allowing no centres. Follow by zero
to `n(n−1)` repetitions of a change and another
stable part. For a split use the prefix option of
section 8. For a consumption use its selected
comparison construction. The search need not enforce
that successive arbitrary guesses have consistent
ancestries. Each individual output diagram already
has the simultaneous promise. On zero tracks do
nothing. This is a finite calculation. Every chosen
part starts with finite data, and all unbounded
closures within that part terminate by sections 2
and 7.

Soundness follows by realizing finite requests
backwards through the chosen diagrams, then printing
the indicated steps in their forward order. Erased
suffixes represent lower bounds under every further
filling. All operations use a single syntax for the
selected indices and the common names. Conversely
section 3 chooses a decomposition of an actual run.
Sections 6–8 preserve a representation of the concrete
clipped tuple at each boundary **with** the tied
readers needed for the next part. Hence the bound
on the number of changes applies to that single
concrete run, without counting the many steps which
may be used to reconstruct a different witness.
This proves the interval theorem.

### Example with a stop and a pass at the same place

Here is a small example of a stable step followed by
a strict change. Use tracks t,s,u, a common name a
and another name d′ read by u only after a. The
endpoints are b. Take a mark at a on t alone.
The other tracks are uncut. The first operation at
index 1 gives the following open probes with w fresh.

```text
t     w b
s     w z
u     w z
```

Thus the new mark has S = {t,s,u}, L = {t}. Copy
w twice in the common order. Follow the second copy.
The first can occupy the first new block. In another
operation place index 1 in the second copy and 2 in
d′. With v the new name take

```text
         1         12
t        v b       v b
s        v z       v z
u        z         v z .
```

The mark now has tied readers t,s. The same v has an
additional position on u at d′. The right choice for
the second operation omits its last event on t, and
gives positions on s and u. Its block beats that
right choice on s. On u the earlier reserved copy at
the ordinary position wins. For example, if the two
v copies on t,s must occur in opposite order on u,
choose their two reserved copies in the reverse order
on the d′ line. Splitting v alone would keep their
order the same. Giving t and s different orders
would be unjustified. Section 8 allows precisely the
required construction. Section 11 gives checks on
actual simply typed terms for these probes.

## 10. Back to matching

Use [the finite interface](dense.md#7-bounded-individual-steps-between-intervals)
at all live and special steps. That interface can
give a new name a single line tied on all readers
since the bound of section 3 starts over with each
ordinary interval. At the end choose at most r
points and try the finite unary implementations
from [the closing test](dense.md#8-decision-and-a-computable-bound).
One first constant per reader suffices. On a
positive decision recover a term as in section 9.
Expand implementations, undo dark erasures, restore
the actual global supplies, close the term and
normalize. For pure answers use [the ground
inhabitation check](source.md#bound-in-the-original-rules)
and replace the spare accordingly. For unrestricted
answers the same closing argument covers extra
variables and other atoms.

On failure return zero. On success let D be the ground
head depth of this actual long answer. With M ≥ 1
bounding the number of tests sent by one row to any
one child in the [original rules](tokens.md#2-a-smaller-kind-of-move),
return

```text
(q+r) M^D .
```

This is a computable sufficient bound on simultaneous
local returns in **some** original derivation. Each
descent multiplies the row count by at most M.
The computation has no depth guess on negative
instances. The smaller `n(n−1)` bound concerns a
different quantity, changes of tied readers in one
ordinary interval. For nested occurrences use the
[finite preparation](rows.md#3-removing-nesting-from-the-input)
where the needed alternatives are covered.

In particular allow any number of order-four transmitting
globals y of the form at the start, in addition to globals
of order at most three and those constantly b at d.
There is no inside restriction. Use [the reduction with
one unary side argument](shadows.md#8-input-family-and-return-bound).
At a path into c a transmitting side argument reduces
to a single word, hence to one new name in `y w C`.
For a side argument giving constant b before, replace
it and the continuation slots with positive exponent
by the indicated constants, requiring no new name.
The other paths contribute unary words and ground
operations. Keep the full source list. This proves
the stated hypothesis for this family. For k ≥ 1
the types S, `Sᵏ → o` and y have orders two, three
and four respectively. Abstraction over y has order
five. The use of arbitrary orders of indices is
essential. No assumption that c is used only once
enters the scan or the calculation.

## 11. Bounded checks and remaining question

Run [centres.py](centres.py) with `python3 -B centres.py`.

* For the example in section 9 take `C = S → S → o`,
  `y₁,y₂ : S → C → o`. Use `c f I` for `yᵢ f c` before,
  `c (K (f b)) I` on t with `K a = λx.a` and x fresh,
  and `c f I` on s. On u use `c f I` then `c I f`.
  The source `e a d′` gives `g (λx.a (d′ x))` before
  and `a b`, `a p`, `a (d′ p)` on the inside tracks.
  To test the construction keep a last v block with
  copies in their common order, omitting the optional
  earlier sibling. Use separate y₂ calls on right
  copies of w with earlier copies of d′ in any prescribed
  permutation, then the y₂ at the mark. On t the last
  stop overrides the hidden part. The first occurrences
  on s are in the block and on u are in the prescribed
  order. The program checks 40 probes and 99 open readings
  for every permutation of lengths one through four.
  Give the expected first letter H on each input and
  give the others Z there, with I before. It checks
  168 rows by two evaluators and 42 packed equations
  at J, including failures on u after deleting its
  first required shadow in selected examples.
* It compares the hidden and single-centre choices with
  the actual first-emission positions on 41,088 small
  four-track layouts with two consumed centres. These
  include 39,168 cases with a strict loss and 3,136
  compatible with a single selected name at the two
  centres. It checks the loss count for 490 splits.
* A separate comparison exercises the basis in section 7.
  There is one marked track and three outside tracks
  with private ordinary lines and all shadows. Use
  [the two-slot probes](blocks.py) P and A on the marked
  track. They first emit at 12, respectively passing
  and stopping. On each outside track forbid one index,
  emit when one index is present or ignore both.
  For the marked output only the two first placements
  matter. Extra outside placements can only violate
  a prohibition or add outside readers. For passing
  closure any such addition is already possible by
  minimum with an ordinary shadow. The append check
  compares the two-placement choices themselves.
  The basis code interleaves minimal words ending
  at their marked block. Direct closure uses actual
  probe tables on each fixed list. Five systems and
  1,700 lists of lengths one through four agree on
  7,960 sets of available types or next labels.
  The longest minimal earlier requirement has length
  three in these checks.

These tests cover parts of the proof. They do not
implement the entire decision or verify it in Lean.
An important use of the one-name hypothesis is that
there are no **additional** outputs at a consumed
mark which demand their own positions next to the
new mark. At a single placement lists of several
names could even ask for opposite orders. The proof
of separate appends needs further work in that case.
No general decision at J follows from this note.
