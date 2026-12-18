# Shared final positions, stops and simultaneous deadlines

**A stopping argument on words.** This is
work on [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9)
at J, following the
[separate payment calculation](separate_payments.md).
The problem there is to supply a particular
earlier choice before several deadlines at
once. The supplying step can itself create
fresh debts. We now allow the following
additional difficulties together.

* At the end require **one common tuple**
  of positions. Each unpaid debt can need
  those very positions in a different test.
* Allow stops that discard suffixes on an
  arbitrary set of tracks. Their number in
  an interval is unbounded.
* Compute the inputs that admit such a
  continuation. Use the same finite form of
  test on inputs as on outputs, so another
  interval can precede this one.

The result assumes a restriction on **new
gaps**. A gap can come from one selected
parent or from an initial insertion. It
may appear on many tracks, in different
orders among its siblings. Its parent
must be the same on all those tracks.
Several placements of the same index are
allowed. New **marks** need not have one
parent. Nor do several payments need to
use distinct slots or positions.

This is a mathematical result on the
interval problem specified below. It needs
a separate coverage proof to yield a
bound for a family of matching inputs.
In particular the one-parent restriction
is not automatic for the [word reduction](choice_words.md).
No general decision at J or Lean result
is claimed.

### Route

1. Trace the common positions and the
   last surviving gap of each stopped
   track backwards. Only boundedly many
   changes of their groups and readers
   are possible.
2. Between changes these distinguished
   gaps are persistent under an embedding,
   even at a stop. With those gaps named
   use the calculation with a single debt.
3. At a change we would like one joint
   move for all old debts. Merely requiring
   separate moves **of the same type** is
   not justified by persistence. Their
   new debts might need positions obtained
   in just one such move. We prove that
   separate moves suffice by repeating
   the move **just before** a final copy.
   This puts the extra deadlines no earlier
   than in the selected solutions.
4. Apply the calculations backwards.
   An auxiliary position chosen by a move
   at a change need not become another
   common position to trace. This is what
   keeps the change count finite.

## 1. The problem

Use n tracks, boundedly many labels and
the gaps and marks of the [earlier rules](separate_payments.md#1-finite-rules-and-unbounded-positions).
Each name occurs at most once per track.
A gap is a place available for use,
a mark is one outstanding debt. Their
readers are the tracks on which they
occur. Even names with no readers are
permitted. A step uses at most k
placements, in a common order at a
shared gap. A free split into two
copies can also be included, counting
one selection. Take k at least one.
Use a finite library of tables in any
order, with no bound on repetitions.
The following conditions specify the
scope of the argument.

### What a step can inspect

Its finite description specifies the
operation, all its indices and the
bounded lists of new names with their
labels. Allow at most c new marks.
The step sees the labels, readers and
orders of its selected gaps with all
their placements. It never tests the
absence or presence of an unselected
gap or a mark. It may have a finite
choice of outcomes on these data,
subject to the conditions below.

An old mark can be paid if its own
label, readers and comparisons to this
selection permit. **Moving a deadline
later on any track, or removing any of
its readings, preserves eligibility.**
Keep its label fixed. Each eligible
mark can be paid independently. New
marks cannot be paid yet. Old unpaid
marks retain their labels. For example
a fixed type and direction requirement
can apply even to a mark with no readers.
One slot must pass all the comparisons
of one mark in the [first reading test](choice_words.md#5-which-placements-can-pay-for-a-split).

### What a step produces

Before any cut, the output consists of
an initial insertion and the old lists
in order, with each selected gap replaced
by a block around its placements.

* Include a piece of the old gap before
  its first placement, one between each
  two and one after its last. Give each
  piece the old label and all the old
  readers before cuts.
* On a track an insertion inside a block
  occurs between pieces. Each new gap
  belongs to just **one** block across
  its retained readers, or just to the
  initial insertion. Its readers in a
  block are a subset of the parent's.
  This applies to gaps that serve as
  guards for marks too. The order of
  each block can vary by track.
* For a gap with no readers use a
  specified parent or count it as an
  initial creation. Use the same
  convention within any instance of
  a rule. Keep old pieces even when
  they lose all readers.
* A new gap in a block has either its
  parent's label or one of strictly
  smaller rank, with fixed ranks in
  `0,…,l`. For instance new gap labels
  can always be blank, while pieces of
  old gaps retain their old labels.
* New marks can be inserted anywhere
  among the new names, with their own
  incidence across blocks and initial
  insertions. Assume a mark in a block
  comes after its first residual piece,
  just as for gaps.

The step can **stop** on a track, keeping
only its initial insertion up to a stop
there, or the output through a stop at
a placement and its emissions there.
The trace through that placement includes
the piece before it. Stops never occur
in the unselected part. Unselected gaps
and unpaid old marks are simply copied
where read before a stop. Names losing
readers keep their labels, including
when they become invisible. The rule
on one parent only concerns the gaps
in the resulting output. It is enough
to check it on all bounded selections.
Order and support tests on retained
names use their actual readings.

### Prefix condition

Specify which tracks can stop. Other
tracks must pass. On a stoppable track
also permit keeping just a prefix,
through any gap or empty. Think of this
as weakening to a miss beyond the cut.
The choice of final test must respect
the prescribed endpoints. In particular
a track requiring an unchanged live end
can be declared passing. Make these
finite choices outside the calculation.

Require that, on shortening the input
on stoppable tracks to prefixes, a step
can be executed with the same syntax
and retained choices up to the shortened
ends. More explicitly,

* the whole original selection can be
  used, including at gaps losing readers,
  with the same labels, indices and
  placement lists;
* a surviving input prefix on a track
  computes its original output through
  that prefix, up to any earlier stop.
  This includes the initial output and
  all pieces and emissions at the
  retained placements. It does not
  change the output on unshortened
  tracks. One may then keep just a
  prefix as above;
* all new names are available with the
  same labels. Keep even those not read.
  An old payment remains valid with
  the shorter list of comparisons.

In this condition a choice involving
first indices on a shortened track is
of course recomputed for its retained
prefix. The step must not require
exposure of a particular later index
on that track in order to execute.
These properties hold, for example,
for independent dark prefix scans with
mandatory transmission on the other
tracks. An inner scan consulting an
outer track that always passes causes
no problem. With a bound on placements,
these conditions on tables involve
only finite tests. Leave formal places
for unselected occurrences between
selected ones when checking the cuts.

Use the following end convention.
After a stop or cut the last surviving
position is a gap if the track is
nonempty. A passing step on such an
input preserves this property. This
can be ensured by a gap after the last
mark in each inserted list. The proof
only needs the last position of the
**final** nonempty track that has
stopped to be a gap. It does not ask
that a shared gap be last everywhere.

## 2. Finite tests with common positions

Call a configuration without its marks
a layout. An embedding of layouts
preserves the gap labels, exact readers
and orders. Some gaps may be named as
distinguished. An embedding must send
them to their counterparts, preserving
all data. With one mark also preserve
its label, exact readers and comparisons
to the gaps in the embedding. An
**upward test** is a finite list of
such patterns. To pass, contain one
of them by embedding. The empty list
of patterns always fails. The list
containing the empty pattern is the
trivial test when there are no required
names.

Here is the format of a clause.

1. Name a bounded tuple A of distinct
   gaps, chosen once for the whole
   configuration. Specify their labels,
   readers and orders.
2. Require an upward test G on the
   layout with A named.
3. For every present mark m, require
   an upward test P on this same layout
   with A and **only m** named.

In 3 require also that the truth of P
is preserved on moving m later or
removing readings as in section 1.
We call this the deadline condition.
Thus the test can require an earlier
gap on every reading of m. It cannot
require a strictly later gap that
would be lost on delaying m. The
condition is decidable on a finite
list. Check all weakenings on the
patterns themselves, then use the
embeddings. Relative to the image of
any such pattern these are all the
possibilities.

Take a finite disjunction of clauses.
The problem is **backwards**. Given a
test of this form for the output of
a finite interval, including length
zero, calculate such a test for the
input. A suffix may already have been
compiled into the output test. To
require every mark paid, for example,
take P always false, G trivial and no
named gaps.

### Ambient class

Use the [trees of bounded degree](separate_payments.md#4-a-finite-block-test)
on the gaps. Fix a degree d sufficient
for the inputs, at least two and large
enough for a block of any step and for
all initial insertions with one further
child. At an internal node each track
may have its own permutation of the
children. The order observed at the
leaves ignores missing readers. Empty
supports are allowed. There is no
restriction on the positions of marks
among these leaves.

Replacing selected leaves by blocks,
putting a new root over the initial
insertions and previous tree, or
removing readings at cuts preserves
this class. The bound d never increases
inside the interval. Membership is
decidable by enumeration of trees
without unary nodes. The class is
closed under deletion of arbitrary
ordinary gaps. With a fixed bounded
number of distinguished gaps, label
their leaves individually. With at
most one mark add its comparisons
on the common tracks to every leaf.
This gives the same well-quasi-order
under embedding as in the earlier
proof. Requirements that a particular
distinguished gap be last among gaps
on some tracks are hereditary when
ordinary gaps are removed. We impose
the corresponding condition on a
single mark there too.

**Theorem.** Under section 1 the
backwards problem on this class is
decidable and its answer can be
written in the given format. It is
exact on the specified inputs. Hence
for any concrete input there is a
computable sufficient length bound.
One can take zero for a negative
answer and find a run by enumeration
after a positive answer.

## 3. The bounded changes

Fix one final clause naming a tuple
of `a` gaps.
Use a successful run with these names
chosen. We first explain a bounded
decomposition of this run. This step
uses the [last-position argument](common.md#2-decompose-a-concrete-interval).
A mark here always means a **debt**.
We call the points used for tracing
**tokens** instead.

On each track that ever stops or is
cut, follow its final last gap back
to its ancestor at each time. Use the
parent gap on the same track for a
new gap in a block, the old gap for
a piece and the unchanged gap for an
unselected name. At an initial
insertion start the trace with that
insertion. Keep just the prefix through
the traced gap at each time. Before
its birth keep the empty prefix. If
the final track is empty keep the
empty prefix throughout. A track with
no stop or cut needs no trace.

These choices are possible even
simultaneously. At a gap already
traced at the input of a step, the
output needed through its chosen
child depends on no later input.
The same is true through an initial
creation with empty input. Apply
the prefix condition. In particular
we can drop comparisons for marks
at the deleted readings, while still
making the original payments. Nothing
has been deleted from the final
layout or the final readings of the
marks. Treat the initial projection
as a permitted prefix weakening.
If a track has an endpoint flag
indicating a required pass, only
allow projection on tracks for
which that weakening was allowed.

We now have **end tokens** for the
nonempty traced tracks. At each time
they have a last gap or have not
yet been born. Every track projected
to empty remains so until its end
token is born, if ever. In this
projected run also trace the a final
distinguished gaps backwards. Trace
the **whole name** by its owner in
each step, including for gaps with
no readers. There are at most

```text
b = a + n
```

tokens. Several tokens can be on
one gap. Trace co-located tokens
together backwards. In particular
an end token on a track and any
other token at the same gap use
the same parent. This uses the
one-parent hypothesis.

Call the occupied gaps D. Retain
the token identities, the partition
into these gaps, all their labels,
readers and orders, and the indicated
end conditions. This finite information
is a description. There are at most

```text
b(1+n+l) + b(b−1)/2
```

steps with a change of description.
Indeed each token is born at most
once, loses at most n readers and
can drop rank at most l times. Two
tokens once present and separate
cannot coalesce. The order between
separate occupied gaps on any
common reader cannot change, since
their blocks stay in order. If no
token is present the same statements
hold with the empty description.

Thus it suffices to try finite strings
of descriptions with a single step
between consecutive different ones.
In each description allow any number
of stable steps. Impose these rules.

* Trace every token in D to its
  selected successor. A new token
  in the middle of the run must
  start at an initial insertion.
  At interval entry any token may
  already be present. At exit all
  prescribed tokens must be present.
* On an end track with a present
  token keep through its successor
  exactly. With no token yet, keep
  nothing until birth. Tracks declared
  empty throughout stay empty.
  All untraced tracks pass.
* Allow only actual steps and the
  indicated weakenings. On a traced
  track the output must reach its
  prescribed last gap before stopping.
  Orders, labels and incidence of D
  must be as specified before and
  after.

All checks concern the selected
gaps, D and their bounded lists of
children. In a stable part a new
occupied gap may replace the old
one, but it has the same readers,
label and token group. Among gaps
and marks already present, nothing
is cut off. Indeed each input end
gap is last on its end track, and
each retained successor is in its
block. This holds at a change too,
once the initial projection has
been made. An empty projected
track has no old readings to lose.

Two closure facts will be useful.
Lifting a step to an embedding
preserving D still works. Extra
old names never block the required
prefix, since the designated end
gap is already last in the larger
configuration as well. And after
a stable step the old gaps, with
D, and the unpaid marks embed in
the result. Use the distinguished
successor for each D and one whole
piece for every other old gap. No
undistinguished block can suffer
a cut. On any track with a cut in
a block its owner carries the end
token.

## 4. The calculation with D fixed

At either boundary of a fixed
description keep a pair G,P of
section 2 on configurations with
these named gaps. Use the actual
ambient class with the specified
ends. It is enough to work with
one such pair at a time. There
is no new shared existential choice
inside a pair. A disjunction over
pairs must be taken **outside** the
universal test of all marks.

For a stable part compute its
backwards effect as follows.

* To reach G, require a finite run
  to G with all new marks paid or
  satisfying P there.
* For just one old mark, require a
  finite run where this mark and
  every new mark are paid or satisfy
  P at the end. Do not also require
  G on each such run.

Ask the first question without old
marks and the second separately for
each one. These questions are exact
together. Project an actual run to
each question in one direction. In
the other, replay the runs successively,
using the embedding with D after
each step. Respect all payments of
that run. When a run finishes, every
unpaid mark from its part satisfies
P. This remains true through later
runs by the same embedding. Finish
with the run for G. The proof is
[separation](separate_payments.md#2-separation)
with a choice to leave debts satisfying
P, and with D moving to its specified
image.

For each sort compute the least closure
from its terminal test, G or P. After
one legal stable step ask separately
for each of at most c fresh debts.
Retain the old question too, unless
it was a debt paid here. Projection
of a suffix and the preceding replay
prove correctness by induction on
run length and proof depth respectively.

The calculation with a single mark
preserves the deadline condition. For
a later or less widely read mark,
follow the same run. If a payment
was used it still works. If the mark
was retained, old positions still
occur in order through insertion
into gaps, so the terminal P still
works. On end tracks compare only
positions satisfying the prescribed
end conditions. A move beyond an
end in the **original** input becomes
deletion of that reading at the
initial projection.

The two upward tests are computable
by [finite predecessors](separate_payments.md#effective-predecessors).
If B bounds the current basis sizes
in gaps, enumerate states with at most

```text
b + k + (c+1)B
```

gaps, including D. Retain D, all
selected positions and the parents
of pieces used in embeddings of
the premise patterns. Insertions need
no additional parents. This proves
sufficiency of the count. Test only
admissible configurations, and delete
dominated patterns within the same
sort. The initial bases are obtained
similarly by naming D and retaining
terminal patterns that occur in the
class. The well-quasi-order proves
termination as before. The only
remaining question is how to pass
a change of description without
naming more positions that must be
traced through the preceding part.

## 5. One change with many old debts

Fix a change from D to D′, and one
pair G′,P′ required at the output.
Fix the **type** of a step across it.
Include in the type the following
finite data.

* Specify the table entry and label
  data. List the selected gaps abstractly,
  identifying exactly which are in D.
  Give all orders, readers and placements
  relative to one another and D.
* Specify the outcome in each selected
  block and the initial insertions,
  with all the shared names, stops,
  token successors, births and cuts.
  Specify the insertion sites and labels
  of every fresh mark. Give the labels
  and retained supports of all resulting
  pieces, even empty ones.

Do not choose the actual positions of
the selected gaps outside D yet. Call
those selections auxiliary. Let **basic
success** for a realization of this
step mean that G′ holds and all its
new marks satisfy P′. Evaluate G′ on
the output layout and P′ separately
for the new marks there. They can in
particular be paid within the suffix
already represented by P′.

Try these two tests on the input.

* G asks for a realization of the
  given type with basic success.
* For each m, P asks for a realization
  of this **same type** with basic
  success where m can be paid by
  the step or satisfies P′ afterwards.

Both are computable upward tests. For
an output basis bound B use at most

```text
b + k + (c+2)B
```

input gaps by the deletion argument
of section 4. The two additional
patterns count G′ and the possible
test of m. The deadline condition
holds by the same argument. Take the
disjunction over types outside the
test of all marks. Every genuine
one-step success passes these tests.

### Why they suffice

The converse gives a run with **some
additional stable steps before this
change**, which is exactly what the
backwards calculation needs. In
particular the tests alone would
not in general justify one single
step at a specified time.

Choose a successful basic realization
R. For each old mark m choose a
realization Rₘ witnessing its test.
Use the same original input as
reference throughout. Do the following
for all m in any order.

1. Repeat Rₘ at the current image of
   the original input, paying just m
   if its witness pays it. Keep all
   previously ignored marks ignored.
2. At a selected D gap keep the
   **first** residual piece as the
   new D gap. Where an end token
   occurs, clip through this piece.
   On every previously empty cut
   track keep nothing. With an
   unselected end gap keep through
   that gap. Do not yet make the
   change of description.
3. Elsewhere retain the output.
   For the next repetition the old
   gaps in D use the just specified
   image. For every selected auxiliary
   gap use one of its residual pieces
   consistently as its current image.

Finally use R itself, making the
prescribed change with the actual
new D′. These are all legal actions.
The lifting of the table entry
preserves the comparisons of the
selected gaps and D. With an
occupied input end gap the step
reaches its first piece because
it was able to reach the chosen
successor. An earlier clip through
the first piece is allowed. An
auxiliary block is never clipped.
Every piece chosen for the image
of an old gap has the original
label and readers. All old marks
still present keep their comparisons
to this image. In particular any
payment of m tested in Rₘ is legal
in its repetition.

It remains to verify the **unpaid**
marks, in particular the debts
created in the repetitions. There
is an embedding of the gap layout
of R into the final layout, using
the last action on the chosen
pieces. This proves G′ and P′ for
the new marks of R. We give a
different embedding for the output
layout of each Rₘ, always respecting
the **same** D′.

* For blocks of D use their outputs
  in the last action R. For initial
  creations also use R. This is
  possible because the whole type
  was fixed, including the identities
  of the D gaps, and because every
  new gap has just one owner. In
  particular all new token sites
  are represented this way. A new
  occupied gap inside an auxiliary
  block would have required its
  parent to be in D.
* For auxiliary blocks of Rₘ use
  their outputs in the actual
  repetition of Rₘ. Follow any
  whole piece if used again. For
  all other old gaps outside D
  use their maintained images.

All these choices give distinct
gaps of the required labels and
readers. For an unselected old
gap in Rₘ that is selected by
some other repetition, its image
can be chosen inside its old
block. A block of one original
gap always stays separate from
a block of any other. The relative
orders of the chosen gaps are
therefore as required on every
track, including between the two
kinds of blocks. All initial
creations from R precede every
old block. If m was not paid it
has unchanged comparisons to
this embedding. Its P′ follows.

Consider a new mark of the
repetition of Rₘ compared to the
corresponding mark of its witness.

* In an auxiliary block it has
  the original position relative
  to the embedding.
* In a block of D the repeated
  occurrence was placed **after**
  the first piece. The entire
  final expansion of that piece
  is earlier. Thus this occurrence
  is no earlier than required,
  or its reading was dropped by
  clipping through that first piece.
* An occurrence in an initial
  insertion is now after all the
  initial insertions of R, or it
  was dropped on an empty track.

These are comparisons to the image
of the witness layout. They hold
even for a fresh mark occurring in
different kinds of blocks on
different tracks. No new reading
was added. Indeed any extra cut
is earlier than or equal to the
one in the witness. Apply the
deadline condition of P′.
Formally, restrict the final
layout to the embedding just
specified, weaken the readings
of this mark there, then lift
the test to the full layout.
This proves P′ for all remaining
marks and completes the argument.

### Why the order of the repetitions matters

Putting a second copy at the
right-hand piece of D **before**
the final action still requires a
choice of where that final action
takes place. It must be to the
left of the delayed readings. If
one simply did the action repeatedly
from left to right, a fresh debt
might need the eventual D′ gap
earlier on every track. The first
copy's deadline could be too soon.
The initial insertions are another
reason to finish with the common
copy. The argument makes no
assertion for insertions appended
at both ends.

## 6. Completing the algorithm

At the end name all the occupied
gaps, including the end gaps, in
the final clause for A. Enumerate
overlaps and relative orders and
check the end conditions. To refine
a pattern to a larger distinguished
tuple just enumerate the unions
of those names with the pattern.
This is an upward test in the
chosen description. Its deadline
condition follows from that of
the original test.

Compute backwards through every
guessed string of descriptions.
Use section 4 in the last one.
For each change first use section
5 and then section 4 in the
preceding description. At the
left boundary we have finitely
many clauses on the projected
input with its initial D. They
give exactly the required decision
after taking the disjunction.
In the soundness direction the
extra repetitions produced at a
change belong to the preceding
stable part. In the coverage
direction no extra repetitions
were assumed in the given run.

Finally undo the initial projection
in the **test**, not in a printed
schedule. Guess the at most b
occupied input gaps by their
original labels, readers and
orders as well as the projected
ones. On a projected track retain
through its indicated gap, or
nothing on an empty track. Check
all distinguished data. An ordinary
gap's retained support is determined
by its comparisons to these named
gaps. Compute G and P on the original
input by enumerating their possible
preimages. For each pattern keep
just its gaps and the distinguished
ones, and its single mark if present.
Projection commutes with removal
of any other names. Thus these
are effective upward tests on the
original layout. If a deadline
moves later it either still moves
later or is no longer retained.
This proves the deadline condition.
There is no requirement to choose
a shared image for the auxiliary
parts of two different patterns P.

This proves the theorem. The use
of a single final D′, even when
there are arbitrarily many marks,
is essential to the bound. Merely
tracing every selected auxiliary
gap backwards through a change
would add new common positions
and would give no valid count
by section 3.


## 7. A small family checking the change

For example use two auxiliary gaps with
this input on the first two tracks.

```text
X₀ p₀ q₀ X₁ p₁ q₁ D
X₁ p₁ q₁ X₀ p₀ q₀ D
```

Select D and one X. Pay p marks if
the chosen X is earlier on every
reader. Require an output B in the
selected X block earlier than each
surviving q on all its readers, and
a common A in D. A step gives A and
a fresh deadline that needs that A
before it. It cannot pay the other p.
The auxiliary choice for the two
old pairs must differ in a **single**
move. However both auxiliary blocks
can contribute B's after repetitions
while all the fresh deadlines can
use the same A. Use the leftmost
D piece each time and end with the
common A as in section 5.

The [checks](shared_positions.py)
include this example and vary the
order and the presence of p,q on
the two tracks. Use one to three X
gaps, a third track with D followed
by another gap and a fourth initially
empty track. In the code upper-case
letters are gaps, lower-case letters
are marks. Insert V at the front
with a further debt requiring the
common V. One new debt s even occurs
in D, an auxiliary block and an
initial insertion on different tracks.
A gap with those occurrences would
violate section 1. Some tracks can
be cut at the indicated successor
of D, or start empty and retain
only the last initial insertion.

Run `python3 -B shared_positions.py`.
The script checks all orders of
the repetitions in this family,
then a last action selecting X₀.

* All 8,088 runs meet the final tests.
  In 3,136 of them no single move of
  the type meets those tests.
* The comparison to the separate
  witnesses checks 227,316 retained
  readings of new debts from the
  repetitions. Of these, 155,532
  move strictly later relative to the
  indicated gap embedding. Another
  35,892 readings are lost.
* For a negative control, repeat on
  the **last** pieces of D, keeping
  the final action there too. This
  puts an earlier fresh debt before
  the required common A on track
  three. All 8,088 controls fail.

These are insertion and comparison
tests of section 5. They do not run
the full predecessor procedure or
test a lambda term. The next issue
is compiling bounded changes of
the actual word problem, including
tests that depend on sharing a
filling between children, into the
two kinds of upward test.
