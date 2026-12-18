# Deciding one payment at a time

**An order-five calculation for [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).**
In the [problem with choices](choice_words.md)
a single earlier call can have to meet
several deadlines. It can introduce more
choices due at other positions. The
number of choices simultaneously waiting
has no given bound.

Here is a decision for such a calculation
in a persistent interval with the block
condition in section 4. Every step leaves
all old places available. One step can
create several new requirements, each read
on any number of tracks. No acyclicity
of the requests, bound on the depth of
requests for requests, or agreement of
the track orders is needed. In particular
two new positions at a given place can
have opposite orders on two tracks.

1. A list of outstanding choices is
   equivalent to **separate** questions
   from the same available places, one
   question per choice. This still
   compares all deadlines for that
   choice at once.
2. To ask one question we can erase the
   identities and positions of earlier
   obligations, keeping just their free
   places. A positive answer is generated
   by a rule with a bounded number of
   positive premises. The rule may have
   to retain the original question as one
   premise while adding new ones.
3. A backward calculation then terminates
   for the stated layouts of the places.
   The proof gives a computable bound
   with an actual schedule of bindings.

The separation applies more generally
than the termination argument. It builds
on the [separate calculations for a single
line](one_line.md), the [rule of first
readings](choice_words.md#5-which-placements-can-pay-for-a-split)
and the [order argument with bounded blocks](blocks.md#4-termination-with-blocks).
This is an ordinary proof about finite data.
It treats one part of the stopping problem
at J. It is not an unrestricted return bound
or a Lean result.

## 1. Finite rules and unbounded positions

Fix n tracks. On each track we have an
ordered list of distinct names called gaps.
A gap can occur on several tracks. Its
support is the set on which it occurs.
Require nonempty support for now. Each
gap has a label from a finite alphabet.
Reading order is left to right and can
differ by track.

Also allow marks from a separate set of
names, interspersed in the lists. Each
has a label from a finite alphabet of
requests and occurs once on each track of
its support, nowhere else. The positions
are deadlines. Marks do not provide gaps.
Instead, when a choice has its own gap
immediately before it, include that gap as
a **separate** name shared on the same
tracks. It is not lost on paying the
mark. The order of two marks never
affects the test on either of them.

### An operation

Use a finite collection of tables. For
one step choose a table and at most a
fixed number k of placements, each in
a gap. A placement has a slot index of
this table. Several placements may be
in a single gap. Order them there in
one list common to all its readers.
Each index can be used more than once.
Give the table

* the labels, supports and orders of the
  distinct selected gaps on all tracks,
* their placements in order, and
* nothing else about the configuration.

In particular legality of the step does
not rely on any absence among **unselected**
gaps. The table may reject or give any
of finitely many outputs. It may inspect
all the first occurrences of the indices
and all their relative orders. We assume
a computable bound c on the number of
new marks.

* Split a selected gap around its placements,
  retaining a gap with its original label
  and support in every intervening piece,
  including the two outside pieces. Copies
  of a piece have the same name on all
  its tracks. At the placements insert
  bounded lists of new gaps and marks.
  Every new name has a specified label
  and at most one position on a track.
  A shared name can be inserted at
  different placements on its tracks.
  One may also put a bounded number of
  new names at the ends of whole tracks.
  Unselected gaps and all old marks stay
  in order on all their tracks.
* Pay any subset of the eligible **old**
  marks of the input. Eligibility depends
  on the table entry, the mark's own
  label and support and its comparison
  with the placements on its tracks.
  In particular one can require a slot s
  of the right type and directions with
  the first s strictly before the mark on
  all its tracks. This is a single s in
  this step. The same s can pay several
  marks. There is no capacity limit.
* The new marks cannot be paid in this
  step. Future steps may use the new gaps.

One can always hide a paid mark or keep
it as an ignored position to discuss the
order. A gap can be split into two adjacent
copies with the same label without other
changes. This too is an allowed table.
There are no compulsory deletions or
resets of gaps. We call this persistence.

The question is whether all marks can be
paid in a finite run. Optionally require
also a final layout of a bounded number
of gaps, with their exact labels, supports
and orders, **as a sublist** on each track.
The same injection of gap names must work
on all tracks, with any extra gaps ignored.
Allow a finite disjunction of such tests
including the empty test.

### Why first readings give these rules

In a passing part of [the word reduction](choice_words.md#the-problem-on-words)
keep the presently available unary sites as
gaps. A chosen occurrence of a branching
variable in a split is a mark. Give it its
profile on the current colours. The optional
prefix at this very occurrence is always a gap.
A name in the outer and inner words at an
input has the same filling on both, as does
a name in several inside words. An operation
uses the [one-child scan](paired.md#2-a-single-continuing-child).
Fix the inputs, active words and endpoints.
For this application we require passing
on the outer words including the inside
words, and successful transmission on the
inner words.

Let the maximum number of slots be r.
Splitting around at most nr placements
suffices by first readings. The gaps
created between placements are arbitrary
words in the remaining variables, possibly
empty. Each operation side contributes a
bounded number of new gaps and marked uses
as in [the side description](choice_words.md#3-small-descriptions-of-the-sides).
At a side split we can choose the intended
directions on **all** colours in advance,
and use its own letter as mark. A passing
scan carries unselected letters through
in order. It inserts first emissions of new
letters at the relevant places. No scanning
test needs to know the identities of the
remaining older letters. One may keep
distinct sites distinct until their eventual
bindings. For the two words of a before
colour keep readings on both, including
letters common to them. If a new emission
on the inner word repeats a reading on
the outer, its additional occurrence has
no effect once the outer letters pass.
Use one fixed scan convention throughout.
In particular when carrying a separate
gap and its mark, keep the same first
occurrences on each track for adjacent
copies. Do not remove from the inner
word just the gap of such a pair because
it was also read on the outer word.

Give each marked letter the prefix gap just
described. When carried through steps that
gap can always be kept next to it as the
last of several pieces. A selected mark
itself can be left out of the scan by the
[diagonal insertion proof](choice_words.md#5-which-placements-can-pay-for-a-split).
This uses an extra occurrence with the
same index in its gap, thinned if another
occurrence already precedes it everywhere.
On printing, restore the paid index at
the split. An index assigned to an optional
gap uses the diagonal. Empty gaps print I.
Unread site letters with no further tests
can be removed. With this convention the
rules are exact for the indicated interval
with an end condition of section 1.

This use of persistence assumes a fixed
operation library available in any order.
For example a choice of one particular
final supply of p cannot be repeated
merely because it is useful to two marks.
Bounded changes of the alphabet, tests
relating the fillings of different sites,
and suffixes lost at stops have to be
accounted for when extending the result.

## 2. Separation

Call a list of gaps with no marks F. We
say a configuration embeds in another if
it injects the gap and mark names into the
respective kinds of names there, preserving
labels, exact supports and the order on each
track, including between marks and gaps.

**Lifting.** A step can be repeated on the
image of an embedding, paying the same marks
there. Ignore every extra name. Match the
split portions and the insertions in the two
outputs directly. This gives an embedding
of the outputs if only the specified marks
are paid. Legality, the list of new marks,
and the eligibility of a matched mark
depend only on the preserved comparisons.

**Persistence.** The gaps and unpaid marks
of the input embed in the output. Use any
one residual piece for each split gap, with
one choice across its readers. This also
preserves the relative positions of all
ignored marks.

**Lemma.** For a configuration with gaps F
and any finite list of marks, ask the
following separate questions.

1. For each mark m, retain just m at its
   positions relative to F. Can this one
   mark and all new marks be paid?
2. From just F can the final pattern be
   reached, paying all newly created marks?

There is a successful run with the final
pattern exactly when all these answers are
yes. Omit 2 for the empty final test.

**Proof.** In a successful run leave out all
but one old mark, or all of them. Ignore the
payments for removed marks. This has no effect
on any placement or payment that we retain.
In the other direction perform the successful
runs one at a time. By persistence an image of
the original gaps and remaining marks always
exists. Lift the next run at that image.
New names of a replay are fresh, including
the names of the calls whose slots it uses.
Every new obligation it creates is paid by
that replay. Keep all the old marks for other
questions unpaid. A final replay reaches the
required pattern if necessary.

The proof is also valid for several final
pattern requests, each prescribing orders
*within* its own list. Use the lemma for
separate requests only when no comparison
is required **between** those lists.

### Two uses of one place

The separability is across marks. It does
not split one mark into independent tracks.
For example suppose slots read in one gap
must occur in a common order on its two
tracks. A table offering the paying slot
only if it follows another slot on track
one and precedes it on track two cannot
use that gap alone. Two independent orders
on the gap would give a false positive.

Conversely, two marks may both need the
same gap on opposite sides of some future
emission. After a first replay this gap is
still available as one whole piece on all
its readers. Use that piece consistently,
ignoring the intervening emission. No
comparison to the other replay's new slot
is required for the second mark.

## 3. Computing the separate questions

Use two sorts of state.

* A state with one named mark asks for
  payment, including all newly incurred
  payments.
* A state without a mark asks for the
  final pattern, also paying all newly
  incurred marks.

The terminal states are the states without
a mark already containing the final pattern.
A terminal *test* may ignore any number of
extra gaps. One can use the trivial terminal
test in the second sort if only payment is
of interest.

Use this rule for a step of section 1.
In the successor, ask the single-mark
question separately at each **new** mark.
If the current question has a mark, pay
it if eligible. If unpaid keep it as a
further single-mark question on the
successor gaps. When the current question
is for the final pattern keep that question
on those gaps as well. A step paying the
only mark with none added has no premises.

Take the least closure from the terminal
states. By induction on run length every
positive state occurs. In the induction
step project the suffix onto the separate
questions. Conversely induction on a
finite derivation and the separation
lemma give a finite successful run.
Its length may be larger than the depth
of the derivation.

### Effective predecessors

The closure stages are upward under the
embedding in section 2, by lifting. Keep
a finite basis of states for each stage.
For now assume we work in a decidable
class of states with these properties.

1. It is closed under deletion of gaps
   and omission of a mark, and under
   taking the single-question successors
   of any allowed step.
2. Under embedding, every infinite sequence
   of states of the same sort from the class
   has an earlier member embedding in a
   later one. This is the well-quasi-order
   property.

We only require this for states with at
most one mark. Membership of an initial
problem means that its separate questions
are in the class.

If B is the largest gap count of the
current basis, or zero with no basis
elements, it suffices in taking one step
backward to try at most

```text
k + (c+1)B
```

old gaps. Count k as at least one when
admitting a free split. Indeed fix an
instance of the rule. Choose a basis
embedding for each of the at most c+1
premises. Retain all selected gaps and
the parents of the old pieces used in
these embeddings. An inserted name needs
no extra gap. Keep the old mark when
present. Dropping all other gaps leaves
the step legal and the eligibility test
unchanged. Every ordering needed by a
premise is still present in the new
successor. This proves the bound even
when the images for different premises
overlap.

There are finitely many such trials up
to renaming. Add the successes and remove
dominated elements, retaining one when
equivalent. For the initial basis,
take the prescribed terminal patterns
belonging to the class. No omitted
pattern can embed in a member, by
closure under deletion. At any strict increase of the
upward set some newly covered state was
not above any state covered earlier. An
infinite sequence of such choices would
contradict property 2. Equality is decidable
by the two finite bases. Hence the calculation
terminates and produces the exact answers.

Store a producing step and the indicated
embeddings at each new entry. For a yes
lift the derivations to the actual state
and use section 2 to obtain a schedule.
For example if H is the last strict stage
starting with stage zero for terminal states,
take

```text
a₀ = 0                  aᵢ₊₁ = 1 + (c+1)aᵢ .
```

For m initial marks each successful instance
has a schedule of length at most `(m+1)a_H`.
The extra one permits the final test.
This is a bound on this interval, not on
the number of rows of the original matching
instance.

### Without property 2

On the unrestricted finite layouts the
same rule and predecessor bound still
compute each stage. If equality occurs
between stages it certifies the answer
for all layouts of those tracks. A positive
answer is always witnessed at a finite stage.
No termination inference from a long succession
of similar bases is justified.

## 4. A finite block test

Here is one way of obtaining both properties,
including when the position of a new mark
on one track is made at a different placement
from its position on another track.

Perform the following test for each allowed
entry. **Forget the marks**, old and new.
Retain all resulting gaps, even gaps paired
with new marks. Give the output pieces of
each selected gap their old owner. In each
interval between successive selected gaps
and at the two ends put a formal place
on that track, representing the unselected
old gaps that might occur there. Do this
even for potentially empty intervals.

Assign each new gap either to a single
selected old gap or to the outside, using
one assignment across its tracks. Require
the following.

* On a track all pieces owned by an old
  gap lie in the block of that gap, and
  occur only on tracks of that owner.
  In detail, remove the outside prefix
  and suffix, write the successive owners
  of the gaps and formal places, and
  coalesce adjacent equal owners. The
  result must be the original list of
  selected gap names and formal places.
  Each formal place is its own owner.
* Outside names occur only in the removed
  prefix and suffix. A shared outside name
  may occur on opposite sides on different
  tracks. No ordering between readers in
  a block is required.

The test is finite. With every old piece
retained one can simply put every new gap
located at a placement in the block of
its selected parent, provided that the
parent is the same on all its readers.
Multiple occurrences of the same index
in one old gap are harmless. New marks
can be at any of the indicated insertions,
including when the deadlines are made
by several different parents. A required
guard with these same readers must itself
satisfy the gap test.

### The class

Use the [bounded-degree trees](blocks.md#4-termination-with-blocks).
Each leaf gives one gap with its label and
support. At a node each track reads the
children in some permutation, recursively
omitting empty readings. Put a computable
bound d on the branching degree. Include
the empty tuple. Take d at least two,
the number of initial gaps, and one plus
the largest number of output pieces and
new gaps in any of the finite entries.
A single free split can use degree two.
One tree fits the initial layout by using
a root with one child per gap.

Deleting gaps preserves the class.
Membership can be tested by enumeration
after contracting unary nodes, since the
leaf count is prescribed. Substitution
at one leaf by a tree using only readers
of that leaf preserves the degree bound.
For the effect of a table, replace each
selected leaf by its ordered block with
one child per piece or new gap of that
block. Use the identity for unselected
gaps. To add the outside names use a
new root containing this tree as one
child and the outside names as leaves.
The per-track orders exist by the test.
This proves closure on the unmarked
parts of the successor questions.
We need no information about how deep
a leaf is in the witnessing tree.

For completeness, fix the kind of question
and, for a marked question, its label and
support. Give each leaf a further finite
label recording whether it comes before
or after that mark on each common track.
Thus an embedding of the labelled leaves
respecting track orders gives precisely
the comparisons needed for the question.
There is no requirement that the mark
fit in the same leaf on different tracks.

Here is the short well-quasi-order argument.
Compare equal leaves. Compare nodes of
the same degree and permutations by
comparing their respective children.
Also permit fitting in any descendant.
Every such comparison yields a valid
embedding. If a bad infinite sequence
exists, choose the trees successively
smallest by number of nodes allowing
a bad continuation. The proper subtrees
of this sequence must then be well
quasi ordered. Otherwise choose a bad
subsequence of proper subtrees from
strictly increasing parent indices,
possible as each parent is finite.
Splice it at its first parent. No
earlier whole tree can fit into a
chosen subtree, since then it fits
into that parent. The splice is bad
with a smaller first replacement, a
contradiction. There are finitely many
leaves up to labels and finitely many
root descriptions. In an infinite
subsequence with the same internal
root, take an increasing pair of the
bounded tuples of children from the
well-quasi-order of proper subtrees.
For the finite product argument, pass
to an infinite nondecreasing subsequence
in each coordinate in turn. Such a
subsequence exists since every infinite
sequence in a well-quasi-order has an
element below infinitely many later
ones, also on each infinite subsequence.
Otherwise a bad sequence could be chosen
successively avoiding finitely many
indices each time. This proves property 2.

A **single** ghost mark of arbitrary incidence
is therefore harmless. This is why removing
the other obligations before applying the
order theorem matters. Simply carrying a
label for a pending split on every leaf
would let the embedding create extra
obligations on the larger input.

### A useful refinement

Suppose unboundedly many placements are
allowed at a step but the only observations
are the first indices and the sets of
labels of gaps used per index. This
includes positive support checks on a
fixed finite family of sets. If there
are r indices, n tracks and l labels,
keep the first use of each index per
track and one use for each label used
by that index. This costs at most
`r(n+l)`. Use the step with these
placements if removed placements emit
nothing and affect neither the insertion
order nor the payment test. Adjacent
old pieces at a removed placement are
one gap that can be split again. In
particular it is possible to keep
gaps with no visible readers and only
such labels. Use a finite set of their
labels, since arbitrary copies are
available and repeated such placements
of one index with the same label give
no new information. This last convention
requires that no other test distinguishes
the multiplicities. A mark with no
readers but a label test can likewise
be carried as the one question with
empty support.


## 5. Two tracks, two orders, two debts

Here is a small calculation, independent
of the lambda syntax. Both tracks have
every name. Use gap labels X,Y and mark
labels P,Q,S,T. Select just one gap.
A table pays its old mark label when
this gap precedes that mark on **both**
tracks. Insert the indicated new string
between the two pieces of the selected
gap. A shared label in the two columns
denotes a single fresh name. The two
residual pieces are additional to this
string.

| select | pays | insert on first | insert on second |
| --- | --- | --- | --- |
| X | P | Y X S | X Y S |
| X | Q | X Y S | Y X S |
| Y | S | T | T |
| Y | T | empty | empty |

Also allow a free split and require a Y
somewhere at the end. With X P Q on
both tracks use the first row, then
use the second row at the **left piece**
of the original X. The new Y of this
second call can pay both S marks with
the third row. This leaves one T, paid
with the fourth row at the left piece
of that Y. The run takes four steps.
Both of the first two rows are necessary
and each creates a debt needing the two
further rows. Paying every mark separately
is sufficient but can take longer.

In the backward calculation, T with
an earlier Y is won at stage 1. Then
S with an earlier Y is won at stage 2.
At stage 3 the first and second rows
give P and Q with an earlier X. The
full basis has one minimal layout each
for P and Q, two each for S and T
(with an earlier X or Y), and two
for acquiring the final Y (start with
an X or a Y). The next step adds
nothing. In particular, with

```text
X₁ P X₂
X₂ P X₁
```

the two separate X gaps give no win.
Neither is earlier on both tracks.
Inspecting the tracks separately here
would give the wrong answer.

As a negative control let the fourth
row also insert S on both tracks.
The terminal Y now gives the entire
basis. An S or T never goes away
without creating another. Making a
new Y would itself create S.

Run [the direct and backward checks](separate_payments.py)
with `python3 -B separate_payments.py`.
For the two libraries the calculation
tries 13,820 and 3,455 layouts respectively
including the stability round. For each
library the checks compare with direct
forward search in two sets of cases.

* All 335 single questions with at most
  two gaps, through three steps. There
  are 104 and seven positives respectively.
* All 36 orders of X,P,Q on the two
  tracks with a final Y required, through
  four steps. There are four and zero
  positives respectively.

The two calculations use the same
insertion function. The forward one
keeps all the marks together and uses
no basis. For this particular library
it omits free splits. With just one
placement per step, a first use of
one of several empty copies can take
place in an unsplit gap. The two pieces
then provide any unused copies on the
two sides. This simplification would
need proof again with different rules.
The finite comparisons are checks, not
the termination argument.

### Boundary

There are three distinct requirements
for applying this result at an interval.

1. The calculation must allow the successful
   separate runs to be replayed one after
   another. A single use of a final test
   that removes unused positions does not
   have that property.
2. The available places must satisfy the
   order condition, or the actual finite
   basis iteration must stabilize. A new
   free site read from different old gaps
   can fail the block test even when the
   only check on its own mark is a simple
   check of profile.
3. To turn several such calculations into
   a decision one must specify how their
   terminal conditions fit together. In
   particular [a join](choice_words.md#the-problem-on-words)
   can compare the fillings of earlier
   sites across children. It cannot in
   general be replaced by an arbitrary
   final order on a few independent gaps.
