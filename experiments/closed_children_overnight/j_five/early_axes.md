# One payment from the early positions of several copies

**A return bound allowing unboundedly many marks
inside an insertion.** In the order-five word
reduction at J, trace each ordered reading back
to its placement in an entry gap. It is enough
that the readings of one shared mark trace back
to **distinct** such placements, under the
boundary and scope conditions in section 1.
There is also a version with ties. We can use
a width bound inside one placement on just
the readers tied there.

The insertion can have unbounded depth. The
bound counts the supply of entry gaps and
uses the fixed number of readers. It does
not count the numbers of marks or of new gaps
produced by the calls. This extends the
[interleaving argument](move_copies.md).
It is an ordinary proof for [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9),
not a theorem for arbitrary matching.

### Why it helps to change what is counted

Two marks of one copy can require distinct
payers, no matter how one interleaves two
other copies. But **all copies of a single
payer**, taken together, have a simultaneous
selection. Its first positions come separately
from whichever copies win on the different
words. Its new debts still need valid payments.
We use [families of calls](saved_words.md),
allowing their payments across boundaries.

For instance, take marks with one coordinate
on each of t and u. Put a whole copy A first
on t and another B first on u. For all marks
of A use a mark x earliest on t in A. Every
mark of A is no earlier than its copy of x
on t **and** later than B's x on u. Thus the
union of the selections for x in A and B
works. Use the same argument for B starting
at u. There need not be any single occurrence
of x early enough on both words.

## 1. Scope and ties

Use [the word setting](move_copies.md#1-the-hypothesis)
including the Exit and empty-probe requirements.
The single atom o has order one. An arrow has
order `max(1 + domain order, range order)`.
The target `J = λg:(o → o) → o.g (λv:o.v)`
has order four. Use order at most five for
unknowns with repetitions, αβη and capture-free
simultaneous substitution. Retain the bounded
steps, marks with memberships and historical
bits, and arbitrary ordinary first lists.

Use a concrete schedule for coverage. At exit
of an interval keep ordinary marks passively
even after a payment within the interval.
Classify the ordinary births by the [same
finite groups](move_copies.md#4-counting-the-controllers),
including destination interval or designated
bounded payer and index. At most a given l
entry gaps are distinguished. Use their
[regions of surviving positions](move_copies.md#dividing-an-entry-gap),
setting aside a placement if cut through on
any of its readers.

For an ordinary mark still having at least
two ordered readers at exit, follow each
reading through its enclosing insertions.
Require it to lie within a placement in a
distinguished region. A cut-through placement
does not count as in a region. Allow up to E
exceptions in the entire interval. In a passing
interval with all entry gaps distinguished,
there are no such exceptions. Use this
hypothesis only for ordinary payments.
For a bounded payer a single label for the
step and index already suffices.

Each coordinate of a nonexceptional mark is
an actual position on one word. Its **key**
is the top placement in the corresponding
region. Keys have a common order within a
region. At different keys this order decides
the order of the marks on that reader.
Inside a key there can be arbitrary different
orders on the different readers. Keep these
orders as well.

Here are two versions of the hypothesis.

1. For each such mark the keys of different
   coordinates are distinct, even when in a
   common region. Use L = 1.
2. For every subset of its readers with a
   common key, use the orders **inside that
   one key**. Require a bound L ≥ 1 on the
   width there. That is, among the marks of
   the same group using this key on this
   subset, at most L can be pairwise
   incomparable in these coordinates.
   For one coordinate this is automatic.
   It suffices to check within each of
   the finite refinements in section 3.
   This is a sufficient hypothesis. It
   need not be the test used to decide
   a given instance.

In the second condition only the coordinates
sharing the indicated placement participate in
the comparison. In particular arbitrarily many
marks using a given placement on one reader are
allowed to be incomparable **on the full reader
set**. If the internal orders on every tied
subset agree, L = 1 works. Use computable
l,E,L from the input whenever a solution
exists, independently for the alternatives
needed in coverage.

## 2. Covering by the earliest copies in each coordinate

Here is the order lemma we use. Take k ≥ 1
fixed coordinates, each on a specified line of
ordered keys. In the application these are
regions. A row gives a position per coordinate,
with the same weak order of keys in each line
for all rows. Within each key use the given
order of positions separately per coordinate.
The order of the contents of a key is not
changed. Allow any finite number of copies
of the whole layout with the keys interleaved
on each line. Keep the same copy identities
on all the lines. Each copy retains all its
comparisons. Distinct copies use disjoint keys.
Assume the tied width condition of section 1
on each subset of coordinates.

Call an original row x sufficient for a
particular copy of row y if at **each**
coordinate some copy of x is no later than
this y there. We may take different copies
of x, but must use the **same x**. This is
the minimum of its positions separately in
each coordinate.

**Lemma.** There is an interleaving and a
bounded list of original rows so that one
of them is sufficient for each resulting
row. We can take at most R(k) originals
where the following counts suffice.

```text
R(1) = L
R(k) = L + 1 + 3^k k R(k−1)            k ≥ 2 .
```

We need the existence of a finite interleaving.
We will not charge one payer for every copy
made.

**Persistence.** If a class is covered and
we interleave further copies of the entire
result, the same original representatives
still suffice. For a particular new copy
of y, transport the witnesses of its
inequalities in that copy of the layout.
An inequality on one coordinate is preserved,
including a tie. The first occurrence over
all new copies of the representative can
only improve it. Future width bounds at a
single key are preserved since each such
key is a copy of an old key. All unused
keys can be included, respecting each
within-copy order.

**Proof of the lemma.** The empty family
needs no representatives. If there is
one line and all coordinates always use
a common key, take the earliest such key
and up to L minimal rows on it. Every
row at a later key is later in all the
coordinates. This covers k = 1.

First suppose the coordinates use b ≥ 2
distinct lines, with kᵢ coordinates on
line i. Prepare b copies, one for each
line. On line i put its own copy **wholly
before** the other copies. The rest of
the order can be arbitrary in whole
copies. Inside copy i apply induction
just to the kᵢ coordinates on that
line. Keep all the new copies of this
layout within their allocated regions
on **every** line. This is possible
since all those allocations were whole
regions in the order, not a scattered
subsequence.

For a row in this enlarged copy i take
one of the at most R(kᵢ) originals that
covers its projection. For each other
line j, the same original occurs in the
earlier part belonging to j and is thus
strictly earlier on all coordinates of
that line. This proves the assertion
in this case with at most k R(k−1)
originals. Projection here retains row
identities. Repeated entries cause no
problem within a key since only the
minimal rows are needed there.

It remains to consider one line with
more than one distinct coordinate key
per row. Put its coordinates in the
fixed nondecreasing order. Let c be
the minimum last key, attained by p.
Keep p for every row whose first key
is strictly greater than c. These
comparisons persist. For the remaining
rows the first key is at or before c
and the last at or after c. Treat the
three successive parts

```text
keys less than c,     the key c,    keys greater than c
```

as separate lines. Split the remaining
rows by the parts used by their k
coordinates. Each class uses at least
two parts, since a row using just c
is excluded by the fixed weak order.
The preceding case applies, using
at most k R(k−1) originals per class.
There are at most 3^k classes. Process
them successively, lifting at every
step to the whole current layout,
keeping the three parts separate.
The middle part can now have many
keys, but its old copies are still
in this part. Previously sufficient
rows remain so by persistence. The
new representatives chosen by induction
can themselves be copies. Keep their
original identities, since in forming
the coordinate minima these copies are
among the candidates. This proves
the count and the lemma.

In processing several families start each
at its original line partition. Later
interleavings may mix parts used in a
previous proof. Persistence requires just
the comparisons within each old layout.
Thus sum the counts for the families.
The proof uses a common order on each
whole line, even when that line is used
several times by one row.

## 3. Applying the lemma on simultaneous selections

Refine each group of ordinary births by
the surviving reader set and, on those
readers, the regions and the weak orders
of the top keys in each region. There
are at most l(2n+1) regions on n ordered
words. Thus the number h of refined
groups for nonexceptional shared marks
with ordinary payment is computably
bounded. Apply section 2 to all of them
simultaneously. Keep the resulting
representatives. An upper bound per
interval, including the other ordinary
debts, is

```text
h R(max(1,n)) + E + g (n+1)
```

for g original groups. The E exceptions
can use themselves. For the last term
take one earliest mark for each single
reader within its group, using also an
invisible representative if needed.

Use [the movement of insertions](move_copies.md#3-how-to-realize-an-interleaving)
at the end, putting the resulting copies
before the old positions in each region.
All internal payments in the corresponding
copies are legal. The old positions still
exist. Each surviving reading in a moving
block is reproduced with its internal
comparisons. In particular the lemma
on fine orders at a key applies to the
physical copies. No activation inside
an uncut moved block on a word has lost
the reservation at its trigger there.
Thus each old nonexceptional shared debt
is later than a copy of itself on all
of its readers. No copy gains a new
reader. For a group with one surviving
reader simply choose the earliest
**after** copying, and retain the identity
of its original mark. If any exception is
copied, its own original identity suffices
for every such copy.

The resulting comparison for an actual
debt y, old or copied, is as follows:

> There is one chosen original x of its
> group such that on every ordered reader
> of y some actual occurrence of x, old
> or copied, is no later than y there.
> The same conclusion holds for the
> required set and bit data by the
> grouping.

Perform the construction through all
the intervals with [the common fillings
and projection of future selections](move_copies.md#5-passing-on-the-old-calculation).
Each external payment remains legal for
all copies of the site. In particular
each such site uses the same original
payer in the later interval at this
stage. No bounded operation needs to be
repeated. Keep every old payment in
this new schedule before making the
following change of assignments.

## 4. Families of payers

For every ordinary occurrence A in
the original schedule take the family
of A and all its extra calls just
constructed. They have the same end
profile. Indeed each extra call realizes
the passing end profile of A on the
transported positions. The calls after
the old calculation pass and cannot
remove further readers.

For a new site of A with ordinary payer
B take the family of B as next family,
using the same index. A copy of A was
paid at this site either by its own
copy of B or, in a later interval,
by the same B as A. A bounded payment
does not change. The rank on families
can be taken to be original chronological
time in the tree read from leaves up.
All next-family references increase it.
This proves the first family hypothesis
of [the saved-word lemma](saved_words.md#1-scope-and-statement).

For each chosen representative x with
ordinary payer B name just one first
payment, using the **family of B** and
the original index. Assign every actual
y in section 3 using this x to that
first payment. A bounded birth with
ordinary payer can always use its own
payer's family.

**Why the comparison persists.** If a
reading of y survives to the destination
interval, there was an earlier witness
from x on its contributing word. It
survives or is preceded by another
reading of that witness. A prefix
cannot retain y there while losing
the witness. A whole-list join preserves
the comparison, even if the witness
contributes first on an earlier list.
Each bit and membership owed by y is
covered by some witness via the union
rules. The directions are carried on
the common path. For an internal
destination we already have these
comparisons at exit. In both cases,
on reaching the exit, an actual
payment for that witness supplies
a strictly earlier end reservation
of B or one of its copies. All such
selections have the same eligibility
and the same set and bit unions.
This proves the second family
hypothesis.

The ordinary selections in these
families are combined only in the
payment argument. We did not assume
we could replace the members within
the original calculation by one call
and use its outputs in all the old
places. The added calls realizing
the combined payments use only their
end selections. The [proof for families](saved_words.md#6-why-families-suffice)
is what pays for their new marks, even
when an assigned later payer uses
several different copies of a call.
No new label per such further payment
is needed.

It follows that under section 1 a
sufficient return bound at J is
computable. Over all intervals sum
the counts of first payers, adding
the bounded births and bounded
payments. Use [the finite closure](saved_words.md#5-one-finite-closure).
As there, take zero on rejection.
On success find the long witness and
use `Q Mᵉ` for Q requests, M ≥ 1
bounding child tests per input row
and e maximum branch ground-head
count. Restore the [initial open or
pure convention](uniform.md#1-scope-and-the-spare).

## 5. Finite sufficient tests

Here is one way to apply the result
without an oracle for successful schedules.
Consider intervals that pass without
shortening their words. Use a bounded
list of distinguished entry gaps as in
[the previous test](move_copies.md#1-the-hypothesis).
For example this may be the whole list
for an interval with a fixed finite input.
Use tag 'other' at entry for any gaps not
distinguished. Every new reading within a
gap insertion inherits the **origin on that
reader** of its trigger. Thus a new name
can have several different origins.
Go through the finite placement tables
with these decorations. Start with all
permitted entry data and close under all
possible selections, remembering the
possible decorated gap labels. Keep
the old possibilities. Ignore earlier
debts for this finite test. Require all
shared ordinary marks to have distinguished
origins on each reader.

For the distinct-placement test add
one guessed placement in a distinguished
entry gap. A finite control records
whether it has been chosen yet. Take
it when made, including the choice of
which single placement among those
selected is the one being tested.
At that placement mark all readings
directly inserted there on every
reader. Carry this bit at the reading
of each new gap through **all**
placements inside it. Inherit it
separately on each reader, in addition
to the origin. A different placement
in a residual of the original entry
gap does not get the bit. Fail the
test if a new mark can have this bit
on two ordered words. An activation
with no first emission on some word
there gives no bit on that word.

For clarity one may use a finite
state consisting of a set of all
current possible decorated gap labels
and the common flag. A transition
chooses a bounded list of placements
in these labels and arbitrary orders
consistent with their first readings
and inclusion on the indicated tracks.
It uses the actual finite tables and
adds all the resulting decorated gaps.
Require at most one distinguished
placement over the run. A state can
overestimate which placements coexist.
The placement bound retains each
first trigger on every word. An
omitted placement with no first
emission cannot be the origin of a
mark reading. By induction any actual
bad pair is therefore present in this
finite search, taking its actual top
placement as the chosen one. Failure
to exclude such a pair is inconclusive.

For the tied version, with given L
and a chosen subset of at least two
readers, one may instead track L+1
distinct births in this one chosen
block. Require each to carry the
bit on every reader of the subset.
Retain these marks passively. Record
their relative orders on those words
and, for each gap label, the intervals
between these marks where that gap
can occur, including the two ends.
When a new tracked mark is born,
update those positions by the order
of the placements and emissions.
For an unselected old gap allow
either side of each new mark made
within the old interval on that
reader. Keep all possible residual
labels, including both sides of an
insertion. A newly created gap is
placed according to its position
in the emitted lists. Use the same
finite data on whole tuples of
readers. These permissive transitions
include the true updated labels and
orders. Reject this test if the L+1
marks can be pairwise incomparable.
This overestimate can ignore group
membership and just check all such
marks together. A pass for all subsets
gives the needed width bound. No
assumption of a finite search for
a successful full calculation is
being made.

### Unbounded multiplicity at one key

For a word example take two readers
t,u. Start with a private gap a on t
and b on u. Give them different colours.
An initialization uses indices i and
j on their respective colours, producing
one fresh gap w on both at those two
indices. A repeat takes an index only
on w's colour and emits a fresh gap
of the same colour. It can also emit
a shared mark with private guard
and following gap of a further colour.
At a repeat put the further w before
the triple on t and after it on u.
A final operation can use the guard
colour on both words to pay the marks.
Use exactly these entries with one
required index per reader and no
cuts. All gaps of w's colour have
separate origins a and b on the
respective readers. One call of the
initialization can support arbitrarily
many later births below its **one**
placement on t and its **one**
placement on u. Always using the
further w gives the marks in opposite
orders on the two words. The distinct
origin test is automatic. This example
illustrates the hypotheses on words,
without claiming these are all the
tables of a matching instance.

## 6. Controls and limit

Run `python3 -B early_axes.py`. The
[program](early_axes.py) builds whole
copies and checks disjointness and
order at every key, including unused
keys. For each resulting row it requires
a **single** original representative
with sufficient coordinate minima.

* For two lines with one key each it
  checks all 5,913 permutations of
  sizes 1 to 7 and all 80,638 resulting
  rows. Two representatives suffice.
* On one line it checks 1,296 lists of
  four pairs of distinct keys with
  opposed fine orders. These give
  29,056 rows. With seed 210058 it
  checks 80 more lists of 40 pairs,
  giving 25,440 rows. Each uses at
  most seven representatives, one
  for the first cut and up to two
  for each of three crossing patterns.
* For 240 mixed families with 3 to
  7 coordinates the test includes
  ties within rows, checks 66,521
  rows and uses up to 751 copies.
  These check the comparisons in
  the construction. No small width
  is assumed for the tied positions
  in this last control.

The [movement checks](move_copies.py)
and [saved-word checks](saved_words.py)
exercise the other parts separately.
These are finite controls of an
ordinary mathematical argument.

An unresolved case has two readings
of each mark descending from the
**same** top placement with unbounded
opposition of orders inside that block.
Even two full gaps in reversed order
at one placement can admit further
reversed insertions. The present count
does not bound the width of that one
key. An unbounded number of entry gaps,
partial losses inside a block, and
the other conditions in section 1
remain separate limitations.
