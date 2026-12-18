# Replaying a suffix inside a repeated gap

**Two ordered readers, with arbitrary nesting.**
For a passing interval with two ordered words and a
given finite starting layout we can bound the number
of families needed to pay all the marks. This removes
the [width condition inside a single insertion](early_axes.md#1-scope-and-ties).
It permits unbounded depth, opposite orders and new
gaps that have different parents on the two words.
There can also be arbitrary set readings and historical
bits. The count depends on the starting supply, as
suggested by [the lower bound](payment_width.md).

Here is the idea. Inside a gap a single placement can
give several new gaps, with opposite orders. If the
same kind of gap returns much further down, restart
**all the calls after the outer gap was born**. Fit
their part in the outer gap just inside the returning
one. Do this at the right edge and then the left.
A pair straddling an edge now needs just one of its
orders checked at a time. For pairs still inside we
can get rid of one gap kind in the induction.

This is an ordinary proof for [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).
The application to the fixed target has the additional
conditions in sections 1 and 6.

## 1. Scope

Use the [word reduction](bounded_choices.md) for
`J = λg:(o → o) → o.g (λv:o.v)`. With
`ord(o) = 1` and
`ord(A → B) = max(1 + ord(A), ord(B))`
this is an order-four target, with unknowns of order
at most five. Use αβη and simultaneous capture-free
substitution, allowing repeated uses. Retain the Exit
condition and require the ordinary empty probes to pass
without emissions, with any free front reserve supplied
at entry. Use the bounded tree, including its bounded
steps, and the conventions for open and pure inputs.

Here are sufficient hypotheses on the intervals that
need this argument. Other intervals can use a separate
bound on the [first families](saved_words.md#1-scope-and-statement)
compatible with this construction.

* Use passing ordinary calls in the interval. Neither
  forced nor optional cuts shorten its words. Cuts at
  bounded steps outside it are allowed.
* Group the ordinary marks with ordinary payment by
  their [usual data](payment_roots.md#2-how-many-first-payers),
  including the destination interval, and refine by
  the exact ordered reader set. Keep even a mark paid
  in the interval passively to its end. At most **two**
  ordered readers occur per such mark. Only the groups
  with two will need the construction.
* Distinguish at most l entry gaps. On the two readers
  of such a mark both positions must descend from
  placements in these gaps, possibly in different
  ones. It suffices that this hold apart from E
  ordinary marks, which can keep their own identities.
* A new gap used on both readers of such a pair has
  **no other ordered reader**. In particular this
  holds with just two ordered words. There is no such
  requirement on the entry gaps.

These are hypotheses for coverage, with computable
counts whenever a solution exists. One finite sufficient
test counts the actual entry gaps when starting with
a fixed finite layout. Otherwise use the [origin
test](early_axes.md#5-finite-sufficient-tests) for
the distinguished gaps without the distinct-placement
test. Check pass and the reader counts on the finite
ordinary tables, for instance requiring every new gap
and mark to have at most two ordered readers. In an
interval with no shared ordinary debt the conditions
here are unnecessary.

Write a for a bound on both the number of new gaps
and the number of new marks in a single ordinary call.
Use the **label** of a gap consisting of its ordered
readers, set incidences and historical bits, including
any other finite placement eligibility data. The label
contains no position. Identical labels may be substituted
at positions with the right orders. Let m bound the
number of possible labels, including the entry labels.
Use the concrete layout before identifying optional
fillings. Count a placement at a gap once, even if
read on both words. For a gap its direct placements
are in one order on all its readers. At each of these
keys the emitted sites have separate orders per reader.
Their insertions remain between this key and the next.
In particular containment of a position in a gap will
always be specified **on a reader**.

## 2. A copy from a chronological cut

Choose a time C between calls, including the start.
At C count as separate gaps all residual pieces between
the placements already made. In each such gap d find an
empty last piece at the end of the history. It is still
in d on every reader. The same holds on the left.

We will append a copy of the **entire current suffix**
after C, in its old chronological order. For the placements
directly in d use an order-preserving embedding into the
empty space in d. Usually use the last piece for all of
them. These are our other options for **one** gap g at C.

1. Put all its direct placements first. Or cut its ordered
   keys into an initial and final part, putting the initial
   part first and the final part last, outside the old keys.
2. Suppose a later gap v has the same label as g and its
   entire content lies inside g **on every ordered reader
   of g**. Use the first or last empty piece in v instead
   for the entire list of direct placements in g.

Always include the subdivisions for any required unused
positions, with the same orders. Use the gaps created by
the new calls themselves for the placements originally
in gaps born after C. Thus in option 2 a copy of the
call that made v still makes a new gap. Its copied
contents use that new gap. This avoids using the
same piece of v for two overlapping intervals.

**Copy lemma.** On each ordered word the whole suffix
has an order-preserving image, with the prefix marks
fixed. Every copied call realizes its original profile.
A copied mark can keep a copy of its own later payer or
its old external payment. Every old comparison to a
mark needed for the rest of the calculation still works
with the common fillings below.

**Proof.** At C distinct pieces of the word are disjoint.
Within any one of them the new direct placements are in
the required order and still inside that piece. In option
2 this uses equality of labels **and** containment. Each
position in g uses just one new physical position. All
orders simultaneously required of that position are
therefore respected. For a gap born later, distribute
the placements among its copied residuals according to
their old positions. Induction over the suffix gives the
same first lists, emissions and orders inside each
insertion, hence the whole order on each word. This
also proves the assertions with set or bit tests, since
all the labels agree and the suffix passes. No use is
made of the label of an actual mark as a supply of gaps.

Keep old payments. A newly copied ordinary mark whose
payer is in the interval has its payer later in the
suffix. Use that copy. For any future demand on a gap
piece take its original and its image together, with
common subdivisions. For a prefix gap this means a
copy of its specified residual position in the embedding,
not all the other pieces once in the same gap. A prefix
mark represents itself. In each word the old order of
all requested gap positions and passive marks is the
order of their first occurrences over the two displays.
Indeed the two displays each have that order. Every
gap originally before a mark is still before **every**
copy of it when we take that gap's first position.
The unions on sets and bits are unchanged. Continue
as in [the projection through joins and cuts](move_copies.md#5-passing-on-the-old-calculation).
In particular copies of a mark with external payment
use the same old payer and slot.

One can reserve the embedding for all the finitely many
unused positions at once, using separate common pieces.
In option 2 the old unused positions **inside** v can
be left separate from the extra space chosen at its
edge. Any piece can be subdivided further. This avoids
any conflict with either old or future placements.
For repeated copying take new reservations and compose
the embeddings, projecting only when continuing above
the interval. Each new copy uses the current concrete
layout. In particular the copied suffix includes any
earlier additions made after C.

### How we count

A representative is the identity of one initial
ordinary birth in the group, identifying copies with
their origins. It covers an occurrence y if on **each**
of the two words some occurrence of this representative
is no later than y. The two witnesses need not coincide.
As in [the family argument](early_axes.md#4-families-of-payers)
the identity determines the family of the original
payer and its copies, with one slot.

Coverage by a list of representatives persists under
the copy lemma. Transport each witness by the same
embedding, using itself if in the prefix. We also
allow discarding an occurrence if a single still
pending occurrence is no later in both orders. This
comparison persists in the same way. If that earlier
occurrence is covered later, so is the discarded one.
Equivalently maintain the invariant that each debt
under consideration is covered by the chosen list
or dominated by one occurrence on the pending list.
Every replay adds the copies of the pending occurrences
to that list before further discards. No hypothesis
about the size of this intermediate list is needed.

## 3. Two crossing rules

For a class of pending occurrences suppose one replay
puts **all** its copies strictly earlier than all its
old occurrences on word t, and strictly later on word u.
Then two representatives suffice. Take an old occurrence
earliest on u. Its copy is early enough on t for every
old occurrence. Take a copy earliest on t. Its original
is early enough on u for every copy. This proves both
assertions, with t and u interchangeable. For example
if every pair is in gap g on t and a different gap d
on u at C, place g first and d last.

Here is the second rule. Both positions are in one
gap g at C but in **different** top keys there.
There can be arbitrary opposition inside the keys.
Nine representatives suffice for all such pairs.

Take the smallest later key c among the pairs, sorting
the two keys of each pair just for this calculation.
Keep one attaining pair. It covers all pairs whose
earlier key exceeds c. First replay from C, putting
the keys strictly below c first and the rest last.
Those straddling this cut cost at most four by the
first rule, two per orientation. For those starting
at c, the copies are later on both words than their
own originals. Keep only those originals pending.
Now replay from C splitting **after** the old key c.
The remaining pairs straddle this second cut, at cost
at most four more. The key c is still the same old
placement, and the second replay includes all the
keys added in the first. This proves the rule.

## 4. Inside one gap

Define

```text
B(0) = 0
B(i) = 8 + 9 + a + 2 a(a−1) + a B(i−1)        for i ≥ 1 .
```

**Induction claim.** Take a gap g at its birth time
C, or at entry. The pending occurrences have both
readings in g. Look at g and all later gaps which
contain both positions of some pending occurrence,
inside g on both readers. If these use at most i
labels, B(i) representatives suffice, after finitely
many replays. Only g and gaps inside it on both
readers need to be the specially moved gap of section
2. Every other gap at each replay's cut can use its
last piece. Every cut is at C or later.

An empty list is immediate. Otherwise i is positive.
Reduce the pending list to minimal pairs for the
two orders, retaining just one copy in a tie. Call
the list X. A single earlier pair suffices to justify
each discard. We give two steps. The first costs at
most eight and ensures that the starting label does
not recur below the start for the pending pairs.
The second then descends to fewer labels.

### Removing a return of the starting label

If there is a proper gap v of g's label containing
both readings of a member p of X, choose one born
**latest** among all such gaps for X. Here and below
containment is on both readers inside g. The gap v
has the same ordered readers as g, so the hypothesis
on fresh gaps ensures there are only these two to
check. A strict descendant must be born still later.
If there is no such v, skip this step.

Replay from C, placing g just inside the **right**
end of v. On each word classify an old position by
whether it is before or after this empty piece. All
positions inside v count as before it. No pair in X
is after on both words, since p precedes any such
pair. The two mixed classes cost at most four by
section 3. For pairs before on both words the new
copies are later on both. Keep only the old occurrences
of these pairs pending.

Replay the enlarged suffix from C again, placing g
just inside the **left** end of v. On the remaining
old pairs every inside position now counts as after
this piece. There is no pair before it on both words,
since it would precede p on both. The two mixed
classes again cost at most four. What remains is
exactly the old pairs with both positions inside v.
Each now has a left copy earlier than itself on both
words. Keep only these left copies pending.

Let v₀ be the newly emitted image of v in the left
copy. The pending positions are **inside v₀** on
both words. Start again just after its birth. Among
the strict descendants of v₀ containing such a pair,
none has the starting label. Indeed the original
positions inside v acquired no new enclosing gaps
in the right replay. All its new insertions in g
were made at the right end of v. In the left replay
the images of the positions below v have precisely
the old gap ancestry below the new v₀. An insertion
in unused space never encloses an existing position.
So a further occurrence of the label on one of these
paths would contradict the latest choice of v.
For the same reason no other label has been added
to the strict ancestry being counted below v₀.

This is why the two replays **precede** the induction
on children. A count of the copies lying somewhere
in the old v would not give this decrease.

### Descending when the starting label does not return

Call the present start g again, at C. A pair is
tied if both readings are inside the same direct
placement in g. Keep the pairs at the first tied
placement K if any. Any one of them precedes all
pairs tied at later keys on both words. Leave the
untied pairs pending separately.

The call making K creates at most a marks. Their
identities suffice for those tied here at birth.
Every later pair tied at K has its positions inside
two of the fresh gaps emitted there on the respective
words, possibly the same gap. At the time just after
this call, these gaps are distinct from the pieces
of g on either side. Two placements of this one
call cannot lie inside one another.

1. First handle each case of the **same** fresh gap
   h on both words. The labels of h and the relevant
   gaps below it exclude g's label. Apply the claim
   with at most i−1 labels, costing at most a B(i−1)
   in all.
2. For **different** fresh gaps h and d, replay
   from just after the call making K. Put h first
   and all the other gaps last. Use section 3 for
   the ordered pair h,d, at cost two. Sum over at
   most a(a−1) ordered pairs.
3. Finally use the different-key rule of section 3
   at g itself, at cost at most nine.

We check that the waiting groups used in this order
are still as described.

* A replay inside h cannot improve either position
  of a pair wholly in a waiting sibling. If copied,
  each reading in that sibling is in a gap at the
  replay cut which uses its last piece. This puts it
  later than before. Keep just the old pair. No
  later insertion adds an ancestor of this old pair.
  Thus step 1 needs the label decrease only for
  the original waiting pairs.
* A pair using two different fresh gaps still uses
  these same two gaps in any copy made before its
  turn. All cuts here are after their birth. Each
  new position is inside the very piece at the cut
  in which it started, even in option 2. This
  assertion is on the indicated reader.
* Two different direct keys of g stay different for
  the waiting untied pairs, though their identities
  may change. A key made before a replay cut keeps
  its whole interval separate. A later key uses a
  residual of g at that cut. Such a residual never
  gets the special move in steps 1 and 2, which
  focus only on gaps within K. Its new keys are
  distinct direct placements in that residual,
  in order. This covers two later keys, two earlier
  ones and one of each. The untied pairs can thus
  be processed together, including all their copies.

Previously covered comparisons persist by section 2.
These facts prove the induction claim with the stated
recurrence. It bounds the number of representatives,
not the number of replays or the length of any
individual payment tree.

## 5. From the groups to payments

For a two-reader group first use the induction within
each distinguished entry gap on the pairs wholly
in it. As in step 1 other such waiting pairs can
keep their originals. Then handle all pairs in
different entry gaps, one ordered pair at a time.
Their positions cannot leave the corresponding
entry gaps in the earlier replays. A bound per
group, apart from the designated exceptions, is

```text
l B(m) + 2 l(l−1).
```

Process the groups successively on the current
layout. In the special moves, even when there are
extra readers of an entry gap, the copied contents
of that entry gap stay inside it. Option 2 moves into
a gap of identical label contained on **all** its
readers. Thus the entry origins needed by waiting
groups do not change. The new calls have the old
labels, and earlier coverage persists. Each of
the at most E exceptions can use its own original
identity for all copies. A group with one or zero
ordered readings costs at most one, using a first
position if needed.

For a group counted here keep the original identity
of each chosen representative x, and use as one
first payment the family of its payer B and the
original paying index. All copied calls with that
identity form one family including B. Its members
have the same end profile by section 2. Use the
actual original assignments for the next families
of each of its sites, even those paid later across
a bounded step. An internal assignment to a suffix
call was copied within the suffix. An external
assignment used the same later call. Thus references
among families increase in the chronological order
of the **original** calculation before all replays.
Use one family also for any original call not
appearing as a first payment.

A covered reading has a witness from x on its own
word. The witness's actual payer has a reservation
strictly before that reading at the payment exit
whenever this reading survives. The [argument for
several copies of a payer](early_axes.md#4-families-of-payers)
applies without change. Earlier comparisons survive
retained prefixes, and whole-list joins take the first
contributing positions and unions of memberships and
costs. The witnesses can differ between readers.
Perform the changes from leaves to root, using the
[physical implementation of projected positions](move_copies.md#several-intervals).
Each new interval can use its original projected
entry gaps, with any required common subdivisions
implemented at all their physical constituents.

## 6. What follows

Count bounded births separately and keep the
bounded payments. Sum the family bounds over
the finitely many intervals, using a maximum over
the relevant finite alternatives. Apply the
[finite payment closure on saved words](saved_words.md#5-one-finite-closure).
This proves a computable sufficient bound on
simultaneous local returns under section 1. On a
negative decision take zero. On a positive decision
obtain a long witness, restore the [original
convention](uniform.md#1-scope-and-the-spare),
and use [the count](bounded_choices.md#6-decision-and-return-bound)
`Q Mᵉ`, where Q counts requests, M ≥ 1 bounds
the child requests from one parent row and e is
the maximum branch ground-head count of the body.
The number of representatives alone is **not**
a bound on returns.

For a simple word example let one gap on t,u give
a placement with another such gap d. At a placement
in d emit a new d, and a guarded mark of the same
group on the two words. Order the new d first on t
and last on u. Use it to continue. Each old mark is
later than the next on t, earlier on u. All n lie
inside the same initial placement and their width
there is n. A final passing operation can place a
paying slot in all the private guards. For the
replay argument, choose the last d strictly containing
a pair. All shallower marks straddle one of its
edges. Only the innermost pair still requires the
descent. The example concerns placements, without
a claim that such a table realizes every matching
input.

Three limits are separate. With more readers,
a return inside g on the two chosen words may
be **outside** g on a third one. A cut can also
lose the piece needed to start a replay. And
a preceding interval may supply unboundedly many
entry gaps. The argument above does not settle
those cases or the remaining syntax conditions
of the reduction.

## 7. Checks and an extra reader

Run `python3 -B suffix_copies.py`. The [program](suffix_copies.py)
rebuilds every ordered word after a suffix replay.
It checks the old display, the image with the prefix
fixed, their projection by taking first occurrences,
the crossing rules and coverage of pending **and**
discarded marks through subsequent replays. Its
positive tests use two readers of all the sites,
one index per placement, with arbitrary orders of
emission across several placements of the same call.

* For the nested pattern of section 6 at lengths 1
  to 80, at most three identities were needed. A
  further test puts two such chains in opposite
  sibling orders. Together these used 162 replays
  and 84,698 coverage comparisons.
* With seed 210059, 1,000 six-call histories gave
  1,479 replays, 406 into a returning gap. The
  program checked 188,738 ordered items across
  the images and 81,424 coverage comparisons.

Here is a failure of an unchecked move in option 2.
Take three readers, and separate entry gaps d, r, g
in that order. On the first two words emit v in g.
On the third emit the same v in d. It can have
exactly g's label. A later call puts an index in r
and an index s in g, after v where relevant. The
first lists are `rs,rs,rs`. Copying the placement
of s into v while keeping r in its own gap gives
`rs,rs,sr`, even with another s in g. This
refutes this relocation without containment.
It leaves open a simultaneous move of the other
placements too.

These are bounded controls of word positions. They
do not implement the entire decision procedure or
verify the result in Lean.
