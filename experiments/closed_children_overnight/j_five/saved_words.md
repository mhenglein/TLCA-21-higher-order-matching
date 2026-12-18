# Saving the old words for later comparisons

**A finite test for payment trees across interval
boundaries.** A call made at the end of one interval
can create a debt paid by an added call at the end
of another. We do not have to name all these later
payers in advance. A bound on the **first** payers
of the old marks is still needed.

The key is to save the words at the exits and
keep them as additional tracks to the root.
No later call can emit a new name on a saved
track. We must still record later subdivisions
of its positions, and we must check the movement
of a mark even when a common name for several
positions has a different first occurrence later.

This is an ordinary lemma for [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).
It extends the use of [first payments](payment_roots.md)
to the [combination of several copies](early_axes.md).
The tests are sufficient for a schedule and cover
the concrete repetitions below. They do not purport
to recognize every existential prescription of
extra payment trees.

## 1. Scope and statement

Use [the same finite tree of words and hypotheses](payment_roots.md#1-setting-and-two-earlier-lemmas).
In particular the atom o has order one, an arrow
has order `max(1 + domain order, range order)`,
and `J = λg:(o → o) → o.g (λv:o.v)` has order
four. Use order at most five for the unknowns,
with repetitions, αβη and capture-free simultaneous
substitution. Keep the [Exit condition and reduction
to word schedules](bounded_choices.md). Ordinary
empty probes pass without fresh emissions apart
from an available initial reserve.

Call the given finite history the original schedule.
There are ordinary intervals of unbounded length,
separated by bounded individual steps, including
joins. Each original mark has one payment in this
schedule. Marks can be made even at a leaf. We
will keep every ordinary call but omit its original
payments. The bounded payments remain at their
actual steps. When computing end selections for
a schedule, each original mark with ordinary
payer is carried passively to the **exit of the
payer's interval**, losing readings by stops
or cuts as usual. No mark affects a placement
in this record. The original payment just
repeated a slot already seen wherever required.

Recall the [end selection](end_calls.md#residual-lemma).
Reserve a separate piece **after** each placement
and all its emissions. At exit these pieces give
a passing version of the same operation. They have
the same bits, membership unions and placement flags.
On each W they have the prefix of first indices
surviving through the reservations, with the
original emissions up to those indices. Include
the same site list, even the sites now invisible.

Here is the required hypothesis for coverage.
It concerns a successful concrete schedule when
one exists. It may first have been changed to
another successful one.

* We have a finite list of **families of calls**,
  with no proposed bound on its length. A family
  is a nonempty set of original ordinary occurrences
  in one interval, all with the **same end profile**.
  A call can belong to more than one family. For
  each new site requiring payment, all members'
  marks at that site have their actual original
  payments at the same bounded step and index,
  or at the same index of members of a specified
  next family. In the ordinary case require a
  strictly increasing rank on the references
  from family to next family. The next interval
  may be the same or strictly further up the path.
  Equivalently use a finite forest and repeat
  families separately in its branches.
* For a computably bounded number of family and
  index pairs we can assign **all** originally
  ordinarily paid marks to these pairs. We use
  a pair at the exit where the original payment
  was due. There we require the label test
  (including directions, bits and sets) and
  the following comparison. On every surviving
  word of the mark, some member has its end
  reservation of the paying index strictly
  earlier. This member may differ on different
  words. Check the union requirements on the
  **common** profile. An assignment to the
  pair need not use a family containing the
  mark's original payer.
* The actual assignments used to define next
  families in the first clause remain those of
  the original schedule. Do not substitute the
  new bounded list from the second clause into
  that clause. No assertion of acyclicity for
  the reassigned old debts is needed.

**Claim.** Under these hypotheses a computable
sufficient bound on simultaneous local returns
exists. The number of families and the length of
their reference chains need no input bound.
Singleton families are allowed. The result
is about a bound known for the second clause
before testing success. The [finite closure](#5-one-finite-closure)
computes how far to go beyond those first
payments.

## 2. The calculation without the extra trees

Assign a finite label at birth to every original
mark. Each label designates either a bounded
payer and index, or one of the bounded list
of first payers and indices in section 1.
For bounded payments a single label per
bounded step and index suffices. Check type
and allowed directions on the whole path.
All choices for individual ordinary births
are made in their tables, maintaining the
[upper flags and prefix tracks](payment_tracks.md).
At the bounded steps perform their actual
payment tests. In the unbounded parts of
the intervals make no payments.

At each exit S after the boundary filter,
but **before** dropping the labels due at S,
save:

1. each ordered word W with its pieces, and
   all the prefix copies P for outstanding
   labels,
2. each auxiliary track representing set
   or bit incidence, and a track of all
   the genuine gaps, even those with no
   other readings,
3. all the finite data for the labels, and
   the fixed controls of the ordinary
   tables at that interval.

Also save the analogous tracks just before each
bounded step, for the incidence tests below.
Drop labels due at S from the active data.
We test their selections later. Track the
remaining active claims through the bounded
steps as usual. At a merge of subtrees,
keep all the saved tracks from each. When
the tree is finished we have one simultaneous
diagram D containing the saved tracks of
every exit. No test requiring a YES for
one of the as yet unexamined payments was
assumed in computing D.

### Rules on a saved track

At creation duplicate a whole track with
the **same points and keys**. Impose no
new relation beyond that exact copy.
Copy the old letters forward in their
order, allowing common subdivision,
without any new emission, stop or cut.
A later selection in a gap leaves the
unselected residual pieces in order.
The index used by that later operation
does not remain on a saved track. A
new site of that operation has no reading
there. A common name for a group of gaps
takes first readings on each saved piece,
as on active pieces. If a marking device
such as the special index of [the auxiliary
tracks](end_calls.md#adding-tracks) is in
use, make the saved tracks after removal
of that device. No new such device reads
them.

These are ordinary protected pieces in
the diagram calculation. A placement is
made in a common gap, moving along the
saved piece without any change to the
table test. Include the saved tracks in
the joint orders for a bounded selection.
No result depends on a shortened word
through a saved track. At a cut on an
active track split the relevant common
keys, retaining the **whole** saved track.
A bounded join concatenates only active
pieces. Saved pieces go along unchanged.
This is one use of the [piece convention](promote.md#5-keeping-several-pieces-in-a-word),
[finite comparisons](runs.md#operations-on-these-descriptions)
and [interval calculation](end_calls.md#the-interval-lemma-being-used).
There are boundedly many exits and pieces
introduced in this way. This gives a finite
calculation with the usual coverage and
joint finite-demand promises.

In particular at a join we use one output
piece per appearance of an input piece.
Do **not** discard a later occurrence just
because the same gap occurs on an earlier
piece. Through an ordinary interval keep
each unselected old occurrence on its piece
up to its cut. For the J calculation, through
a bounded scan [keep one track per input
piece](reference_piece.md). Refine entries
at the selected positions inside that track.
The orders within
a final word are compared in the order of
its pieces. A gap has at most one first
reading per piece. A piece can have copies,
but two unrelated input pieces never need
to be mixed inside one output piece.
In particular apply the [prefix filter](piece_filter.md)
on the corresponding pieces, even for a name
also seen on an earlier one.
Record the finite ancestry relation on
pieces through these operations. Within
an ordinary interval it just follows the
same piece. A dropped piece has no active
successor. A copy of a dropped piece on a
saved track does not count as a successor.

## 3. What a final point means earlier

Fix a finite disjoint request of points
of D. Realize the whole request by the
diagram promise. For a request at S insist
on presence in the saved track of genuine
gaps at S. We can use this point in an
added selection at S with precisely its
saved readings, sets and bits there.

**Proof.** A displayed point may be the
common filling of several physical pieces,
including ones made **after** S. Follow the
realization back to S. Take just the pieces
of this point already present there, using
their relevant subdivisions. Their common
placement gives its first position on each
saved piece and the unions on the saved
auxiliary tracks. This follows by induction:
a subdivision duplicates an old incidence
in order, a minimum contributes its union
and first positions, and no new site is
ever added to a saved track. Retaining a
position only on saved tracks is permitted.
A demand at S cannot be justified by just
a gap created after S, even one in a place
with the right numerical coordinates.

Here is the physical convention for this
induction. An eventual split into several
residual pieces can be reserved in advance
at S. A placement using the unsplit gap
in an intervening operation is between
the corresponding residual pieces. The
later split does not create a new occurrence
on the saved track except as such a
subdivision. If several points at S are
required, carry them all back together.
Separate disjoint requests have separate
pieces, and each use can reserve a further
piece by a common ordered split. This
holds also under identifications in the
construction of a diagram. The physical
interpretation of [minima](end_calls.md#minima-and-unfilled-pieces)
puts a placement on each constituent and
retains unused pieces separately. No
extra position is needed at the point of
a bounded selection itself. The latter
was already allocated in the lifting of
the demand. The same argument applies
to the intermediate ordinary selections
of that realization.

Hence an added placement can reserve
an unused small piece **just before it**
at every constituent already at S. In a
later word, as long as that particular
place survives, the earlier piece is
present as well. Do not put any later
placement between them. An intervening
word cut can discard both. A common
filling with a still earlier constituent
can make the *first* displayed occurrence
of this point in that later piece earlier
than the one being followed. It cannot
make it later than a surviving occurrence.
This proves the assertion and its additional
comparison used below.

## 4. Payment of a new mark

A node at S is a passing end selection on
the saved data there. Use disjoint points
of D. Check its real profile, ignoring the
copies when testing the ordinary table.
A first payer for a label must meet the
old payment tests there, including presence
on the saved prefix P on every flagged W.

For a new mark m consider each W at S on
which it is emitted. Its place is in the
block at the first placement of its trigger.
Keep as a reference the **point and piece**
of this first placement. Different words
can use different points. Use the exact
memberships, bits and direction requirement
of the site at birth.

There are two ways to pay this new mark.

### Bounded payer

Use an existing label for a strictly later
bounded step and index. Require the
[forward test](payment_roots.md#4-further-payments-on-the-diagram)
on the saved S tracks. On each W reading m
the label has its flag set, and the first
trigger point is outside that label's P
on this word. If it occurs on an earlier
piece of P it is not outside. Require
coverage of every set and bit and the
required type and directions along the
route. Thus the same prefix and costs
used for the original bounded payment
certify the new one.

### Ordinary child at S or higher

Choose a child at S or at a later exit T
on the path. Move the following upper
estimates along the path through T.

* Follow the reference on **every**
  contributing descendant piece of its
  word. Retain the reference on such a
  piece if the same point is present
  there. At each saved stage test this
  by its saved track. In particular omit
  paths cut off entirely. For incidence
  tests use the additional tracks saved
  just before the bounded steps.
* Use the ordinary set and historical-bit
  rules on these upper reading flags and
  the previous estimates. Carry all bits
  still owed. Test the required directions
  through the fixed changes.

At T require one eligible index of the
child. Test the type, directions and
all these set and bit demands. In the
saved real words at T require its first
occurrence strictly before the reference
point in **each** retained piece of
that word. In particular a position on
an earlier piece of the word is early
enough. With T = S this is just the
strict comparison at the parent trigger
in [the one-interval test](payment_roots.md#4-further-payments-on-the-diagram).
No index in a saved track can itself
act as a new binding. This is a test
on the real profile of a single added
call.

**Why this suffices.** At S every
actual reading of the new mark follows
the unused piece of section 3 at its
trigger. If that reading survives a scan
then so does its reference in the same
piece. Use a fresh position with no
other cut or bounded selection inside
the new block. The displayed first reference
may have moved earlier across a selection.
The [corrected piece rule](reference_piece.md)
keeps all the intervals from one scanned
piece together for this comparison. At a join
follow the contributing piece with its
own order on every copy. Thus every
surviving physical reading of the mark
has a retained reference at or before
its place, including when an additional
alias supplied the first position on
the piece. In this use of a saved point,
keep all its physical occurrences to
the end except for actual loss of their
word readings. An unobserved occurrence
can be given the empty filling. Taking
a first reading within a piece does
not require physically deleting a later
occurrence.

A possibly earlier reading on a **different**
piece is not the reference for a descendant
on this piece. We need neither agreement
nor a comparison across these two origins.
If a word loses the entire relevant piece,
that reading of the mark is also gone.
These implications prove the bit estimates
by the union rules and the payment comparison
by strict order. They apply also with no
ordered readers. The added mark requires
an actual payment in that case as usual.

## 5. One finite closure

At each saved exit consider all passing
node types. A type gives the exit, the
profile, and the **whole point comparison
in D** for a bounded selection there.
For each index retain first placements
in the saved pieces used by the test,
and witnesses for the union and presence
conditions. One per piece and auxiliary
track there, with one additional per
index if necessary, suffices. Since we
retain the first triggers on all real
words, this keeps every reference for a
new mark. The other stages of a chosen
point are part of its type. This does
not require preserving the unbounded
original set of comparisons in a node.

Start with no admitted types. Add a
node type if each new mark has either
a bounded payment of section 4 or a
child already admitted at an eligible
exit. For the latter try all joint
comparisons of the two types with
disjoint selected points. The tests
of section 4 use just those comparisons.
Iterate to stability and require admitted
types for all the first payers with
their prescribed tests. Test the old
bounded obligations as in section 2.
There are no other unpaid old labels
at the end.

Finiteness and joint realization are
as for [trees in one diagram](payment_roots.md#finite-least-closure).
Indeed D includes every stage used
in a comparison. Keep first derivations,
fix the roots, then extend each chosen
comparison to its children, avoiding all
other bare positions. Shared nonbare
keys allow the required child slots.
The admission ranks decrease. This
gives one finite disjoint request from D.
Realize it once and reserve the positions
of section 3 throughout the original
calculation. At each exit run all its
extra nodes in parent-before-child order
there. Use the reserved pieces and no
new output gaps. All selections pass.
Later intervals occur after their children
in the original syntax tree, hence after
the **parents** referring to those later
payers in a payment tree.

Section 4 proves every comparison.
The original old payment tests remain
sufficient because each missing real
payment at an ordinary step is now
made at its announced exit. Inserting
new passive marks in other places
does not alter any of those comparisons.
All restored letters use indices already
seen before them and cover their unions.
This proves soundness under the same
positive word conventions as the earlier
algorithm.

## 6. Why families suffice

For coverage take the concrete schedule of
section 1. In each interval retain all the
end reservations. For the moment keep the
old marks with bounded payments on their
original assignments. Put each other old
mark in the indicated bounded assignment
to a first payer. The usual exact prefixes
for these old labels are available. We
need not pay anything inside the original
ordinary portions.

For a first payer take the **union** of
all the end selections in its family.
Use every index in its original role.
Each selection has the same end profile,
so the first-index list on each word is
unchanged. Every occurrence of a later
index has a preceding occurrence of each
required earlier one in its own selection.
The union of identical set, bit and
presence data is also unchanged. Use
this [union rule](payment_depth.md#the-profile-of-the-repeat)
also at every other node in the family
forest. The first-payer comparisons of
section 1 follow on their exact prefixes.

For each reference to an ordinary child
use the whole next family and the stated
index. Where a new mark m is read on a
word at S, its reference point comes
from some specific original A in the
parent family. This was also A's first
placement of that index on the word.
The original m of A was made there
**before** this reservation. It survived
on that word at exit because the
reservation did. Other words can use
other members. At a bounded payment all
these original m's were labelled by
the same bounded step and index. Thus
the bounded forward test succeeds on
the original prefixes at S.

For an ordinary child consider any
reference retained on a descendant
piece at a later stage. In coverage
the requested position is a separate
unused piece of the reservation. It is
not identified with any unrelated
position. Each active descendant piece
in the specified route carries just
the copy of this position from its
ancestor, when present. A cut that
lost the original m on the way would
also have lost this position. Hence
wherever the position survives, there
is a reading of the corresponding old
m before it or earlier in the same
word. This last clause includes the
case where that m also comes from
an earlier list at a join. If taking
first appearances would remove a later
copy of m, keep it passively for the
comparison. The use of whole words in
joins and prefix cuts preserves the
implication. In particular, an even
earlier copy suffices for all bit and
set incidences of that word.

At the child's exit T this old m
therefore had an end reservation for
the paying slot strictly earlier,
by [the residual comparison](end_calls.md#a-useful-additional-comparison).
The same argument applies to T = S.
That selection is in the union for
the child. Its first slot therefore
passes the strict test. Each bit or
membership counted along the references
is charged to at least one corresponding
original m, so it is covered by the
common child profile. This proves
all the tests even if no one member
in the parent family supplied every
first position.

For separate uses of a family, split
the reservations into distinct small
pieces, preserving the strict comparisons
through the passive marks. All the
extra requests are finite because of
the ranks in section 1. Include them
in the concrete display lifted to D,
using the saved tracks through the
remaining history. The concrete coverage
of the word lemma applies simultaneously
on these tracks, including the points
used only in an earlier snapshot.
Thinning to the selection bound preserves
the comparisons and the prefix tests.
The resulting finite forest proves
admission by section 5.

### Consequence

This proves the claim. All old labels
are bounded in number. The finite
diagram calculation and the closure
then terminate. On rejection take
zero and on acceptance obtain a term
by printing or enumeration. Restore
[the pure or open convention](uniform.md#1-scope-and-the-spare)
and use `Q Mᵉ` as in [the original
count](bounded_choices.md#6-decision-and-return-bound).
Here Q counts requests, M ≥ 1 bounds
child tests per input row, and e is
the maximum ground-head count on
a path of the long witness. The
decision uses the known bound on the
first payers, not the unknown height
of these trees.

The point of the cross-interval test
is that a new mark of an added union
can owe a later ordinary payment even
when its several earliest readings
came from old marks with **different**
announced labels. A single old prefix
for their common future payer need
not have been guessed. The strict
comparisons follow the positions
directly through the history.

## 7. Checks

Run `python3 -B saved_words.py`. The
[program](saved_words.py) checks 11,664
point-presence tests. In 1,920 a later
reading would incorrectly suggest that
a point had already been available at
the saved time. Of 9,216 comparisons
on pieces, all 4,608 without later
aliases agree with the direct payment
test. In 528 an alias gives a stricter
condition. In 432 a comparison to the
first occurrence on the **whole word**
would be too strict. For instance if
an earlier unrelated piece gives q
then s, and a later piece gives q and
the mark, s is early enough.

In 3,000 controls with seed 210057 the
union of parent selections uses different
first members on different words in
2,643 cases. The program checks 27,023
incidences and 10,898 comparisons across
three rounds of joins and prefix cuts.
These are position and union checks.
They do not implement the diagram
calculation or verify the proof in Lean.
