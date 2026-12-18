# Passing intervals through a bounded tree

**A computable sufficient return bound at J.**
In the [passing-interval argument](many_readings.md)
we can drop the bound on entry gaps, even when a
bounded step combines the output of several earlier
intervals. Use the [finite diagram of entry positions](diagram_readings.md)
instead. It is essential to charge the labels for
a payment to the stage that **makes the debt**.
Counting the later labels on the earlier diagram
could give a circular estimate.

This is an ordinary proof for [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).
We use the positive word reduction and its previously
proved finite-description lemmas. We do not deduce
an unconditional solution at order five.

## 1. Scope

At one atom o of order one use
`ord(A → B) = max(1 + ord(A), ord(B))`.
The target `J = λg:(o → o) → o.g (λv:o.v)`
has order four. Allow unknowns up to order
five with repetitions. Use αβη, simultaneous
capture-free substitution and the [prepared
lists](rows.md#3-removing-nesting-from-the-input).
Retain [the Exit condition](choice_words.md#4-a-reduction-with-boundedly-many-changes-of-colours)
and the [bounded syntax tree and printing](bounded_choices.md).
The ordinary intervals used here pass, with no
shortening. Ordinary empty probes pass without
new emissions apart from the supplied reserve.
The individual bounded steps outside these
intervals may include stops, optional cuts on
allowed words, repeated lists and joins.

These are sufficient conditions on the
schedules used for coverage. For instance
one can check the passing conditions on the
finite ordinary tables in the coverage choices.
Ignore operations for which no permitted
selection is possible. A finite overestimate
is allowed, as in [the input test](bounded_choices.md#the-input-test),
without its one-parent requirement. A failure
only means this test is inconclusive. In
particular, a copy tracking a prefix up to a
debt can still stop there. This is a device
of the finite algorithm, not a stop in the
ordinary calculation to which we apply the
ordering proof.

## 2. The certificates to preserve

Here are the ingredients from the earlier
proofs and the convention for combining them.

1. A [payment label](payment_tracks.md#2-the-finite-information-at-a-boundary)
   covers a collection of marks with one
   designated payment. It carries a set
   and bit union, and on each word W a
   flag and a prefix P before every such
   mark. An unset flag asserts absence
   and uses the full W. A set flag need
   not be witnessed. Check type and
   direction eligibility individually at
   birth. These prefixes have the ordinary
   [boundary and join rules](payment_tracks.md#4-individual-operations-and-joins).
   In particular a bound for an old
   label can be passed through a step
   without retaining the identities of
   all its marks.
2. A payment may be at a specified bounded
   operation and index. Otherwise attach
   a finite tree to the label. Its root is
   a passing end selection at the exit of
   the designated ordinary interval. Its
   children are end selections at the same
   exit or further up the path. Use the
   [saved-word tests](saved_words.md#4-payment-of-a-new-mark)
   on every edge. A new mark can also
   use the forward comparison for a
   bounded payer. The tests refer to
   actual word pieces at saved stages,
   not just membership in a word with
   its different pieces identified.
3. In the **base calculation** leave
   these added trees out. Use only their
   demands for positions and comparisons.
   At each exit save the real words, prefix
   and auxiliary data and all genuine
   gaps, with the [same convention](saved_words.md#2-the-calculation-without-the-extra-trees)
   before bounded steps. Subdivisions of
   old pieces persist even on saved tracks.
   New births have no positions on them.
   One ordered track per piece keeps the
   route of each contributing list. All
   orders of required positions are finite
   in a particular witness.
4. Given a bound on the number of labels,
   the [finite diagram algorithm and least
   closure](saved_words.md#5-one-finite-closure)
   decide these certificates. This needs
   no prior bound on a tree size. In
   coverage one may exhibit actual
   finite trees, with a joint demand for
   all their reserved positions and all
   the comparisons of item 2. The finite
   algorithm will find admissible types
   for them. The [simultaneous choice of
   disjoint points](saved_words.md#3-what-a-final-point-means-earlier)
   gives the converse for soundness.

For precision, a demand here always includes
the finitely many unused positions needed
for the rest of the calculation. These
include any points of the payment trees.
Keep separate positions for different
uses. A tree placement is not itself
a consumed letter of the base calculation.
Reserve its location even if it has no
remaining active reading. Every test of
an existing tree on an old demand uses only
the following data.

* The orders on the specified pieces, with
  the identity of each point and its presence
  on each of them, including prefix copies.
* The genuine-gap, membership and bit data,
  the flags and the fixed table and path choices.
* The ancestry of the **pieces** at successive
  steps, with loss of a particular reference
  on a particular piece tested by presence
  there.

To see the last assertion, a child tests
the first occurrence of its paying index
against each retained reference on its
indicated piece. Presence in an earlier
piece of a concatenation does not identify
that piece with a later one. At a bounded
step the forward test uses the saved label
at the parent's exit. The orders of any
hidden witnesses used to derive the
diagram are not tested. Thus when the
diagram is recalculated we do not have
to preserve an old numerical key, or
a chosen comparison of hidden keys. We
do have to preserve the word orders and
incidences of the requested points
simultaneously.

## 3. Introducing labels and computing the count

Fix one finite choice of the bounded tree.
Read it from leaves towards the root.
Keep the following refinements of the
labelling conventions.

* For payments at bounded steps one may
  use a different label for each **birth
  location**, bounded payer and index. A
  birth location here means a particular
  bounded step, a leaf or a whole ordinary
  interval. In particular all the members
  of a family of copies at one site with
  a common bounded payer have the same
  such label. There are already boundedly
  many of these labels.
* For bounded births, including leaves,
  allow one ordinary first payment per
  mark. For each ordinary interval allow
  its own list of first payments for the
  marks made in that interval. They can
  have different destination intervals.
  A label for one such payment collects
  only births from its own interval.
* Start a label at its birth location.
  At an interval entry start it with
  empty data, clear flags and P equal
  to W. This just duplicates a track
  with exactly its old positions and
  keys. At a join, a different child
  with no such label supplies the same
  empty data with its whole words.
  When an earlier copy would have been
  clear, duplicating its real word now
  has exactly the required effect.
  No earlier payment-tree test consults
  the prefix of an ordinary label not
  yet born. For a bounded forward test
  use the label for the birth interval
  of that **node's site**, available at
  the exit where the test is made.

We may guess the finite step or destination
interval, slot, directions and table data
where needed and check them later. A first
payment already specified by an earlier
label uses its own root. It does **not**
require one of the first labels charged to
the destination's births. At the destination
keep all the incoming labels and apply
their existing tests.

Here is the finite computation of the
bounds.

1. Use the bounded operations, products
   and [interval calculation](end_calls.md#the-interval-lemma-being-used)
   up to the next interval entrance.
   Keep the saved tracks. Do not yet
   require admission of the old ordinary
   payment trees. Keep the label data and
   the saved positions for that later
   test. The calculation returns finitely
   many possible diagrams, each with its
   joint finite-demand promise for the
   base calculation.
2. At the entrance use the [diagram
   count](diagram_readings.md#4-a-count)
   for ordinary births needing ordinary
   payment. Take n large enough for all
   entry pieces, including the already
   active P copies and saved data. For
   an ordinary group refine by the exact
   pieces of the real words on which its
   marks are read. All the labels of a
   gap relevant to this ordering proof
   are finite, including incidences on
   the additional tracks. Count the
   groups by type, direction requirement,
   set and cost data, destination and
   the indicated reader and piece choices.
   These depend on the finite tables and
   entrance data. They do not refer to
   new payment labels of this interval.
   Sum the bounds, using one for a
   group with no ordered readings.
3. Use a maximum over the finite entrance
   choices. Introduce the new labels
   with this bound. Apply the ordinary
   base calculation including their
   prefix copies. It gives the diagrams
   for the continuation in 1. A diagram
   with no compatible later payments
   need not be removed at this stage.

There is no loop in this count. In 2
we use no prefix track for the labels
to be introduced in 3. If a computation
keeps the bounded-step labels from the
outset, it can also start them as in 3.
If an earlier root or one of its children
will run at the present exit, the tree
can reserve points there. Its length
does not add tracks. The issue is
whether postponing those tests still
allows the orders required in a solution.
We prove this next.

## 4. An entrance with unfinished payments

We give a coverage induction. Start with
a successful concrete schedule. Its word
order is the first-reading order on each
piece. Before any changes one may separate
all unused pieces for subsequent demands.
Keep the actual payment assignments of
marks not yet processed.

At a stage of the induction use the following
description of one witness.

* The processed part is represented by
  entrance diagrams with their labels
  and saved tracks. In them specify
  one finite disjoint demand giving
  the positions needed by the remaining
  calculation. In particular keep all
  positions still referred to on the
  earlier saved tracks.
* The rest is a finite concrete calculation
  on these positions. Incoming labels are
  processed by their flags, prefix words
  and unions. Births in the unprocessed
  part have their actual assignments and
  positions. Keep all required unused
  subpositions, including any subdivisions
  required later. Retain each previous
  payment tree as a finite certificate
  satisfied on this combined display.
  Its nodes can use exits in the still
  unprocessed part.

Here and below an output gap standing for
several pieces can be used as one concrete
position per track by a common filling.
The [minimum rule](end_calls.md#minima-and-unfilled-pieces)
implements it physically whenever the
calculation is realized. We can split it
before its different uses. A position of
a previous certificate is never required
to supply two incompatible placements.

At the start there are no earlier tests.
At bounded steps use the ordinary bounded
calculation. Each new bounded birth with
ordinary payer can have the single payment
tree obtained from its actual later call,
taking its end selection and repeating
the procedure at its new sites. This
terminates by the original chronology.
Use the [coverage argument for families](saved_words.md#6-why-families-suffice)
with singleton families. Actual assignments
of sites paid at bounded steps use their
bounded labels. At any later site where
such a label is needed the concrete
continuation can already keep its exact
prefix. The number of possible bounded
labels was independent of the new count.
For a previous certificate one may have to
retain positions in an earlier branch of a
join. Take the product with those saved
tracks unchanged.

The remaining induction step is an ordinary
interval H. Work with exactly the current
finite demand in its entrance diagram,
including all old positions just described.
The orders needed for later comparisons
are not fixed as constraints on arbitrary
demands in that diagram. **The base
calculation** promises every finite
disjoint demand of the given types before
we attach the payment trees. We will
replace this demand and then supply the
certificates for the replacement. We
never assume that the original trees
would remain valid on every demand.

## 5. Lifting H

For the application with cuts, [clear disappearing old
flags at entry](early_cut.md) before the count. A test
on old positions alone need not hold on a later enlarged
demand. The correction leaves protected words intact.

Apply the diagram order argument of section 3
to the births in H. It considers **all** the
following tracks.

1. Keep one track per real piece. Use the
   real table on the concatenation. Keep
   one track also for each piece of P of
   each earlier active label. No such label
   acquires a new mark in H. In coverage
   P follows the same scan through its
   initial part. Its local list is a prefix
   of the passing list. There is neither
   a stop nor an independent shortening
   needed for it here.
2. Keep all already saved pieces, including
   saved prefixes and saved genuine-gap
   and membership tracks. They have no
   new emissions. If an entrance order
   of auxiliary data is present, it can
   also be retained passively for this
   proof. Use the actual unions for new
   memberships and costs. No comparison
   for a payment depends on the chosen
   auxiliary order for a fresh membership.
3. A new label from H need not yet have
   a prefix track. Instead include the
   actual individual mark positions in
   H. Keep all the new occurrences of
   each mark in the lift.

Every expanded input is a valid demand of
the diagram, as in [the position proof](diagram_readings.md#2-which-copies-can-be-requested).
In particular flags and earlier pending
labels are fixed for this diagram. Its
boundary promise ensures that P is an
initial part of W on the demanded names.
It is not permissible to choose P and W
from unrelated realizations. Additional
input copies come from a single demand,
including the original incidence of each
gap on each P. When a word has several
pieces, the copy calculation retains the
order of the placements on every piece.
The first indices in the concatenation
are the same in each replay, including
those on the prefix word itself.
The ordered emissions inherited on these
tracks are precisely those of their
respective scans.

An old reservation used by a tree is
treated as a demand for its **particular
unconsumed piece**. If the old gap will
be subdivided, give the reservation its
own unused place in that subdivision.
No additional call uses that piece for
another purpose. This convention applies
also where a reservation began earlier
and now only has saved readings. At the
output of the lift take the common
projection for every old unused position
needed by the continuation and the trees.
There are the following consequences.

* First order of these positions is
  unchanged on **every** saved piece.
  It is also unchanged on each active
  piece and on the earlier P pieces.
  A common name is represented by the
  indicated positions together. Each
  constituent in the ordering proof
  has the right label and incidences.
  At the diagram level take this
  minimum on all tracks simultaneously.
  No missing occurrence on one piece
  is supplied just by an occurrence on
  another. Later a still finer common
  subdivision, if needed, retains these
  incidences.
* On the real words the merged first
  order of projected positions and
  marks born in H is the old order.
  For marks paid at a bounded step,
  assign all copies the original bounded
  label for H. The first mark of a given
  label in each word therefore has the
  same prefix **on the projected positions**
  as before. Its flag on the word is
  unchanged. This checks even a previously
  chosen tree node at H which uses a
  bounded forward comparison to this
  label. The union costs and set data
  are unchanged. A label for an earlier
  birth interval is already handled by 1.
* Old payments within H of its own
  births have the copied assignments.
  An external payment for a mark born
  in H is still valid for every one of
  its copies. Indeed an old earlier
  position is before every copy. At a
  prefix cut take the first readings of
  the projected positions and of the old
  marks. An extra copy does not survive
  a cut dropping its first reading. At
  a whole-list join the first contributing
  position and all set unions are still
  the old ones. See the [continuation
  argument](move_copies.md#5-passing-on-the-old-calculation).
  In particular each active incidence
  of an extra mark is still covered by
  the old incidences at the next step.
  This statement includes new support
  bits imposed after the lift.

For a previously selected payment-tree
node, use the projected positions just
specified. On the saved stages, on this
exit, and in the continuation we have
exactly the comparisons in section 2.
The base calculation uses no payment-tree
outputs. The forward comparison at a
later bounded assignment and every
reference test therefore remain valid.
For the one simultaneous demand,
keep all required output
positions and all tree positions, first
as separate unused subdivisions, then
as the one common projection per old
position. Multiple physical pieces of a
projection receive the same filling.
They are not separately chosen copies
of a payment tree.

In particular this step does **not**
require that earlier labels or debts be
regenerated by the same earlier history.
The entrance diagram can supply the new
demand with other calls. Its prefix
estimates and saved readings, together
with the preserved trees, are what
certify those earlier calls.

## 6. Adding the new certificates

Now label the lifted H births with
ordinary payment. The count in section
3 suffices. For each representative
take the family of the actual payer's
occurrences and the same index.
Assignments to such first payments
can differ from the actual assignments
used in the lift. Keep the latter to
define the **next** families. They
increase in the old chronological
order. Above H these families can
still be singletons. The
[application to first payments](many_readings.md#7-first-payments-and-the-return-bound)
and the [family coverage proof](saved_words.md#6-why-families-suffice)
give all the new finite trees.

Here are details about using that
argument at an intermediate step.

1. The order estimate kept every
   physical occurrence of a new mark
   separately up to its assignment.
   At the destination, on each surviving
   word, an earlier occurrence of the
   representative has a paying slot
   with its reservation strictly earlier.
   For a later ordinary destination this
   uses the still concrete continuation.
   For a bounded reference use the
   common bounded label for the node's
   birth interval and step. Every member
   in the family at that site uses it.
2. At a new family node take the union
   of end selections, with the common
   profile. For a new mark at some
   trigger on a word the corresponding
   member's original mark was **before**
   that end reservation. This remains
   true on each contributing piece
   where the reference survives, or
   the earlier contributing occurrence
   suffices. Thus the next node in the
   tree passes the strict comparison
   and union tests. This is the same
   test even if the previous certificates
   chose different nodes at that exit.
3. Reserve extra pieces for these
   new trees. They can be disjoint from
   the old demands including the pieces
   giving old projections. In H take
   separate right reservations for the
   actual placements of the lift, after
   any whole insertion, as in the
   [end lemma](end_calls.md#residual-lemma).
   Their later appearances are followed
   as separate passive pieces. They are
   **additional** to the common fillings
   of section 5. In the still concrete
   part, duplicating a required use of
   an old reservation means an adjacent
   subdivision, with its specified side
   of any later cut. None of these
   choices moves a reference across a
   strict comparison. Unused additional
   positions do not affect first indices,
   memberships of selected indices or
   the old label tests.

Run the finite base calculation through
H, omitting the ordinary payments but
retaining the new label tracks. The
actual history above is a concrete
coverage witness. Its new prefixes can
be taken up to the first mark of each
label. In particular the stops on those
new tracks are handled by the [interval
algorithm with prefix tracks](payment_tracks.md#5-effectiveness).
They were not assumed to pass in that
algorithm. On the old tracks the joint
demand of section 5 was legitimate at
entry. Keep the new tree positions as
well. The [finite coverage on pieces](end_calls.md#the-interval-lemma-being-used)
and common minima therefore give one
of the exit diagrams with a demand
for all the positions, preserving the
required orders and incidences. Old
saved tracks are included throughout,
even for a position no longer on any
active real word.

This restores section 4 for the next
interval or bounded step. The proof
has used the coverage half of the
diagram argument for each **particular**
finite calculation and the joint
demand half for the alternative inputs
of the lifts. It did not require a
bound for all possible completions
of a fixed diagram.

## 7. Decision and simultaneous returns

Induction reaches the root with a
bounded number of first labels, with
all required finite tree tests witnessed
on one display of the final diagram.
Hence their types are among those
admitted by [the finite closure](saved_words.md#5-one-finite-closure).
This proves coverage. The soundness
direction of that closure uses the
labels and comparison tests, not the
bound or any of the lifts. It gives
a real calculation in one realization
of the joint demand. The [word and
syntax proof](bounded_choices.md#6-decision-and-return-bound)
then prints a witness.

There are only finitely many bounded
alternatives. Use the bounds over all
required alternatives and distinguish
the [open and pure conventions](uniform.md#1-scope-and-the-spare).
A negative decision gives zero. On
acceptance find a long witness with
maximum ground-head count e on a
branch. Use `Q Mᵉ` for Q requests and
M ≥ 1 bounding the number of child
tests per row. Thus the bound is
computable. It is a bound sufficient
for a witness, not a bound for every
solution.

In particular this argument makes
**no assumption on the number of gaps**
delivered at an interval entry by the
earlier parts of the bounded tree. The
calculation uses their diagram and
the earlier label count. It does
assume passing ordinary intervals and
the stated syntax and empty-probe
conditions. A stop inside an insertion
can leave a mark without the later
part of the gap needed in a replay.
That problem is not handled here.

## 8. Checks

Run `python3 -B successive.py`. The
[control](successive.py) compares
the original words with expansions
having two to five copies, ordered
independently per entry gap. It uses
four words with two pieces each,
including repeated input readings.
Each of 750 histories has seven passing
calls with repeated indices allowed.
New sites can be put at different
indices on different words.

With seed 210065 the test checked
52,136 first lists in the extra
copies, 6,000 saved pieces with
incoming prefixes and 6,000 new
prefixes. It then made 4,500 joins
with cuts, comparing 27,377 retained
reference appearances in the pieces.
The [diagram tests](diagram_readings.md#6-checks)
check the separate expansion step.

These are finite tests of the transfer
of comparisons. They do not run the
full word decision, construct all
payment trees or give a Lean proof.
