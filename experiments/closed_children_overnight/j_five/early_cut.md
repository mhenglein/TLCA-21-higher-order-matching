# Clear old flags before introducing new reservations

Correction to the [successive-interval argument](successive.md#5-lifting-h)
and its [use with stops](cut_bound.md#5-earlier-certificates-later-tests-and-termination)
in the proposed [decision at J](two_pass.md).
This concerns how to preserve earlier certificates on the
**enlarged** finite demand used in coverage.

## The problem with checking only the old positions

On a word which can shorten, let # denote a passive
mark of an old label. Suppose the word is x # y and
the prefix track for # contains just x. On a demand
for x alone one can clear the flag by clipping the
word before #. One cannot then simply demand y as
well on that same real word. It might be a newly
requested reservation for repeating a call.

Thus the [filter](piece_filter.md) on the projected
old positions by itself does not check a larger demand.
The following rule avoids this inference. It uses
two features of the calculation here.

* Each label is charged to a **birth location**.
  There are no new marks of an older label during
  the interval. In particular use separate labels
  for different birth intervals even for the same
  bounded payer and index.
* In coverage the unprocessed continuation can
  keep one formal marker per old set flag, just
  after its recorded prefix. It records the
  earliest possible mark on this word. A clear
  flag needs no marker. There is no need to
  compare markers of different labels with one
  another. All its placements use the same gap
  order. Use exact prefixes relative to these
  markers in the still concrete continuation.

## Cut at the entrance

After all earlier snapshots, before computing
this interval's order bound, guess on each
shortenable real word which **old** set flags
are to clear during the interval. This concerns
loss of a reading. It makes no payment. For
these flags use the following bounded operation.

1. Retain on the word just the intersection
   of their prefix copies. Each copy is an
   initial segment of the word on the demanded
   pairs (piece, name), so this intersection is
   the shortest such segment. For no flags use
   the entire word. Do not shorten a protected
   word by this rule.
2. Reset the cleared flags and use the resulting
   real word as their copies. For the other
   labels intersect their prefix copies with
   this word and keep their upper flags. Keep
   all sets, bits and genuine gaps. Leave earlier
   snapshots intact. There is no new label in
   this operation.
3. For a remaining old set flag the interval
   need not clear it. At exit always truncate
   its prefix to the common part with the real
   word. They are comparable by prefix, so
   this retains any previously certified early
   position still on the word. For a flag
   already clear at entrance there is no new
   birth of that label. Keep it clear and use
   W directly. There is no additional prefix
   condition on late reservations in either
   case.

These are finite maps on the diagram. Presence
in the retained part is an intersection of
presence tests on the **same point in the same
piece**. Keep its old positions there. As in
the [diagram cut rule](runs.md#operations-on-these-descriptions),
a demand for projected points lifts to disjoint
old points with the required visible coordinates.
Any hidden coordinates can avoid the other
demands, respecting ties within one point.
The original diagram's joint promise gives
all these positions at once. For any fixed
demand the indicated prefixes are ordered by
inclusion. A common subdivision or minimum
maps prefixes to prefixes, so taking their
shortest commutes with that common filling.
This does not invoke distributivity of images
over arbitrary intersections.

For soundness clip the real word immediately
after the specified initial part, before the
first mark to clear. On a finite demand this
can be done even with no last kept position.
The [prefix invariant](payment_tracks.md#why-independent-cuts-are-safe)
places every actual mark to be removed after
that part. Other overestimates are safe. At
exit a truncated prefix remains safe. No
incidence of a real mark is being cleared by
merely forgetting a condition.

## Coverage and the old tests

Start with the old concrete continuation on
the current joint demand. Use the marker at
each designated prefix as an actual passive
separator for this comparison. Give it the
same progress through a scan as an unselected
occurrence. At a join take the earliest
contribution of the label, using whole words.
At a prescribed boundary cut keep or lose
it according to that prefix. At a label's
birth use the **first** of its concrete
occurrences. The subsequent rules act on
firsts. If several labels are indistinguishable
between consecutive gaps the argument can
use a separate formal marker in each copy.
No placement is made between coincident
markers. Earlier certificates check only
flags, incidences and comparisons on their
specified positions.

In an unprocessed ordinary interval take as
the flags to clear exactly the old markers
lost by the chosen exit, before the actual
payment test. A surviving marker stays set.
Since no new mark of such a label is made
here, the portion preceding its marker uses
only the placements of that initial part.
In each scan the response through these
placements is the same after removing the
suffix from that reader. For the earliest
of the disappearing markers the two runs
agree up to its loss. At the stop or cut
which lost it, the retained real word is
identical, including the emissions at a
stopping placement and all surviving unused
parts. Afterwards carry on identically.
This is the [prefix restriction](cut_copies.md#1-histories-with-cuts).
Other readers and cost data are unchanged.
Placements lost on this reader are still
made on their own gaps, even when invisible.
If the marker disappeared by an optional
clip, take the same retained part at that
clip. The statement includes the case of
a cut just before the marker with no intervening
placement.

Other surviving markers have their old
comparisons on the demanded positions.
If a disappearing marker and a surviving one
have the same prefix, keep the latter as an
upper flag with this prefix. The comparison
does not require an actual surviving mark.
At a later entrance take that marker again
at its indicated prefix. Equivalently keep
the original first-mark annotations on all
demanded positions of the unprocessed
schedule. Every interval projects these to
its old tests. The extra unused parts never
act as placements of that old continuation.

Now apply the [count and lifts](cut_orders.md)
on this new entrance diagram. The old comparison
data for the continuation are preserved on the
joint projection as before. For old labels
that remain set, intersect the exit copies
with the real words. An old required position
of a prefix has its same real position and
so survives. An excluded position is not
added by shortening. This remains true if
the firsts are taken on the common projection.
All extra reservations can now be included
on the real words on which they actually
survive. They are never subject to a demand
for equality with an independently shortened
old copy. An old clear label has no new
marks, so its full real copy is correct.

For **new** labels, first include the whole
actual demand, with the extra reservations,
then use exact prefixes up to their earliest
marks. This is the ordinary coverage direction
of the prefix rule, with synchronized cuts on
the common parts. It adds no track to the
count just made. At the next boundary keep
the indicated markers on this enlarged finite
demand. A forward test at a bounded payer can
use only the common bounded label for the
birth interval of the node's own site. Thus
an earlier pending tree which refers to such
a label at the current exit uses that label's
exact prefix on the old positions, as in
the original calculation. This establishes
the order of operations through the next
interval. It never assumes one particular
realization can be enlarged after a test.

## Checks

Run `python3 -B early_cut.py`.
The [program](early_cut.py) takes 1,400 histories
with seed 210081, three readers, two old labels,
up to three pieces per reader, and up to six scans.
The first reader is protected. It checks the call
lists and outputs on 14,811 reader steps. It shortens
1,043 first lists. All 4,200 final words agree,
including surviving right reservations. A separate
37,179 comparisons check intersection on comparable
prefixes through common fillings. In 2,610 a clear
test on the projected names alone could fail on
bringing in an omitted part. This is a local test,
not an implementation of the interval decision.
