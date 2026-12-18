# One prefix per paying slot

**Word theorem.** One slot at one prescribed call can pay
arbitrarily many marks. The call can need several earlier
slots at unrelated positions to do so. For any given bound
on the number of calls used as payers, the existence question
below is decidable. There is no bound on the number of calls
made, or on the debts they create, in the search.

This is an ordinary argument for [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).
The [next argument](payment_depth.md) treats an unbounded
number of paying calls under a condition on chains. These
are steps towards the return bound at J. Neither condition
is assumed for general matching.

### Idea

Take one slot s at a call still to come. Label all the
marks to be paid by it. On each ordered word keep an
extra copy ending just **before the first labelled mark**.
Testing whether s occurs on this extra copy amounts to all
the required strict comparisons on this word. The same call,
with the very same selected positions, has to work on all
the copies.

The extra copy can stop when the real word passes. We use
the interval calculation that already allows different stops
on different tracks. Two points need checking.

1. A computation of that calculation can clip a copy
   independently of its original. We must justify a payment
   proved on the copy and a decision to drop all its debts
   on that word.
2. New instructions at joins are on **whole lists**. If a
   copy outlives its original, its extra portion could supply
   a spurious early position in the next list.

## 1. Problem and scope

Use the [order-five words and hypotheses](end_calls.md#1-scope-and-word-operations).
In particular the applications to terms use o of order one,
arrow order `max(1 + domain order, range order)`,
`J = λg:(o → o) → o.g (λv:o.v)` of order four,
αβη and simultaneous capture-free substitution.
The unknowns have order at most five and can be repeated.
Use the [finite tree](bounded_choices.md#2-the-finite-tree-of-operations)
with its Exit condition. We do **not** use the rank
hypothesis of the end-call test.

For the theorem on words fix a bounded tree of individual
operations with unrestricted-length ordinary intervals.
Read it from the leaves up. Include the choices of
colours, directions, endpoints and allowed scans.
Inside an ordinary interval assume passing empty probes
with no fresh emissions apart from a free common reserve
already supplied. Keep the conditions on prefix shortening
from [the setup](end_calls.md#1-scope-and-word-operations).
In particular on a word allowed to be shortened each
retained event depends just on that word's selected
prefix. The other results do not depend on this word.
A set may use the complete selected list on a protected
word. There is no condition on orders or shared parents at
a trigger. Even a stopping event can emit any list.

Recall the [payment rule](bounded_choices.md#placing-indices-and-paying-marks).
There are ordinary gaps, which can be left empty or
subdivided in common order. A mark is an occurrence
requiring one actual choice of a later slot. For a
proposed slot the table tests type and directions, inclusion
of membership and bit costs, and prior occurrence on
each ordered reader of the mark. A mark even with no
readers needs a slot. A call can be used at any number
of earlier marks. Ordinary steps leave unselected names
in order through the retained part. No test counts
unused gaps. Historical bits satisfy [the union rule](word_joins.md#5-support-tests-made-before-the-binding).
In particular the tests for passing through a bounded
join need the inclusion after filling the sites. A mere
inclusion of the current gap names would not suffice.

Designate finitely many individual steps as potential
payers. It is enough to do this for **all** the bounded
scans and to isolate a given finite number of additional
ordinary calls as individual steps. The latter keep their
ordinary rules. Inside the remaining unrestricted intervals
no payment is made. Every mark, however produced, must be
paid by a designated step. A mark born at such a step must
be paid **strictly later**. A new mark cannot be paid when
it is made.

**Claim.** This problem is decidable. The procedure is
sound for legal schedules with the usual positive word
promises. It covers the concrete schedules before any
optional identifications of gaps. Thus the claim can be
used with the [matching coverage and printing proofs](bounded_choices.md#6-decision-and-return-bound).
As usual a weakened prefix is allowed on words ending in b
where the earlier comparison permits it.

## 2. The finite information at a boundary

One label a means one pair (designated step, slot).
Guess the bounded steps' finite data in advance, including
the slots and their directions. Check them when making
their selections. At every birth label each mark by a pair
strictly later on the path to the root. A separate choice
at each ordinary call is allowed. Check compatibility of the
type and directions at birth by restricting the proposed
later profile down this fixed path through the bounded
operations. This is the finite [direction test](bounded_choices.md#the-marks-and-their-labels).
It is independent of whether an ordered reading survives.
If the push through a bounded operation uses a finite
relation, take the inverse image of the allowed choices
down the path. For the actual rules each inherited colour
must get the same direction throughout.

Drop the marks as positions in the calculation of gaps.
Keep all their free gaps, including their guards. For
each label retain the following data up to its payment.

* Take the union of the required set memberships and
  historical bits over all its marks. An upper estimate
  is allowed. At a new support condition include the
  corresponding bit if some such mark occurs in any of
  the specified lists. This is a union test. No test
  asks whether the *same* mark occurs on two lists.
* For each ordered word W keep a flag and, for a set
  flag, a word P of gaps, one per label a. A clear
  flag asserts that W contains no a-mark. A set flag
  permits any number, including zero. P is an initial
  part of W, possibly empty. Every gap in P is strictly
  before **every** a-mark there. Use P equal to W for a
  clear flag.

In these rules W is the list of relevant gaps in
first-reading order. Marks can be thought of as passive
positions between readings. A gap split into pieces has
one position per retained piece. There can be many marks
between consecutive positions. In a covering run take
the exact flags and the full prefixes to the first mark.
No knowledge of the orders of two labels' marks at the
same boundary is needed. They will receive no placements
there. The guards are ordinary positions, not promises
that a label has already been paid.

For purposes of the proof one can always realize a
finite display on just its demanded gap names. Unused
positions take identity. Several gaps given a common
word can be treated as one name by minima as in
[the physical interpretation](end_calls.md#minima-and-unfilled-pieces).
Keep the actual marks themselves separate. On a word
the first occurrence of a common name before the first
a-mark puts it in that prefix. Later copies after the mark
do not negate it. If it is later split in this prefix,
the consecutive pieces are all still early. Membership
and earlier bit tests use the unions of its constituents.
The same placements in them give all these unions even
for a piece missing an ordered reading.

## 3. Running a whole interval

Use P as an **additional ordered track** with common
names, not as a condition on an independently generated
display. A single selection of a gap inserts the same
index in W, all its copies and all the other lists
that read this gap. The real operation knows only its
ordinary inputs. On P scan by the same local ordered
table as W, with these changes:

* On the first **new** a-mark, stop this copy just
  before the mark. A block containing other new gaps
  first emits those preceding it. Ignore all other
  marks in this copy.
* If the local table stops earlier, obey that stop.
  A copy can always be shortened, even when its W
  is protected. Give the copy a passive b endpoint.

Keep existing names in order. In particular a
consumed placement inserts the new list between two
residual pieces, and the right piece is **not** before
a mark newly made there. Real W has no extra stop on
a mark. The fresh labels, arms and set data must be
the same choice throughout the operation. When P
extends beyond W on a shortened word, use the same
local probes there too. These may make readings of
fresh gaps not seen on W. Such gaps have their own
sites in the operation anyway.

For the finite calculation guess an upper set of new
incidences of each label on **protected** real words,
sets and bits in this interval. Here an upper set
just means a set allowed to contain extra incidences.
Disallow births exceeding it. At exit take the union
with the old estimates. There is no need to recognize
that all guessed incidences were actually generated.
Using the actual union of a run gives coverage. A test
on a protected word or a set never asks whether an
index is read on a shortened real word or a copy.
On each shortenable real word choose the final flag
at exit, as below.

### Why independent cuts are safe

In a physical run through the interval keep the
unpaid marks passively in W, whether or not they
are visible in the calculation of gaps. Consider
each pair W,P, with marks ignored in the comparison
of the gap sequences.

* The two sequences are **comparable by prefix**.
* If W has an actual a-mark, P is a prefix of
  the part of W strictly before the earliest one.

At entry this holds by section 2. For an ordinary
operation, both scans read the same selected indices,
in order, through the shorter common part. Every
retained old gap or new first emission there is
the same, until a cut or a first a-mark stops a
copy. Unselected positions are copied in place.
If an old a-mark of W survives, the old P covered
at most the part before that mark. In particular
a placement on P cannot come after it. The resulting
P still ends no later than the surviving mark.
If a new a-mark of W is made, P either stopped
before the trigger, or has this very trigger with
the same earlier index list. It stops before that
a-mark or earlier still. This also holds when the
real table stops at this same trigger. Thus the
assertions hold after the operation.

Independently clipping either track preserves
comparability. Clipping W can remove a-mark readings
but cannot leave one with an overlong P. Splitting
one common name in order, deleting gaps, and taking
minima by one common substitution preserve both
assertions. For the last fact, taking first
occurrences after a substitution maps a prefix
to a prefix. An occurrence of a merged name
before a mark in the shorter sequence witnesses
its presence before that mark in the longer one.
If the marked position is between two occurrences
of that name, the first one suffices. This proves
the assertions by induction, without requiring
that an arbitrary cut on P match a cut on W.

### Boundary filter

For an old flag in a succession of intervals use
[the earlier cut](early_cut.md) when further
reservations will be added after a lift. The
following filter itself is on one fixed joint
demand.

Use the orders and supports of the finite family
of gap names that will be kept. For each pair use
these tests on **each kept point type**.

1. A position in P must have a position in W
   in the **same piece**.
2. To clear a flag on a real word permitted to
   shorten, require also the converse per piece.

Use [the piece and name together](piece_filter.md)
throughout these comparisons. Keep repeated names
on separate pieces and pad missing final pieces of P
with empty lists.

For 1, comparability implies P is a prefix of W
on that family. For 2 they have the same gap list.
If an a-mark remains, every kept gap on W then
has a first occurrence strictly before it. Clip W
before the first such mark. This keeps all those
gap names and removes all its a-marks. For several
labels to be cleared use the earliest required cut.
Other surviving labels need no stronger demand.
It is enough to do this on the finitely many points
actually requested, giving unused gaps the empty
word. A later placement in a merged point still
has the same first occurrence on W and the same
membership and historical cost unions. In particular
clearing a flag does not delete the mark from the
syntax. Its other readings and its payment remain
obligatory.

Never clear a protected flag this way. If the flag
is known clear by the upper test, drop P and use
W itself for this copy at the next boundary.
With a set flag a shorter P is always safe. With
a clear flag on a clipped word use W as well.

The first test prevents spurious concatenations.
For example take an empty real list and a copy
still containing x, with no actual a-mark there.
Concatenate a real list beginning with an a-mark
before x. Using the extra x from the first copy
as a position before that mark would be wrong.

### Exact direction for coverage

Start with the concrete schedule, keeping the exact
prefix to the first a-mark on every W. Carry out
each step with these copies. Where the real list
is clipped, also shorten the copy to the retained
prefix if needed. If the real stop is before every
old and new a-mark, the copy reaches that same
stop. If an a-mark survives, either the earliest
one is old and the copy ends there, or the first
one is new and the copy reaches exactly its
position before stopping. These statements apply
also to two a-marks in a single inserted list.
Any boundary inside a gap can use a subdivision.
Thus the exact prefixes can be maintained. They
meet 1 and, with a clear flag, 2. This direction
does not assume the independent cuts given by
an arbitrary positive calculation were exact.

## 4. Individual operations and joins

**Paying.** At the assigned individual step test a
label a with designated index s on its input. For
every set flag on W require s to have a placement on
P. Require also every estimated membership of a to
contain s and its estimated bits to occur in the union
at s. Impose the usual implications on this union.
Type and directions have been checked for each birth.
These are requirements on **one** selection. There is
no choice of a different placement list for each P.

By the invariant there is a first s strictly before
every actually read a-mark on each of its words.
On a set it is already present. Restoring s at all
a-marks therefore affects no ordered scan or historical
test. This includes a payment at a stopping index.
Drop the information for the paid labels. The newly
made marks have their own strictly later labels.

**Other labels in a scan.** The following gives
explicit instructions for a label that is not paid.
When the flag is set put a single formal marker after
P in W for this calculation. In the absence of a
flag put none. Carry that marker past the selected
positions as an unselected occurrence and include
the newly emitted marks of this label. Take the
part before the first surviving marker or new mark.
If there is none, clear the flag and take W, now
on the output. Compute this separately for each
label on the same selection. There is no need to
order two markers with identical prefixes.

The formal marker is at or before all actual old
occurrences. If a stop deletes it, it deletes them
all. When retained it may underestimate the usable
prefix, which is safe. New marks have the exact
insertion positions in the selection. If the input
prefix and flag were exact, so are the resulting
ones. More explicitly, on old and new gaps keep
the first-reading convention, place the formal
marker just after the last gap of P, before the
next selected or unselected gap, and use the
common subdivisions for any placement within a
gap. All pieces of a gap in P precede that marker.
When P is empty the marker goes before the old
gaps. The instruction only uses whole lists or
parts split at the bounded selection and the
recorded copy P. It does not inspect intervening
unselected actual marks.

A permitted weakening cut can first cut W.
Restrict P through the same prefix if earlier,
or take a shorter prefix. In particular to remove
a label one can use the filter of section 3.
With gaps on neither side changing at a cut through
a group of marks, one can remove every label whose
first mark is there or later. Overestimating any
of these is allowed. For coverage one can retain
the precise flag choice of the actual cut, clearing
the indicated flags by the filter. No future
operation needs the presence of an actual mark.
Extra new leading emissions at a bounded step are
treated before reading any old gaps or markers.

**List join.** For each output W take the prescribed
concatenation of child words and fresh sites. For
a given label take whole child words up to the first
set flag or fresh mark of this label. At a set flag
append just the corresponding P and stop. At a
fresh mark stop before it. Set the new flag in
either case. Otherwise clear it. Keep first readings.
This gives the required prefix, since no earlier
list can have this mark and any actual occurrence
must be there or later. With exact flags and
prefixes it gives exactly the prefix to the
first mark. The same child or list can occur many
times. Its actual positions must be used on every
copy.

Set and bit demands are the corresponding unions
using the flags and old memberships, with all old
bits retained. In particular take union over the
lists specified by each support test, including
those whose words are not contributing to this
output W. The result bounds the charge of every
actual occurrence and is exact on the union when
the input data are exact. This completes the
boundary rules.

## 5. Effectiveness

The labels are finite. The number of distinct gaps
in any of W and P is not bounded by this argument.
Here are the details of implementing the rules by
the [finite diagram calculation](end_calls.md#6-deciding-the-calculation-with-fixed-marks)
for words without debts.

1. Keep one track per piece of a list as in
   [the rule on pieces](promote.md#5-keeping-several-pieces-in-a-word).
   A copy at entry can initially use the very
   same pieces and keys as W. On each membership
   or bit use the extra ordered track of [the
   unmarked calculation](end_calls.md#adding-tracks).
   Keep the special trigger for these tracks and
   the word of all real gaps. Thus a piece with no
   real ordered position can still be selected.
   A bounded number of first placements suffices,
   including one per index on each piece of each
   copy. All the words are finite in a physical
   witness. The diagram records their possible
   finite demands with no bound on length.
2. On the copies the output through a retained
   placement depends on just its selected prefix
   and the fixed table and labelling. A suppression
   can remove an index on a copy even when it is
   still on W. Never consult the presence of that
   index on the copy in testing the legality of an
   ordinary step. The upper sets in section 3 use
   only protected words, labels and union data.
   In particular they impose no such test. The
   projection to a prefix on an independently
   shortened W also preserves legality through
   the prefix. On the auxiliary words there is
   no clipping. This verifies the prefix condition
   in the [joint calculation with stops](common.md#4-the-projection-argument).
   A copy stopping inside a list at an a-mark
   is just a stopping table with that shorter
   emission list. Arbitrary orders of passing
   outputs are allowed by [the restoration lemma](restore.md).
3. The interval calculation therefore returns
   finitely many diagrams. On each apply the
   pointwise filter of section 3, restricting
   the point types. In particular a flag is
   chosen **once per word and label**, before
   the restriction. When taking a simultaneous
   finite demand from such a diagram, lift it
   to the unfiltered diagram first. The proof
   of the filter uses the realization of that
   whole demand. In coverage there is no need
   to identify any demands at this boundary
   before applying the filter, since every
   physical gap individually satisfies it.
4. For a bounded selection take all comparisons
   on real and copy tracks, including hidden
   positions of the same point. The first indices
   on P must be those of the initial part of W
   so represented. This follows also from the
   invariant in the realization of the comparison.
   To pass a formal marker through the scan,
   **scan P itself** to put the kept prefix
   in its own pieces, with the same fresh gaps
   before a possible new mark. A stop within P
   removes the old marker. In the absence of a
   new mark or stop the whole result on P is the
   required prefix through the old marker.
   In particular there is no need to locate the
   last key of an unspecified P inside W.
5. For an explicit cut one can cut each copy
   independently, then apply the filter. At a
   join copy whole pieces as prescribed, carrying
   their common keys. At a reset duplicate W.
   For a bounded operation introducing a fresh
   gap use just one new line on all its readers,
   including the copies. The [disjoint lifting
   rule](runs.md#operations-on-these-descriptions)
   at cuts and selected positions works on all
   these tracks together. It guarantees that
   requirements for a position on both a copy and
   its original are met by the **same** point.
   Use finitely many pieces over the bounded
   tree.

This decides the finite problem. For a yes,
realize the demanded comparisons, restoring
the marks and their payments as in sections
2–4. If the root has no pending labels this
gives a legal paid schedule. The realization
includes any extra ordinary steps used by
the unmarked construction. They were subject
to the label restrictions and to the copies'
scans as well. For coverage the prescribed
concrete schedule has the exact-prefix run
proved above. The two directions establish
the claim of section 1.

## 6. Checks

Run `python3 -B payment_tracks.py`. The [program](payment_tracks.py)
checks 46,170 small prefix updates, 7,928 of them
leaving a longer copy. In 2,750 cases remaining marks
can be clipped without losing a first gap reading.
It checks 32,400 choices with aliases, cuts and joins.
On two tracks, each with two marks of each of two
labels, it checks 291,600 choices of orders and
fillings against direct simultaneous payment.
There are 800 successes including 400 with opposite
orders of the two slots. Both boundary controls
fail when the required inclusion is tested.

These tests do not implement the unmarked decision.
They check the use of ordered words in the reduction.
The remaining question is how many distinct paying
steps have to be named. In particular an unbounded
number of callers can all use one slot of a single
call. An arbitrary chain in which each such call
needs another payer is a different issue.
