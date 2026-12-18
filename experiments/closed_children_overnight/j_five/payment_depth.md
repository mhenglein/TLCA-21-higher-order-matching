# Counting chains instead of calls

**A sufficient bound at J.** Under the Exit and
empty-probe assumptions below, it suffices to
bound the length of a chain of payments within one
ordinary interval. Such a bound gives a terminating
decision for that class and hence a computable
sufficient bound on simultaneous local returns.
Neither the number of calls in the interval nor
the number of marks at one level of this chain
needs a bound.

This gives a new test even when a payment needs
earlier positions outside the sites of the call
being paid for. The test in section 5 is sufficient,
and a graph cycle alone is inconclusive. This is
an ordinary argument for [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).

### Why a chain matters

A call A can need a later call B to pay one of
its marks. B may in turn make a mark. Repeating
B in order to combine several payments can change
the positions of B's outputs. It matters whether
the new mark can still be paid.

Use a common copy of B only for occurrences with
the same **plan of later payments**, recursively.
On different tracks the first placement in such
a copy can come from different old occurrences.
The new mark is late enough on each track,
possibly relative to different old marks. The
common plan makes all those comparisons apply
to **one** paying call.

## 1. The parameter

Use [the word setting](payment_tracks.md#1-problem-and-scope).
For the application the atom o has order one and
`ord(A → B) = max(1 + ord(A), ord(B))`.
`J = λg:(o → o) → o.g (λv:o.v)` has order
four. Use capture-free simultaneous substitutions
and αβη equality. The unknowns have order at
most five, with repetitions allowed. We keep
[the earlier conventions and Exit condition](bounded_choices.md#2-the-finite-tree-of-operations).
Ordinary empty probes must pass without fresh
emissions apart from a free initial reserve.
Arbitrary first-use orders, stops with emissions,
sets, historical charges and the bounded tree
of scans and joins are allowed.

Make a directed edge A → B when an ordinary
call A has a new mark paid by an ordinary
call B in the **same** interval. Count edges.
An interval without such an edge has height
zero. Use the longest path over intervals
as the height. The permitted payments to
individual steps or in strictly later
intervals are not counted. They can cross
only boundedly many boundaries along any
one path. All the actual choices of payment
are part of the certificate. We are interested
in a sufficient height for a solution,
not the largest among solutions.

**Proposition.** For a given integer h ≥ 0
there is a terminating test that is sound
for a legal word schedule of height at
most h and covers every such concrete
schedule. In particular one may have
arbitrary numbers of ordinary calls paying
marks from *other* intervals already at
height zero. Here and in the proof use the
[concrete and printed conventions](payment_tracks.md#1-problem-and-scope).

## 2. A finite set of plans

Fix a concrete successful schedule. We only
use it for coverage. Within one interval
make the [end reservations](end_calls.md#residual-lemma)
of every ordinary call. Thus for each of its
selected positions set aside a separate piece
**after** it, after the block emitted there.
Keep these reservations empty throughout
the rest of the original interval. A later
position in the same old gap has its own
subdivision. The reservations remain usable
even if made in guards at payment. Some
ordered readings may be cut off. No set
membership or historical bit is lost.
They give each call A a passing end profile
e(A). This includes the choice of operation,
slot directions, first-index lists, membership,
union and presence data, and the identity and
output instructions of *all* its new marks.
Include a mark even when the end variant makes
no reading of it. The underlying sites of a
call are specified in its finite syntax.

Give every ordinary call a plan as follows.

* Record the identity of its interval and e(A).
* For each of its new marks specify its paying
  index and either the actual designated
  **bounded** step, or the **plan** of its
  ordinary payer in the same or a later
  interval. This is a finite tree, defined
  from the end back. A reference to a bounded
  step ends a branch.

Equal plans can have different actual selections
and different original lists on shortened words.
A plan does not record those lists. All occurrences
have the same list of sites to be paid, the same
end profile and exactly the same plan and index
for each ordinary payment. Record the intended
payer of marks from leaves and bounded steps in
the same way, using references to plans when
ordinary.

There is an effective finite bound on the
number of plans of height at most h. For
example process the intervals from the root
towards the leaves, so that all strictly
later intervals on the path have already
been processed. In one interval let d be
the number of possible end profiles, c the
maximum number of new marks, k ≥ 1 the
maximum number of paying indices at any
step, and v the total of the later plan
bounds and the number of later bounded
steps. A sufficient bound is b(h) where

```text
b(−1) = 0
b(i) = d (1 + k (v + b(i−1)))^c       0 ≤ i ≤ h .
```

Indeed the profile specifies all the sites.
For each one there are at most k times the
number of possible targets. The 1 safely
allows unused places in the count. A
same-interval reference has strictly smaller
height. All these choices can instead be
enumerated with the actual direction tests.
The number of original uses of any plan
does not enter the count.

## 3. Combining the repetitions

Leave every original call in the schedule.
Move payments to ordinary calls as follows.
Add at the end of each interval one designated
repeat for each plan occurring there. Execute
larger heights first, in any order at the
same height. Use a distinct actual binder per
repeat. At a repeat take **all** the reserved
selections of the occurrences with this plan,
using each at the same indices. Never place
an index in a new gap of another repeat.
All reserved pieces are available disjointly.
Only the old comparisons with those pieces
are needed.

### The profile of the repeat

On a given track the first-index list of each
contributing selection is exactly the list of
the common end profile. In any interleaving,
every occurrence of a later index has a preceding
occurrence of every earlier index in its own
selection. So the first list is unchanged.
Set inputs, bits and placement presence are
unions of identical data. Thus the repeat
realizes the common passing profile. It retains
every old position on each track and set.
There is no capacity on the number of
placements. Afterwards one can keep only first
positions and witnesses for all the finite union
tests, with the usual free subdivisions. This
argument is the [union lemma](prefix_payments.md#2-the-finite-prefix-test)
for complete lists.

### Original marks

Ignore the payments at original ordinary calls.
Instead, give every original mark its original
bounded payer or the designated repeat of its
payer's plan, at the same index. Give each
new mark of a repeat the target specified
by the plan.

To verify the original payments, imagine the
original marks kept passively in their places.
This does not alter the succession of old
selections, first emissions, stops or joins.
At a payment the old rules already allow
omitting the mark's letter from the scan.
Until the interval of its original payer a
mark sees exactly the old tests in projection
to the original names. A new name of a repeat
is distinct and receives no placement in these
tests. Lift a cut to these extra names by
retaining the prescribed prefix on old names.
At joins take first readings of each name.
No two occurrences with different names are
identified by inserting such a repeat.

For an original ordinary payer B, consider
the remaining part of its own interval.
An old mark that was paid by B but is still
read at the end has the reservation of its
paying index strictly before it. Indeed this
was true just after the original placement,
including a placement in its own guard.
A stop losing the reservation would have
lost the passive mark too. This is the
[residual comparison](end_calls.md#a-useful-additional-comparison).
If a placement was itself stopping, this
last case applies. The first index in the
repeat is at least as early as the reservation.
There are no other changes of set memberships
or historical charges in the interval.
Hence the same repeat, not a separate choice
per reader, can pay **all** the original
marks assigned to it at that index.

An original bounded payer still has its
prescribed selection and earlier comparisons.
In both cases original marks acquire exactly
the authorised slot directions. There is
no obligation to leave an original mark
visible after its new payment.

### New marks of the repetitions

Fix a plan A and one mark m in its site
list. The original marks at this site of
all A occurrences are assigned to one
particular paying step and index after
redirection. They are all still pending
immediately after the repeat of A. For a
same-interval target this follows from
the strictly decreasing height.

Consider a track on which the repeat emits
m. Let j trigger it. The first j in the
combined selection belongs to a reservation
of some occurrence a with plan A. It is
also that selection's first j. Every
original placement through this one
survived in order on this track. In
particular this was the original first
j of a. The original lists through j
are the same and the original emission
of m was at this trigger. It preceded
the reservation. It could not have
disappeared by an intervening stop,
since the reservation survived. The new
m is inserted **in** that reservation,
so this track has a pending original m
earlier than the new one.

The original a can vary with the track.
On sets the end profile has the original
incidences of m, since a set does not
use a shortened track. At birth historical
bits of m are also covered by the original
group. Directions and type agree.

Here is the exact invariant up to the
assigned paying step.

1. For each ordered reading of this new
   mark there is a reading of an assigned
   original mark no later on that word.
2. Each required membership or bit is
   required by some member of that original
   group. An original member can be
   invisible and still have a bit.
3. The target and index are common to
   the group and the new mark. The same
   restrictions of directions apply.

The assertions hold at birth by the preceding
paragraphs. A retained occurrence after a cut
or scan still has its earlier witness.
A join may copy a word into many positions.
Take the first contributor of the **new**
mark to a joined word. Its witnessing
original contributes there or earlier.
Taking first appearances of that original
can only improve the comparison. The set
tests and each new historical bit are
incidence unions over contributing lists,
so 2 persists too. No operation on this
path has already paid a member of the
group, by 3. The argument includes passage
through further intervals.

At payment all original marks in the
group meet the test by the previous part.
The very same index therefore meets every
ordered, set and bit demand of the new
mark. This also proves validity when the
payer is a bounded operation and cannot
be repeated. No induction assuming validity
of the *new* debts of that payer was used.
This proves all payments simultaneously.

The new schedule keeps the required old
observations and adds only finitely many
repetitions. Their outputs may be left
unselected. A new mark must still be paid.
Its restored letter has an earlier index
on each surviving ordered word and a
placement on every required set, precisely
as for old marks. Thus the omission of
the extra unselected sites from the old
comparisons was legitimate.

## 4. The decision and count

Given h, enumerate the bounded trees as before.
At the end of each interval allow up to b(h)
designated ordinary repeats. The plans are a way
to bound this number. The decision need not
reconstruct the original calls from which a
merged selection was obtained.

Apply the [test with one prefix per paying slot](payment_tracks.md).
All payments go to designated steps.
Give each designated ordinary call an integer
from 0 to h. For each of its own marks in
that interval require a payer of smaller rank
if paid there. An ordinary birth in
the unrestricted part can use any such
same-interval payer of rank strictly below h.
In particular at h = 0 neither kind of
ordinary birth can use an ordinary payer in
this interval. There is no such rank condition
on a birth at a bounded step or a payment
across an interval boundary. The calls
designated as ordinary repeats are separate
from the original bounded steps in making
these checks. Give them no new privilege
to change a live endpoint.

This is a finite restriction on the birth
labels in the test. A resulting schedule
has height at most h. Conversely sections
2–3 cover a concrete successful schedule of
that height by using plan heights as ranks.
This proves the proposition.

**Consequence.** On any class in section 1
with a computable sufficient h, a sufficient
bound on simultaneous local returns is
computable. Use zero on rejection. On
acceptance restore the printed term by
[the original procedure](bounded_choices.md#6-decision-and-return-bound),
or enumerate to a witness after this positive
decision. Restore the [pure or open input
conventions](uniform.md#1-scope-and-the-spare).
For a list of size Q and a long body with
maximum branch ground head count e take
`Q Mᵉ` where M ≥ 1 bounds the number of
tests for one row to a single child in the
[original moves](tokens.md). Use the finite
sums and maxima of preparation where needed.
This is a bound on some witness, not all
witnesses. Trying h in increasing order
without a sufficient cutoff would not supply
zero in the negative case.

## 5. One finite criterion

In an ordinary interval form a graph on
possible profiles. These are the original
profiles before projection to end variants.
They include all finite choices including
placement data through [the finite count](end_calls.md#1-scope-and-word-operations).
Use enough vertices for all occurrences
in a concrete coverage schedule.

Draw an arrow A → B if a new mark of A
could be paid by some index in B. For a
finite necessary test require the type
and directions, all sets and bits, and
presence of the index on all protected
words reading the mark. On a word that
can be shortened, one may ignore ordered
readings altogether. Include arrows even
from one profile to itself when the
condition holds.

If the graph is acyclic on each retained
possibility, its largest path length in
edges is sufficient for h. Take zero for
an empty graph. A chain of payments in
the concrete schedule gives just such
a walk. The profile graphs can also be
refined by extra finite necessary tests.
The hypothesis is on the possible
dependencies, without assuming the
[rank test on reserved pieces](end_calls.md#rank-test).
A compatible ordering alone does not
show that a payment really works. This
is what the test in section 4 decides.
In particular a cycle of possible
dependencies need not occur in any
solution.

### Example requiring different plans

Take two ordered words. Every gap has
one membership colour, realized by
putting it in the corresponding set.
The words in the example include two
initial marks Z,T with guards, of colour
α. Their guards are g and l. The gaps g′
and l′ follow the marks.

```text
t      h  a  g Z g′  j  c
u      j  c  l T l′  h  a
```

Here a,c,g,g′,l,l′ have colour α.
The h and j positions have distinct
colours β and γ respectively. Only
the two words and four membership sets
are used. No other gaps are initially
allowed. There are no cuts. A step
uses its indicated first list on both
words and the exact indicated unions.

| Step | First list | Colours of the indices | New list |
| --- | --- | --- | --- |
| A | k | k takes α | G m K on both words at k |
| B | x s | x takes β and s takes δ | empty |
| C | x s | x takes γ and s takes δ | empty |

The fresh G,m,K have colour δ. The old
Z,T require k of A. The fresh m requires
s of B or C. There are no other debts.
The graph has height one. No x can be
placed in the fresh family of A, so
there is no prefix proof using just
that family. The positions outside it
are essential.

Make one A at a paying Z and one at c
paying T. Their end profiles agree.
Use B with x at h and s in the first
G. Use C with x at j and s in the
second G. These are legal payments
on both words, since h precedes a
on both and j precedes c on both.

No **single** A can pay both Z and T.
Its first k on t would precede Z,
hence the new m there would precede
j. Its first k on u would precede T,
hence that same m there would precede
h. The required x of B could not
precede m on u, and the required x
of C could not precede m on t.
There is no new source of colour
β or γ. This persists with arbitrary
free splits and repetitions.

In particular merging the two A's
merely by end profile would create an
unpayable m. Using two plans as in
section 3 works. This is an example
of the word rules, without a claim of
expressing exactly this library or its
restriction on front gaps by a matching
input.

## 6. Checks and open step

Run `python3 -B payment_depth.py`. The [script](payment_depth.py)
checks 57 possible nonempty selections meeting both
words of the example. Each of the 36 covering both
initial marks leaves its new mark unpayable. The
interleaving control checks 32,400 pairs of triggers
of a combined selection. In 21,600 cases the earliest
positions come from different old calls. With seed
211218 the remaining checks include 81,605 original
payment comparisons, 103,285 surviving reservations,
1,915 losses of the last reservation with a mark
remaining, and 33,433 readings after list joins
and cuts. These are tests of the invariant and the
obstruction. They do not implement the full decision
or verify the argument in Lean.

In particular, having one common profile for the
end selection does not itself bound the length of
a payment plan. It remains to bound necessary
same-interval chains when the graph is cyclic, or
find an alternative decision in that case. The
Exit and initial-probe conditions are separate
from that question.
