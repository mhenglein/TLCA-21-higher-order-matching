# Two readings per mark, any number of other words

**Computable sufficient bound for passing intervals.**
In the [order-five reduction](bounded_choices.md)
at the target J, suppose each ordinary mark to be
paid by an ordinary call occurs on at most two
ordered words in its birth interval. The two
words can vary with the mark. A new gap can be
shared by arbitrarily many other words with
unrelated orders. We obtain a computable bound
on simultaneous local returns with the conditions
below, including a bound on entry gaps.

The [earlier two-word proof](suffix_copies.md)
does not by itself allow those additional
readings of gaps. Directly moving a placement
to a deeper gap could reverse the order seen
by another word. We give the other words their
own copies of the required regions. The count
uses the number of regions, **not** their lengths.

This is an ordinary mathematical argument for
[issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).
It does not prove a bound for all instances
or give a Lean verification.

## 1. Scope

Order starts with one at o. Use
`ord(A → B) = max(1 + ord(A), ord(B))`.
Thus `J = λg:(o → o) → o.g (λv:o.v)` has
order four. Use αβη, simultaneous capture-free
substitution and unknowns of order at most five
with arbitrary repetitions. Use the [prepared
lists](rows.md#3-removing-nesting-from-the-input),
the [Exit condition](choice_words.md#4-a-reduction-with-boundedly-many-changes-of-colours)
and the [bounded choices and word reduction](bounded_choices.md).
Require the ordinary empty probes to pass without
emissions, allowing the initial reserve.

The new estimate applies to intervals of passing
ordinary calls with no shortening. It requires
a computable bound l on the number of entry gaps,
for example a given finite initial layout. Empty
entry words are allowed. Keep all passive mark
positions to the exit, including for calls which
have already paid their marks. Among ordinary
births with ordinary payment, possibly further
up the tree, require at most two ordered readings
per mark. Sets and historical bits are allowed.
These are sufficient hypotheses on the schedules
needed for coverage. There is no restriction on
the number of readers of any gap, including its
other occurrences on ordered words. Bounded
steps, including bounded births, are treated as
in the [family lemma](saved_words.md#1-scope-and-statement).

For example a finite sufficient test checks pass
and the number of ordered readers of all fresh
marks on the [finite libraries](bounded_choices.md#the-input-test),
where a bound on entry gaps is supplied. It
can count all marks regardless of payment.
Other intervals can use the already established
family estimates. A failed test is inconclusive.

Fix one group of marks of the same [type, directions,
costs and payment destination](payment_roots.md#2-how-many-first-payers),
refined by their ordered reader set. With no
readers or just one, a single representative
suffices. Write t,u for the two readers otherwise.
A representative is an original mark identity x.
It covers an occurrence y if on each of t,u
**some** occurrence of x is no later than y.
Different occurrences can win. We must cover
all actual marks, including the additions.

## 2. Two order facts

Use [the input in regions and the two lift
properties](copy_regions.md#1-input-in-regions).
In the central problem of this proof all the
marks under consideration have both readings
in the same [central region B](copy_regions.md#2-a-central-region).
Its readers F include t,u. Mark positions in a
given order are distinct. Input copies can be
expanded as in that lemma.

* If a set of pairs uses two different regions
  on t and u, take two copies of the whole
  calculation, each first on its own region.
  In the first copy choose the earliest t
  reading of that set and in the second the
  earliest u reading. Each chosen identity
  is available also in the other copy. This
  costs two. It works with any current
  collection of pairs and all the other
  comparisons persist under a lift.
* At different top keys in B cost at most
  nine for the entire set of such pairs.
  Use the [two crossing rules](suffix_copies.md#3-two-crossing-rules)
  with [interleaving at top keys](copy_regions.md#interleaving-at-top-keys).
  In detail choose c the least later key of
  a pair. An attaining pair covers all pairs
  entirely after c. Put a copy of the keys
  below c first, its remaining keys last.
  The two orientations straddling this cut
  cost two each. Those starting at c still
  need just their old pairs, since the copies
  of both positions are later. Repeat on the
  enlarged calculation cutting after c. The
  remaining two orientations cost two each.
  Each interleaving has an old display and
  a new display, each preserving all orders
  on the two readers. One can refer to the
  corresponding old key c in that display.

### Pairs left out of a smaller problem

Here is a precaution about the use of minimal
pairs. In a given group X mark all its minimal
pairs A in the componentwise order. Each pair
is above some member of A. In a rectangular
part with one interval on each word, let
Y be all pairs in the part above a member
of A in the same part. In the smaller problem
Y has precisely these minimal pairs.
We do not simply forget the other pairs
of X in the part.

Suppose the part is a middle gap in the
[supply lemma](copy_regions.md#3-starting-again-just-after-one-call).
When testing the other pairs there in the
added suffix lift, each had a minimal
predecessor in X outside the part. If one
such predecessor is strictly before the part
on both words, keep that identity for all
these pairs. Indeed its first occurrences
are before the entire new middle gap on
both words. This holds for the positions
before the selected gap even if they were
other gaps at the same key. The guards and
the first middle gaps are in the old order.

Otherwise a minimal predecessor has one
reading before the part and the other
inside. Consider all of them with the first
reading before on t, say. Keep one attaining
the earliest u reading in the resulting
lift. It also has a t reading before the
entire new part. By preservation of the
order of first occurrences, its u reading
precedes **every** copy of any pair for
which one of these predecessors was used.
Repeat with the words exchanged. This costs
at most two identities per part. All sites
needed for these comparisons have their
first positions as in the supply lemma,
including pre-cut marks.

This argument avoids an incorrect inference.
An earlier witness on each word can come
from different copies. Covering those two
copies separately by different representatives
would not automatically cover the later mark
by one representative.

## 3. The count

Fix n ordered words, a bound a ≥ 1 on fresh gaps
and on fresh marks per call, and D possible
placement labels. The induction starts with a
central problem. A central input gap has its
common signature. For any later gap whose readings
on **all F** are in B record its label and its
region on every additional ordered reader. Use
the same notion of signature, without requiring
the gap to have been made at a common key.

Put f = |F|. Let z bound the number of regions per
word **outside F**. Take z at least the initial
number per word, and use z also to bound the
number of old regions on F before this stretch
of the induction. If F stays fixed through many
steps the number of regions on F itself can
grow. We account for this below. At fixed F
there are at most

```text
D (z+1)ⁿ
```

signatures, allowing absence. For the induction
count b signatures, including the starting one
and those of later gaps just specified containing
both readings of **some minimal pair** of X.
We can take any upper bound for this count. In
particular we need not know the history to use
the displayed estimate.

First do a step in which there is no later such
gap of the starting signature. Call this the
case without a return. If there is a return we
will reduce it to this case at the same b
without a recursive call at that b.

### Without a return

If there are any pairs at a common top
key, take the first such key K. If there
are none, section 2 costs at most nine.

Suppose first K contains no minimal pair.
All the earlier minimal witnesses for the
tied pairs there are strictly earlier on
at least one word. Use one if strictly
earlier on both, otherwise take the earliest
inside position per orientation as in
section 2. This needs at most two. Any
one identity tied at K suffices for all
later tied pairs, and apply the nine-identity
rule for all pairs with distinct keys.
This works directly on the current input,
without a recursive call.

Otherwise keep a minimal pair p at K. No
pair of X is strictly before K on both
words. All pairs strictly after K on both
words are covered by p.

Apply the one-key start of the supply lemma.
For each fresh gap h read at K on both t and u,
take the part made of its two intervals there.
It is a middle region on the subset F′ of F
reading h **at K**. Take Y in that part as in
section 2. Its members are all births after
the call making K. If nonempty, solve this
central problem recursively on the suffix.

* When F′ = F, no new regions are introduced
  on the outside words. Any gap of the
  recursive count, including h itself, has
  all its F readings in B and contains
  both positions of a minimal pair counted
  already. It does not have the old starting
  signature. Its additional regions did not
  change. Thus use b−1.
* When F′ is smaller, it still includes t,u.
  Allow all signatures in the new regions.
  We give the bound on their number below.

Combine these at most a lifts on the same
suffix input by the [independent expansion
rule](copy_regions.md#1-input-in-regions).
Give each the leading copies of its region h.
For the pairs in its Y any occurrences in
other calculations are later on both words,
so these do not require new representatives.
With no such subproblems use the suffix
itself.

In the combined calculation the pairs using
two **different** middle regions are still
in their respective regions. Apply the first
rule of section 2 per ordered pair of regions.
All previously chosen representations persist.
This costs at most `2a(a−1)`. Now use the
one-key supply lemma to lift the result.
For any other pairs within one middle gap
take the at most two identities in section 2.
This works even if its Y was empty.

Here is the full accounting in the lift.

* There is the central key K₀, then any
  other copies of K. Keep one per mark
  born tied at K in that call, at most a.
  Earlier births cannot be inside this
  new placement.
* For every later pair tied at K, the
  inserted calculation has a copy at K₀
  in initial pieces of its designated gaps.
  Its representatives suffice for the old
  contents of the same gaps at K₀ as well.
  All other copies of K are later on both
  words. The reading of p in K₀ on each
  word suffices for these and all pairs
  wholly after K.

Every remaining pair at distinct keys
has its positions in two different parts
among L, K and R. The supplying copies retain
distinct direct keys. In the added calculation,
positions of L and R are at keys respectively
before and after K₀, and a middle position is
at K₀. So these pairs still have distinct keys.
Apply the nine-identity rule after the lift.

### With a return

Choose a **latest-born** gap v of the
starting signature that contains both
positions of some minimal pair p in X.
It is enough that its readings on F lie
in B, with the indicated additional regions.
Take the return start of the supply lemma.
Let Y now be the pairs inside v above a
minimal pair of X inside v. These are all
suffix births. In the suffix the minimal
pairs of Y are exactly those minimal pairs
of X inside v. The central region is v on
all F. The signature is unchanged and no
later gap contributing to the count for
Y can have it. Indeed it would have been
a later choice of v in the old problem.
Every other signature being counted is
one of the old ones. Use the case without
a return on this suffix at the same b.

Now apply the supply lemma to include that
answer. Use the at most two representatives
of section 2 for any further pairs inside
the middle. All pairs of X originally inside
v have their copies in this added calculation
before all the other middle contents on
both words. Thus we have covered them all,
including those in the other supplying
copies entirely after the middle.

For clarity call the bounding pieces α,β,
in order, in the selected physical copy of
v. Relative to these pieces there are three
parts: before α, the middle, and after β.
There was no original pair strictly before v
on both words. Hence by the supply lemma
there is no pair strictly before α on both.
Keep p itself to cover everything strictly
after β on both. Every pair in the middle
on both words has already been covered. This
uses the exclusion of L and R from the new
middle, not a restriction on the number of
origins of active gaps.

Insert a copy of the **entire current
calculation** in β by [section 2 of the
supply argument](copy_regions.md#inserting-a-whole-calculation-in-a-returning-gap).
Both bounding pieces still have the
starting signature. The two orientations
across β cost at most four. Indeed in
one orientation an earliest old position
on the word before β is sufficient on
that word for all old members. On the
other word its copy in β is earlier than
all these members. For the inserted members
exchange words and take a first position
among the copies, with the old witness on
the other word. All copies of pairs strictly
before β on both can use their originals,
each individually.

Finally insert the enlarged calculation in
α. The remaining pairs before β straddle
α. They cost at most four more, in the
same way. Comparisons already used survive
both lifts. In particular the copies at β
of the remaining pairs, and their new copies
in this last step, have the corresponding
earlier single pairs. The extra cost of a
return is at most `2+1+4+4 = 11`.

### A terminating recurrence

For an explicit overestimate define

```text
s(z) = D (z+1)ⁿ
w(z) = z + (a+5) s(z)
T(f,z,0) = 0.
```

In a stretch with F fixed let z bound the
number of regions per word at its beginning.
It still bounds the regions on the words
outside F. There are at most s(z) descents
before a strict loss of readers or completion,
since each descent keeping F decreases b.
One descent uses at most one return and one
key, adding at most a+5 regions per word
in all. At a strict loss use w(z) for the
new stretch, including newly outside readers.
The starting z, as a parameter of the
recursion, stays fixed on a stretch.

For `1 ≤ b ≤ s(z)` let V be the maximum of

```text
T(f,z,b−1)
T(j,w(z),s(w(z)))              for 2 ≤ j < f .
```

Use

```text
T(f,z,b) = 11 + 12 + a + a (2 + V) + 2 a(a−1).
```

Here 12 allows the direct case or p and
the nine identities at distinct keys.
The a terms handle immediate marks and
the at most a recursive parts. With no
strict loss available the first alternative
alone defines V. The recursion terminates
by decreasing f, or b with f fixed. In
particular the return to a deep gap costs
one additional partition, irrespective
of its depth.

## 4. Returning to the original scope

Use one initial region per entry gap. Take
z = max(1,l) and let T₀ be the maximum of
`T(f,z,s(z))` for `2 ≤ f ≤ n`, or zero if
there is no such f. For the two readings in
the same initial region apply section 3
there. These independent answers can be
combined by assigning each the leading
copies of its own region. Pairs using
different ones can then be dealt with
by the two-identity rule. This gives at
most

```text
l T₀ + 2 l(l−1)
```

representatives per two-reader group.
Successive groups may use the current
calculation. Each of the initial regions
is still a central region when chosen,
possibly with a longer list of copies.
At the original entry all expansions are
ordinary common subdivisions. No extra
input assumption about relative orders
is needed.

Use the chosen representative's actual
payer identity and index for each first
payment. Its family consists of all
corresponding occurrences under the lifts.
These have the same profiles. Internal
payments go to the original payer's family.
External ones continue as in [the projection
argument](copy_regions.md#6-final-projection-and-use).
Family references increase in the original
chronological order, even when new copies
were inserted. A chosen representative
covers its assigned mark on each ordered
word by one of its occurrences. At the
destination the surviving reading has
a strictly earlier end reservation of
the paying index from its family.
[The family comparison through cuts and
joins](early_axes.md#4-families-of-payers)
checks this also when different occurrences
win on the different words. Each group
has the same label requirements and
destination before these operations.

Count bounded births separately, keep bounded
payments and sum over the intervals. Take
a maximum over the relevant bounded choices.
Apply the [finite closure on saved words](saved_words.md#5-one-finite-closure)
with this count. It need not search over
the replays described in the coverage proof.
On rejection use zero. On acceptance find a
witness and restore the [pure or open
convention](uniform.md#1-scope-and-the-spare).
Use `Q Mᵉ` for Q requests, M ≥ 1 bounding
child requests per parent and e the largest
branch ground-head count of the long body,
as in [the original count](bounded_choices.md#6-decision-and-return-bound).
This proves the stated computable sufficient
return bound.

A third **reading of a mark** is different
from a third word reading a gap. For a pair
straddling a cut, just one position on the
early side needed to be first. On three
words, two positions can need attention on
the same side. The proof here also leaves
open shortening, an unbounded list of
entry gaps supplied by earlier intervals,
and the remaining conditions of the
syntactic reduction.

## 5. Checks

Run `python3 -B outside_words.py`. The
[program](outside_words.py) tests one
choice of middle intervals for every pair
order up to six positions and 1,000 random
orders of sizes seven to 25 with seed
210062. It uses the nested supply with
c = 3,e = 6, two additional input copies
and both edge insertions. Among 1,873
cases it checked 815,148 coverage
comparisons. In 690 instances of an inner
pair no inner minimal pair preceded it.
The control gives the recursive group
all its identities. It checks the cost of
the **other** pairs and the two replays.
A separate test of three keys for sizes
one to four saw 3,244 first tied keys
with a minimal pair and 1,344 without.

The [supply checks](copy_regions.md#7-checks)
test other readers and the projection.
These are bounded order checks, not a
general implementation of the word algorithm.
