# Counting the representatives when words can stop

**Order-five word calculation at J.** Allow ordinary
stops with arbitrary emissions at a placement.
We give a computable bound for the number of
representatives needed in the [first payment
argument](saved_words.md). The new step is to count
a return inside a gap only if it also contains
the current ends of **all** the tracks that can
stop in the region. Losing an end is progress in
the induction.

This is an ordinary draft for [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).
We use the [copy constructions with cuts](cut_copies.md).
The [application](cut_bound.md) gives the resulting
bound on simultaneous local returns under the
stated syntax and empty-probe conditions. This
note concerns the ordering problem in one
ordinary interval.

## 1. The list we want

Use the histories, lifts and prefix conventions
of [sections 1–2 of the copy construction](cut_copies.md#1-histories-with-cuts).
The passive positions of the marks at exit
are what matter. We first use one region B on
S with identical input gaps in common order and
matching additional regions, as in [the insertion
rule](cut_copies.md#3-inserting-at-a-surviving-piece).
The other regions can have arbitrary long initial
lists with different orders on their readers.
Only tracks in L ⊆ S end in B by a cut. B
is their terminal region. All other regions pass.
There is no common-path requirement on the ends.

Let X be any set of marks born in the history.
Specify k ≥ 1 tracks on which **each** mark in
X has a reading in B at exit. A row is its k
positions. Other readings may differ. We seek
a lift and a list of original identities in X.
For each actual occurrence y of a member of X
in the lift, choose **one** identity x on the
list. On each specified track on which y still
has a reading there must be a reading of x no
later than that of y. The witnesses may differ
between tracks, the identity may not. We say
the list covers these occurrences. Even a
completely erased occurrence needs a choice
if X is nonempty.

**Claim.** The length of such a list has a
computable upper bound independent of the number
of initial positions and calls in the history.
The parameters are the number of tracks, region
count, k and the finite data of the tables and
labels. The extra calculations used to prove
this claim need no length bound.

This is a stronger requirement than exhibiting
finitely many witnesses for a particular finite
history. The estimate must be available before
the finite search begins. It is enough to bound
the number of representatives in **some** lift.
Arbitrary fixed input lists cannot simply be
given unbounded independent copies without a
supply argument.

### Using induction on fewer tracks

Coverage persists under another lift. On a
track where an occurrence still has a reading,
take the first new representative of the
earlier witness on that track. A reading of
an actual occurrence lost before this new
lift cannot reappear among its copies. The
old first order holds for all remaining
incidences. If a position was a common filling
project all the needed pieces before taking
firsts. These assertions concern the *previous
actual occurrences* as the inputs to the next
lift, not just their original names.

For projections to a proper subset of the k
tracks in a current lift we use a small extra
convention. Separate the current occurrences
by the exact subset of the requested tracks
where they still occur. Apply induction to
each nonempty subset. Do this using all
currently present occurrences. To see that
this can be done successively, work from
larger subsets to smaller ones. At a subset
use all occurrences not yet covered with
exactly that subset. Newly covered ones
remain covered under further lifts, and no
uncovered occurrence can acquire an extra
coordinate. An empty subset costs at most
one identity. If U ≥ 1 bounds the smaller
calls for all parameters used here, set

```text
D = 2^k U .
```

This also works with the original group
restricted to a particular pattern. The
representatives returned are identities
from that group. If a group is entirely
absent in a projection, keep an arbitrary
identity of the group when one is needed
only on the complementary tracks. We use
D as a uniform overestimate including this
case. A one-track problem itself needs just
the earliest reading.

## 2. Splitting and omitting rows

Fix k ≥ 2. These rules adapt the [passing
induction](many_readings.md#2-a-cut-that-survives-a-lift).
All smaller projections in this section are
on the original B, possibly already expanded.
They can use the general smaller-dimensional
claim, regardless of where earlier copies now end.

### Splitting at c

Use an available [cut position c](cut_copies.md#the-insertion-rule).
Every coordinate where c has been lost is
classified as before it. On the other tracks
use the original comparison to c. Divide X
into the wholly earlier, wholly later and
mixed rows. Given separate lifts solving the
two whole groups, we can solve X for the sum
of those costs plus

```text
C = 2 + 2 (2^k − 2) D .
```

Use the earlier answer as A, carrying the
request for c, and the later one as B′.
An empty task can use the original history.
For each mixed pattern let I be the proper
nonempty set of earlier coordinates and J
its complement. Before combining the lifts,
solve within A on I for all its occurrences
of that pattern, by section 1. Solve within
B′ on J in the same way. A pattern is always
the one in the original history. In particular
we do not ask individual copies to stay on
their old side of the first c.

Insert B′ in the first c of A, omitting its
whole central region on tracks where c has
been lost. An occurrence from A uses its
I representative. On each J track c was
present and earlier than the old position,
so **every** A occurrence there was after
the first c. The inserted lift contains that
representative on J. Even if some A positions
are now removed, the insertion is early enough
for all that remain. For a surviving I witness
to a surviving A reading, any cut removing
the witness would also remove that reading.

An occurrence from B′ uses its J representative.
On I its original identity of comparison, the
chosen representative, had an earlier reading
than c or c was absent. In the first case the
first such reading in A precedes the insertion
and is retained. In the second the inserted
occurrence has no reading there. Thus every
comparison required on I holds. Its comparison
on J within B′ still holds.

The wholly earlier group keeps its answer in
A. For occurrences from B′ take one arbitrary
member of this group in A, using the other
tracks only where B′ is present. Dually use
one wholly later member in B′ for occurrences
in A, while B′ keeps its own answer for this
group. This proves the rule.

For two bounding pieces of one insertion,
suppose no row lies wholly before it and
some row p precedes every row wholly after
it. We need only an answer for rows wholly
inside the insertion, at a further cost of
at most `2C+1`. Use the right split on
rows wholly beyond the left piece, then
the left split. Rows wholly to the right
can be set aside before these operations.
Keeping p suffices because the old first
orders persist. They need not be covered
by a member of the right class.

### Omitting rows in a part

A part P gives one interval per specified
track. Mark the minimal rows of X for
componentwise order, using the original
readings. For rows wholly in P let Y be
those above a minimal row wholly in P,
including equality. Their minimal rows
are exactly the old minimal rows wholly
there. Given a lift solving Y we can cover
the other rows wholly in P at a cost of
at most

```text
E = (2^k − 1) D .
```

For each omitted y choose a minimal x(y)
below it. Group by the nonempty set I of
tracks on which x(y) precedes all of P.
On the complement J, if nonempty, solve
for all current copies of this omitted
group by section 1. For each chosen
identity r use **x(r)** from the original
problem instead. On J its first positions
are no later than the positions of r where
used. On I it preceded every original
member of this group, and hence still
precedes all their surviving copies by
the first-order rule. When J is empty
take a single such predecessor. This
proves the estimate. The representatives
of the omitted rows can lie outside P.
Consequently we apply this argument at
the original start, after installing any
answer in P there.

## 3. Several regions at a new start

Suppose several regions each have the central
form on their own readers and any cuts are
in those regions, at most one end region per
track. The additional reading of a central
input gap outside its primary region can be
in an arbitrary region, fixed per additional
track. In the uses here distinct middle regions
each start with a separate fresh gap. A gap
of one is not also an input of another middle
region on a different track. The additional
regions are kept through all expansions.

Consider rows with a fixed assignment of their
k readings to these regions. If this uses more
than one region, we can solve the task at
cost at most kU when the rows initially have
all their readings. Make a calculation leading
on each used region by [the combination
rule](cut_copies.md#combining-different-end-regions).
It keeps the ends in that region, suppressing
the other end regions on their own end tracks.
For this calculation solve on the coordinates
in its own region by the smaller-dimensional
claim. The readings there are all present.
Even if other initial regions can be long,
they contribute only their region count. On
any further end region use the corresponding
projection unchanged if no answer there is
required.

For a row from one of these calculations
use the representative for its own coordinates.
On every other region j used, the calculation
first in j supplies an occurrence of that same
identity earlier than the row, wherever its
reading still exists. A calculation with no
assigned coordinates can use any representative
of the group, since all its readings come after
their respective leaders.

In applications this task can follow earlier
lifts. Use only those occurrences still requiring
coverage. Divide by the exact subset of present
coordinates as in section 1, **including the
full subset this time**. For the full subset the
map still uses several regions. For a smaller
one use this same argument if several regions
remain, or the smaller-dimensional claim on
one region in its leading calculation. When
no coordinates remain any identity of the
group suffices. Thus kD bounds the price of
each originally mixed assignment, even in a
current lift. Use these tasks successively.

For separate single-region tasks with all k
coordinates, solve them independently in the
corresponding projections of the original
problem at this start, before tackling the
mixed assignments. Combine with each answer
leading on its own region. A row of that
region in any other calculation can use
any one representative of its group in
the leading calculation. An occurrence
in its leading calculation already has
its answer. Thus the single-region prices
add. All these lifts use the region lists
of this start. An expansion per region can
again be expanded, treating the current
input in each region as a block. In
particular an end region with several
copies is still an input in common order
**before** the initial clips.

## 4. Descent through one key

The induction parameters at fixed k are

```text
f = |S|,    l = |L|,    b = a bound on the counted signatures .
```

Decrease them in this order. For l = 0
the [passing result](many_readings.md#6-an-effective-recurrence)
suffices. Count the starting signature.
For a gap born later count its signature
only if all the following hold.

1. It is read in B on all S.
2. At its birth each track of L follows
   its end through this gap.
3. On the k specified tracks it contains
   all the positions of some minimal
   row of X.

In 1 and 2 use the concrete insertions and
[ends traced through them](cut_copies.md#1-histories-with-cuts).
A gap through which the end is traced can
leave an initial piece on that track. In 3
use whole insertion subtrees, possibly reached
by different routes. A signature records the
finite placement label and the outside regions
on the additional tracks. The occurrence
requirement concerns **all S**, including the
tracks of B not specified in X.

### No counted return of the starting signature

If X is nonempty take the last of the k top
keys of each row. Let K be the least of those
last keys. The top order is common before the
clips. Every relevant position has such a key
by the empty-probe hypothesis. No row is wholly
before K, and an attaining row precedes all
rows wholly after K. This remains true using
the classifications of section 2. On a track
where a bounding piece was lost, surviving
positions there can only be in the earlier
part, including the retained insertion for
a lost right piece. Thus two splits cost
at most `2C+1` in addition to the work for
rows wholly at K.

If there are no such rows this finishes the
case. Keep the identities of the direct marks
of K, at most a where a ≥ 1 bounds both new
gaps and marks per call. Each other row wholly
at K uses on each specified track a gap first
emitted at K there. Use [the isolation](cut_copies.md#4-isolating-one-top-key)
and [the supply at K](cut_copies.md#5-the-supply-at-k).
The new start P₀ has at most a middle
regions. Its outside regions are unchanged
on tracks outside S. The subproblem keeps
the original order of the rows under
consideration where they are in those
middle regions.

For one middle gap h take the part given
by its insertion intervals on the k tracks,
if all k are present. In this part take
Y from section 2 using the original X.
Handle Y on the projection of P₀ keeping
just h as a possible end region. Its
k readings there are unchanged. Write
S′ for the tracks reading h at K, L′
for those with a remaining end through
h. We have S′ ⊆ S, L′ ⊆ L. If either
cardinality drops, with the preceding
one unchanged if necessary, apply the
smaller problem with a fresh bound on
its signatures.

If both are unchanged, h itself meets
1–3 whenever Y is nonempty. Every gap
counted within this recursive call also
met 1–3 in the original problem. Indeed
on all S the calculation inside h is
unchanged. All ends are in h and follow
their original paths. No other end was
removed in the projection. Outside S no
region changed. The minimal rows of Y
were minimal in X. In particular no
signature has gained a new outside-region
entry. The original starting signature
was excluded among all these later gaps,
so the recursive call can use b−1.

Apply section 3 at P₀ to combine the
answers for the individual h, then to
handle all assignments using several
middle gaps. There are at most `a^k`
assignments. Install the resulting lift
by the supply at K. For each group just
solved, every other copy of one of its
rows has, on each still present track, an
earlier reading of that row in the added
lift. In fact the entire added part of
the corresponding middle gap is earlier
there. Thus **any** representative of
this group from the added answer has a
sufficient occurrence there. This covers
also the calls made to supply the new
start. In the full lift now take care of
omitted rows in each single h part by
section 2, then use the two splits about K.
The extra works on smaller projections use
the general starting B with any allowed
arrangement of the ends. They need no bound
on the counted signatures of a changed lift
other than the finite one from its labels
and region count.

## 5. A counted return and the estimate

If a later gap of the starting signature was
counted, take one born latest, v. It contains
a minimal row p on the k tracks. No row is
wholly before its intervals, since that would
be below p. The row p precedes all rows wholly
after. At its left edge all S readings are
present. At its right edge the L readings
can be omitted. Every row there on a track
of L is then classified before this right
edge, as required.

Form Y for this part by section 2. Use [the
return supply](cut_copies.md#6-the-supply-at-an-interior-return)
to restart just after the birth of v.
The sole central gap of the restart is v.
The sets S and L are unchanged. On L the
ends follow the corresponding suffix of
the same trace. Every counted signature
is among the original b, since any minimal
row in Y was originally minimal, and no
new regions were introduced outside S.
A counted later gap of the starting
signature in the restart would contradict
the latest choice. Hence apply **the
no-return proof of section 4** at the
same parameters. It invokes only strictly
smaller problems.

Installing its answer covers also the
supplying copies for Y, by the strict
priority inside the gap on all retained
readings. Use section 2 at the original
B for the other rows wholly in v and then
for the two bounding pieces. This proves
the descent without any recursion at
unchanged parameters.

### An effective price

Here is one explicit way of evaluating
the bound. Enlarge n, a and the finite
number d of placement labels to at least
one. Include the input and new labels
possible after suppression of readings.
Count at most z ≥ 1 regions per track,
taking integer maxima over smaller
parameters when necessary. Put

```text
s(z) = d (z+1)ⁿ
w(z) = z + (a+5) s(z).
```

Take B(1,z) = 1. For k ≥ 2 set

```text
U = max({1} ∪ { B(j,r) : 1 ≤ j < k, 1 ≤ r ≤ w(z) })
D = 2^k U
C = 2 + 2 (2^k − 2) D
E = (2^k − 1) D .
```

Use a function T(k,f,l,z,b), k ≤ f ≤ n,
0 ≤ l ≤ f, 0 ≤ b ≤ s(z). The z here
bounds the region count at the **start of
a stretch with f,l unchanged**. Use zero
for b = 0. For l = 0 and b positive take
the [passing central estimate](many_readings.md#6-an-effective-recurrence)
at k and w(z). For l positive and b
positive take V the maximum of

```text
T(k,f,l,z,b−1)
T(k,f′,l′,w(z),s(w(z)))    for smaller (f′,l′) in lexicographic order .
```

Use the same parameter ranges for f′,l′.
Then put

```text
N = 2C + 1 + a + a (V+E) + a^k k D
T(k,f,l,z,b) = N + E + 2C + 1
B(k,z) = max { T(k,f,l,z,s(z)) : k ≤ f ≤ n, 0 ≤ l ≤ f } .
```

The formula for N counts the two splits,
an attaining identity, direct births, the
individual middle tasks and their omitted
rows, and the mixed tasks. The additional
terms cover a restart at a return. At each
full descent the parameters decrease first
in k, then f, then l, then b. The case
without returns at the same parameters
was included explicitly in N.

To check the region accounting, initially
there are at most s(z) signatures. While
S and L stay the same, the outside regions
are unchanged. Each descent uses at most
one return and one key before the induction
parameter drops. They add at most three
and a+2 regions respectively on each
affected track. This counts the regions
of the new starts, not temporary pieces
used while supplying them. A drop of b
without a change of S,L can occur fewer
than s(z) times before a final key or a
change of S,L. Thus w(z) suffices also
for lower-dimensional calls, including
those made on a lift with more input
copies. This proves an effective bound
for section 1.

No conclusion about an unlimited number
of **fixed starting regions** follows.
The [diagram transfer](cut_bound.md)
will use finitely many of them even
with an unbounded number of demanded
positions in those regions.

## 6. Checks

Run `python3 -B cut_orders.py`. The
[program](cut_orders.py) uses seed 210068.
On two to seven tracks it constructs
partial copies subject to the first-order
condition. In 750 splits there are 655
track omissions, 1,383 replacements of
the ending and 2,911 mixed groups.
In 750 parts there are 1,218 replacements
by predecessors. It also makes 750
combinations with a different leading
calculation per region.

In the checks of 133,652 occurrences,
111,117 have some but not all readings
and 15,149 have none. In 5,000 tests of
unions of prefixes, 4,744 use unequal
lengths. The control checks these
comparisons using finite greedy covers,
conditional on the supplied orders. It
does not evaluate the recursive bound or
implement the general lifting proof.
For actual insertions and payments see
[the scan checks](cut_copies.md#7-checks).
