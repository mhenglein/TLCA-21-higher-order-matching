# A bound for any number of readings in a passing interval

**Order five at J.** A passing interval starting
with a bounded number of gaps needs only a computably
bounded number of first payment families. The number
of readers is part of the input. The gap and mark
orders need not agree. This removes the restriction
to [two readings per mark](outside_words.md).
The consequence for simultaneous local returns has
the scope in sections 1 and 7.

Two ideas allow an induction on the number of
readings. First, reserve a position at a cut and
track its **first** place through changes of the
calculation. These first places can still accept
a whole copy even if they come from different
physical positions on different words. Second,
on a smaller set of words one may first solve
for the marks one needs to cover. Each chosen
representative can then be replaced by a
predecessor from the original orders.

This is an ordinary mathematical draft for
[issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).
The order argument uses the [supply lemma](copy_regions.md),
but does not depend on the two-reading count.

## 1. Setting and claim

Use one atom o of order one,
`ord(A → B) = max(1 + ord(A), ord(B))`,
and `J = λg:(o → o) → o.g (λv:o.v)` of order
four. Unknowns have order at most five. Use αβη
and simultaneous capture-free substitution with
arbitrary repetitions. Keep the [preparation](rows.md#3-removing-nesting-from-the-input),
[Exit condition](choice_words.md#4-a-reduction-with-boundedly-many-changes-of-colours)
and [bounded syntax reduction](bounded_choices.md).
Ordinary empty probes pass without emitting
new sites, with any free reserve supplied at
entry.

For the new estimate take an interval of
passing ordinary calls. There are no cuts
shortening the words within it. A cut below
in the proof is a position between letters
or a time to restart a calculation. Assume
a computable bound l on the number of entry
gaps. Both conditions can be imposed just
on schedules sufficient for coverage.
For instance the estimate applies to the
ordinary word problem with a given finite
starting layout and passing tables. A
[broad finite table test](bounded_choices.md#the-input-test)
can require pass at all permitted ordinary
selections. No one-parent requirement is
needed. Bounded steps may use actual cuts
and joins. The assumption on entry gaps
does not follow just from bounding the
number of such steps.

An old mark, kept passively to exit, has
one position on each ordered word on which
it is read. For the order argument take
any finite set X of such ordinary births,
and k specified words on all of which they
are present. The **row** of a mark consists
of these k positions. All the other readings
of that mark or of a gap remain in the
calculation. They can determine an index
list, an emission or a valid payment.

We ask for a [lift of the history](copy_regions.md#what-a-change-of-history-must-preserve)
and a bounded list of identities from X.
For every occurrence y of a member of X
in the lift, one identity x on the list
must have, on **each specified word**, some
occurrence no later than y. We call this
coverage on those words. It is a relation
between an identity and an occurrence.
The witnesses for x need not coincide.
To apply this to payments, use all the
ordered readers and the usual [grouping
by requirements and destination](payment_roots.md#2-how-many-first-payers).
During induction we can specify just a
subset.

**Claim.** There is a computable bound
on the length of the list. It is uniform
in the length of the history. No input
bound on the number of copies used by
the lift, or the number of further
payments, is asserted.

### Basic rules

Use [input regions](copy_regions.md#1-input-in-regions).
A finite input may be expanded into any
number of whole copies, ordered separately
per region. A lift represents every original
call and keeps actual payments within the
history or to the same external payer.
Its first readings of every original mark
and every requested unused position are in
the old order on each word. The lift keeps
every representative in its old region and
uses pieces of the old label. Lifts compose.

In particular coverage by an already chosen
list persists. If there are several new
occurrences of a given mark, transport the
old witness for this mark separately on
each word. Its first occurrence is early
enough on that word for all of them.
When choosing representatives in a later
lift, keep their original identities.
Thus finitely many projection tasks on one
history can be solved successively, each
time including **all** current images of
the original group. The size bounds add.

We first prove the claim for a
[central region](copy_regions.md#2-a-central-region)
B on a set F of readers containing all k
specified words. On F the input in B is
a common ordered list of copies of one
kind of gap. All have the same signature,
meaning the same placement label and,
for each additional reader, the same
outside region. Other regions need not
have this form. Every row to be covered
lies in B on all k words. In particular
the number of input positions within an
outside region does not enter the bound.
The case k = 1 costs at most one by taking
the first position, and the empty problem
costs zero.

## 2. A cut that survives a lift

Fix k ≥ 2. We may solve problems on
proper nonempty subsets of the specified
words by induction. Write U ≥ 1 for a
bound for each such use, as made precise
in section 6.

A usable cut is an unused small position
c with the starting signature, in B on
every reader in F. On each of the k words
compare to its position there. At the
input top line one may take c immediately
before or after any direct placement,
outside its whole insertion. Another
possibility is a piece of a gap made by
a call with the same signature in B.

### Inserting one answer in another

Let H be the given history. Let A and D
be **two lifts of H**, each on its own
expansion of the same input. Include c in
the finite demand passed to A. There is
a lift which includes the readings of A
and a copy of D. On every reader in F,
the entire B part of D goes in the first
of the pieces representing c in A.

Indeed, use all the input blocks of D
after A's in B, and before A's in each
old outside region. Give every top
position of D its own part of **all**
the pieces for c, ordered as on the
central line of D. Also give it its
original position in its own input
block. On F the first piece for c wins.
On any additional reader D's own block
wins. The regions there agree because
the signatures agree. Use the other
input positions of D as given. These
placements give the old first lists
on every word. This is the
[whole insertion construction](copy_regions.md#inserting-a-whole-calculation-in-a-returning-gap)
with a common filling instead of one
physical gap. The inputs to this replay
are the actual expanded input of D and
all of its actual calls. It is immaterial
how D was obtained.

Keep an unused subdivision for c itself
if requested, as well as the positions
of the copy of D. Both calculations
preserve the original orders separately.
Taking firsts over them gives those same
orders. The calls that supply the two
calculations are all retained along with
their payments. This proves the lift
properties. In particular, a piece
identified only by a numerical comparison
on one word was not used to move a call.

### Splitting the rows

Divide X in the original H into rows
wholly before c, rows wholly after c,
and rows straddling it. Suppose we can
solve the two whole classes separately
by lifts of H. Then we can solve X,
at the sum of those prices plus at most

```text
C = 2 + 2 (2^k − 2) U .
```

Start A with the answer for the wholly
earlier class, D with the answer for
the wholly later class. Missing classes
use the identity lift. For each mixed
pattern let S be the nonempty proper
set of words with the position before c,
and T its complement. Use all rows
of this pattern together.

* In A solve on S for all their current
  occurrences, using the smaller dimension.
* In D solve on T, also for all their
  current occurrences.

Do these tasks before the insertion and
keep the request for c throughout A.
The tasks cost at most U per side per
pattern. Each list uses **only identities
from that pattern**. The projections can
move the positions in ways that do not
respect the old cut for individual copies.

Now insert D at c in A. For an occurrence
in A take a representative from its S
answer. On T **any** D occurrence of that
identity is earlier. Indeed c in H was
before this row on T. The first c in A
therefore precedes **every** occurrence
of the row there. For an occurrence in D
take a representative from its T answer.
On S that representative in H was before
c. Its first reading in A is thus before
the insertion on each such word. This
proves coverage of all the mixed rows.

The earlier whole class was covered within
A. For its copies in D use just one member
of the class if present. Its first readings
in A all precede the insertion. The later
whole class was covered within D. For its
copies in A use any one member in D. This
accounts for the two extra identities and
proves the split.

In particular, with usable cuts bounding
a middle interval, suppose no row is
wholly before it. Suppose also one row p
precedes every row wholly after it.
An answer for the rows wholly inside
suffices at an additional cost of at most
`2C+1`. Apply the right split to the rows
wholly after the left cut, and then the
left split to X. One may omit the wholly
right rows from the task, since keeping
p itself covers all of them under every
lift. The two splits use the original
cuts in H, carried as demands in any
intermediate lifts. They do not require
the projected copies to be in the same
classes as their sources.

## 3. Replacing representatives by predecessors

Mark the minimal rows A of X in the coordinatewise
order. Each row is above a member of A. Consider
a part P given by one interval on each specified
word. Take the rows wholly inside P. Among them
let Y consist of those above an element of A
wholly inside P. Its minimal elements are exactly
the members of A in P. Suppose a lift of H covers
Y. Then at additional cost at most

```text
E = (2^k − 1) U
```

we can cover the other rows in P as well.
The representatives for this step belong to X,
and may be outside P.

For each omitted y choose a minimal predecessor
x(y). Take S to be the coordinates on which
the predecessor is **before the entire interval**
of P. This set is nonempty, since the predecessor
is outside P and is no later than y. Group the
omitted rows by S.

If the complement T is empty, one of their
predecessors suffices. Otherwise apply induction
on T in the **current lift of H** to all the
occurrences of the omitted rows of that group.
This can use the original central B. The new
positions have not left B. For every identity
r chosen by this projection, use instead the
identity x(r), going back to r's original
row in H.

On T, the first reading of x(r) is no later
than any reading of r by preservation of the old
orders. Hence it covers everything the projection
covered with r on T. On S, the original x(r)
preceded **every row of that group**, since
each lay inside P. Its first reading is therefore
sufficient on S as well. Process the groups
successively. This proves the count.

For example, on three words one predecessor may
be outside the chosen interval on word 1 only.
In the smaller problem one solves for the omitted
rows on words 2 and 3, without asking for their
predecessors to remain aligned there. No single
copy of a predecessor has to come first on both
of those words. This is stronger than discarding
a row on the assumption that a single earlier
copy must always survive.

## 4. Splitting by position in the centre

First note a rule for rows using several
regions, each of which could be taken as
a central one. Fix the map from the k words
to their regions for the group. If the
map uses two or more regions, solve the
respective proper projections in separate
lifts. Concatenate their expanded inputs
in whole parts, putting each answer first
in its own region. For a row in one answer
use the representative given by that
answer. On every other region used by the
map an occurrence of the same identity
in the leading answer for that region
is earlier. This costs at most kU.
Other groups can be dealt with successively,
since membership in the original regions
persists in a lift. This rule uses only
the dimension induction, even when the
sets of readers of these regions overlap.

### The signatures to count

Write f = |F|. Count the starting signature
and the signatures of gaps made by H with
the following properties.

1. Their readings on **all F** lie in B.
2. They contain on the k specified words
   all positions of some minimal row of X.
   Containment is in the whole insertion
   subtree of the gap on that reader.

These signatures record the gap label
and its regions on the additional readers
outside F, as for the starting signature.
The paths on F need not agree. Let b be
an upper bound on this count. The induction
at fixed k decreases f or, with f fixed, b.

### No return of the starting signature

Suppose none of the later gaps counted
has the starting signature. Work on
the top line of B. If X is nonempty,
each reading has a top key because the
empty probes emit nothing. Let K be the
**least last key**. For each row first
take the latest of its k keys and then
take the earliest of those results. No
row lies wholly before K. A row attaining
the least last key precedes every row
wholly after K. There are usable cuts
on the two sides of K in the starting
gap. Thus section 2 leaves just rows
wholly inside this one key.

Keep their identities individually for
marks born at that call. There are at
most a, where a ≥ 1 bounds both fresh
gaps and fresh marks per call. Each
later row wholly at K uses on each
word a fresh gap emitted at K there.
Start again just after that call by
[the one-key rule](copy_regions.md#3-starting-again-just-after-one-call).
These fresh gaps give at most a middle
regions. An additional reading of such
a gap need not be at K on another word.

1. For a middle region used on all k
   words take P to be its intervals.
   Solve for the rows Y of section 3
   in this part. This is a problem
   on the new suffix input. If Y is
   nonempty the region's reader set
   F′ includes the k words. Either
   f decreases, or F′ = F. In the
   latter case each signature counted
   in this recursive problem, including
   that of the starting gap, was already
   among the old later signatures. Its
   outside regions are unchanged. Indeed
   its minimal row of Y was minimal in
   X, the whole region lies inside B
   on F, and there is no change to any
   region on the other readers. Thus
   use b−1. Do these calls on the same
   original suffix problem independently.
2. Combine them by whole copies, each
   leading in its own middle region.
   A row in Y of another copy now has
   an earlier copy in the region's
   own answer, on all k words. If
   there was no recursive call take the
   suffix itself.
3. In this combined lift solve the
   patterns using at least two middle
   regions. There are at most `a^k`
   patterns. Apply the projection
   rule at the start of this section
   to all current occurrences of each.
   The single-region answers persist.

Use the [one-key supply](copy_regions.md#4-proof-at-one-key)
to install this lift of the suffix in a
lift of H. Check also the copies made in
order to supply it. A row under consideration
was originally wholly at K. In the supplying
copies it is read either in the old contents
of the central K₀ or at a later copy of the
key. In the added calculation, every one
of its readings at K₀ precedes the old
contents of its own middle gap. Thus for
every row handled in 1–3 any one of its
added occurrences is early enough on
**all k words** for its supplying copies.
This uses the prescribed original middle
regions of that row. The added occurrence
already has a representative.

In the resulting full lift, now use
section 3 for each single region to cover
its omitted rows. Do this before adding
the two cut costs for the rows around K.
Both steps use projections at the original
B. All decisions about the minimal rows
and which rows to project were made in
H before any changes. In particular no
upper bound on the signatures of new
copies in a lower-dimensional projection
is required.

## 5. Removing a return

If a later gap of the starting signature
was counted, take v born latest among
them. Take P to be its intervals on the
k words. There is a minimal row p wholly
inside. None is wholly before, and p
precedes all rows wholly after. The gap
has usable empty pieces before and after
all its contents.

Take Y of section 3 inside v. Start
just after the birth of v by the
[return rule](copy_regions.md#3-starting-again-just-after-one-call).
All its Y rows were born after that
time. The central region at this new
start is v on all F. No new regions
are introduced outside F. Each counted
signature other than the initial one
of this new start already counted in
the original problem. Each counted
minimal row in this subproblem was
minimal in X. A later counted return
of the initial signature would contradict
the latest choice of v.

We can therefore apply **the no-return
case of section 4**, at the same k,f,b.
There is no recursion at the same
parameters. That case calls only smaller
problems. Use the [return supply](copy_regions.md#5-proof-at-a-return)
to install its answer. Any reading
originally in v on a reader of F has
all its supplying copies in or after
the middle interval, later than the
added calculation's positions there.
Thus as at K we have covered all
occurrences of members of Y, including
the supplying copies.

Use section 3 at the original B for
the omitted rows in v. Then use
the two cuts of section 2 at the old
edges of v. This covers X. Although
the path to v can have arbitrary
length, one restart sufficed before
using the no-return case.

### Why both kinds of copying are used

The supply lemma changes the input to
a suffix. In the smaller problem all
readings of the chosen rows start
from the designated middle regions.
That lemma must supply enough positions
for every new call there, and includes
the other calls needed to supply them.

The cut of section 2 instead takes
two answers for the **entire H**.
One can change all the orders in
either answer consistent with a lift.
For the mixed rows we use their
original classification and the
first positions of the requested
cut. Trying to put a fresh physical
gap at the cut without its other
representing pieces would not
justify the projection step.

## 6. An effective recurrence

Fix the number n of ordered words,
the output bound a and a bound D ≥ 1
on the number of placement labels.
Here is one overestimate. The variables
z are positive integers. Define

```text
s(z) = D (z+1)ⁿ
w(z) = z + (a+5) s(z).
```

Let B(k,z) bound a central problem on
k words when starting with at most z
regions per word. Take B(1,z) = 1.
For k ≥ 2 put

```text
U = max( {1} ∪ { B(h,r) : 1 ≤ h < k, 1 ≤ r ≤ w(z) } )
C = 2 + 2 (2^k − 2) U
E = (2^k − 1) U .
```

Here z is fixed at the beginning of a
stretch with the same F. For this stretch
use `T(k,f,z,0) = 0`. For
`1 ≤ b ≤ s(z)` take V the maximum of

```text
T(k,f,z,b−1)
T(k,j,w(z),s(w(z)))             for k ≤ j < f .
```

With no smaller j take the first alone.
For the no-return case use

```text
N = 2C + 1 + a + a (V+E) + a^k k U .
```

Use the bounds

```text
T(k,f,z,b) = N + E + 2C + 1
B(k,z) = max { T(k,f,z,s(z)) : k ≤ f ≤ n } .
```

These formulas take maxima only over
finite lists with computable bounds.
Each call lowers k, or keeps k and
lowers f, or keeps both and lowers b.

To verify the region counts, at the
start of the stretch at most s(z)
signatures are possible, with at most
z regions or absence on each outside
word. While F stays fixed the regions
there are unchanged. Each full descent
uses at most one return and one key.
These add at most a+5 regions per word
together. The b count drops on each
descent keeping F, so there are at most
s(z) descents including any final
change of readers or terminal use of
a key. Thus w(z) bounds the region
count even on the newly outside words
when f drops. It also suffices for
every smaller-dimensional call made
in this stretch. An arbitrary number
of copies in a lift does not add input
regions to the original problem.

The formula for N counts two splits
and an attaining row, at most a direct
births, up to a recursive answers and
their omitted rows, then the mixed
middle patterns. The extra terms for
T count the return and its omitted
rows. Empty subproblems need no
recursive call.

### Back at entry

With l entry gaps, use z = max(1,l).
For a group on k ≥ 1 readers separate
the patterns of entry gaps in which
its readings lie. There are at most
`z^k`. A single region costs at most
B(k,z). When there is more than one
use the first rule in section 4.
A bound per group is therefore

```text
z^k k max { B(h,z) : 1 ≤ h ≤ k } .
```

Groups with no ordered readings use
at most one identity. Use the estimates
successively with one region per entry
gap. Expansion is now just common
subdivision at a gap. Each region still
has the required central form for later
tasks. This proves the claim of section 1.

## 7. First payments and the return bound

Return to the full groups with their
types, directions, sets, costs and
destinations. For each representative
use the family of the original payer's
occurrences in the lift, with its index.
The [two lift properties](copy_regions.md#what-a-change-of-history-must-preserve)
give the original profiles and every
next-family reference. For a payment
within the interval use the family of
the originally assigned later occurrence.
Keep the original external payments,
using the [projected continuation through
cuts and joins](move_copies.md#5-passing-on-the-old-calculation).
Use the original chronology before
the lifts to rank references between
families. A finite expanded calculation
can have arbitrarily many occurrences
in one family.

Each required comparison for a chosen
representative uses the actual paying
slot of the witness occurrence on that
word. If the controlled mark survives
to the payment exit, this earlier witness
survives in its contributing list or has
an earlier occurrence there. Its payer
has a strictly earlier end reservation.
The same [argument for unions and
different witnesses](early_axes.md#4-families-of-payers)
covers historical bits, set memberships
and all ordered words together.
Thus we meet the [family hypotheses](saved_words.md#1-scope-and-statement).
Count the bounded births separately,
keep the bounded payments and sum
over the bounded tree. Take the maximum
over the finite choices needed for
coverage.

Use the [finite least closure on the
saved words](saved_words.md#5-one-finite-closure)
with that many first payments. It does
not have to guess any of the lifts.
On rejection take zero. On acceptance
obtain a long witness, restore the
[original open or pure convention](uniform.md#1-scope-and-the-spare)
and use [the count](bounded_choices.md#6-decision-and-return-bound)
`Q Mᵉ`. Here Q counts requests, M ≥ 1
bounds the child tests from one row
and e is the maximum ground-head count
on a branch of that body. This is
a computable **sufficient** bound on
simultaneous local returns under section 1.

The remaining restrictions matter.
A stop may remove a piece needed by
a replay. Even passing calls can
leave arbitrarily many gaps for the
next interval. It is insufficient to
know only the number of words and
tables, as in the [lower bound](payment_width.md).
The Exit and empty-probe conditions
are also separate. This argument proves
no general decision for J or unrestricted
matching.

## 8. Three-word example and checks

Take three marks x,y,z and an unused cut c.
The rows, shown in the order of the words,
are all of the mixed pattern with the first
two words early.

```text
t    x y z c
u    z y x c
w    c y x z
```

For an order calculation take A with two
copies 0,1. Put copy 0 first on t and w,
and copy 1 first on u. Keep a copy's whole
list in each case. In A alone x covers
copy 0 on t,u. Its x₀ wins on t and
its x₁ on u. Similarly z covers copy 1
on t,u. Neither x nor z covers y₀ on all
three words since y₀ is first among the
marks on w.

Put another copy 2 in the **first c** on
each word of A. This is c₀ on t,w and c₁
on u. Now x₂ supplies the third comparison
for x on copy 0, and z₂ does so for z
on copy 1. For copy 2 use y. Its earlier
y₀ on t and y₁ on u suffice there, and y₂
comes first among the inserted marks on w.
This checks all nine obligations. The
example illustrates the comparison for
given projected orders. The proof of
which lifts can be made uses sections 2–5.

Run `python3 -B many_readings.py`. The
[program](many_readings.py) checks this
example and generates orders satisfying
the first-occurrence rule. It allows extra
occurrences to cross an original cut and
does not assume a common winning copy.
With seed 210063 it checks the following.

* 480 pairs of consecutive splits on two
  to seven words, hence 960 splits. The
  first positions of the cut came from
  different copies in 930. There were
  2,507 mixed groups and 23,296 individual
  readings originally before a cut that
  were after its first position in the
  outer lift.
* 980 interval tests, including 1,731
  omitted rows and 1,028 replacements of
  chosen representatives by predecessors.
  Across both parts 169,829 occurrences
  were checked for coverage on the
  indicated sets of words.

These tests exercise the comparison rules
conditionally on supplied orders. They use
a greedy cover of finite projections and
do not implement the recursive construction.
The [supply tests](copy_regions.md#7-checks)
check the separate ordering requirements
for the new inputs.
