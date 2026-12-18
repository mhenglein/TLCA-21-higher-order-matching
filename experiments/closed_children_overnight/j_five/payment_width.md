# Many first payments are sometimes necessary

**Two ordered words, two fixed passing tables, one
initial mark.** For each N ≥ 1 there are starting
words on which the least number of distinct calls
paying ordinary births is N. The N births are
incomparable even with one common type, direction
and membership requirement. Moreover, in the
[method using first payers at exit](payment_roots.md)
even the part of the history *before* the extra
trees must already make all N kinds of demand.
This matters because a single long tree by itself
would need only one root.

This is a lower bound on word calculations for
[issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).
The initial words grow. The result rules out a
bound using just the table library, numbers of
readers, sets, initial **marks** and intervals.
It does not rule out a computable bound on the
whole input. We have not realized these exact
table restrictions in a matching instance.

## 1. The words

Use [the passing rules](integer_points.md#2-a-passing-interval)
with free subdivisions, repetitions and no cuts.
There are six membership sets. A name of colour
α is in just that set, and likewise for the other
colours. An index must have **exactly** its stated
union, so it must have at least one placement. All initial positions are as displayed,
without an additional free front. We can also
give any unusable extra positions a forbidden
seventh colour.

Let R denote the block G₀ Z K₀, a private gap,
a mark and another gap. Use the words

```text
t    X₁ R   X₂ Y₁  X₃ Y₂  ...  X_{N+1} Y_N
u    Y₁ X₁  Y₂ X₂  ...  Y_N X_N  X_{N+1}
     V₀ W₀  V₁ W₁  ...  V_{N−1} W_{N−1}  R .
```

The two rows for u are one word. R has the same
three names on both. The colours are

* α on X₁ through X_N, γ on X_{N+1}, β on all Y,
* ε on all V, ζ on all W, δ on all of R.

All names except Z are initially gaps. There are
two tables with the following **first** lists.

| Call | t | u | Colours | Output |
| --- | --- | --- | --- | --- |
| A | z x y | y z v w x | z α, x δ, y β, v ε, w ζ | G m K at y on t and v on u |
| B | z x | z x | z γ, x δ | empty |

The output of A is a single triple with **one**
new mark m on both readers, and its own fresh
G,K. It has colour δ. The two readers can reach
this same triple at different indices. The only
payments of Z and each m are by x of a strictly
later A or B. As usual, an x can pay any number
of marks if it meets all comparisons. No old
mark is used for placing an index.

## 2. The two counts

Give Z and its gaps level (0,N). For a new
triple made at Yⱼ on t and Vₖ on u use level
(j,k). Thus higher numbers mean **later**
on each individual reader. A level forgets the
order of pieces of one gap. This is safe for
the necessary comparisons below. There is no
fresh source of any colour other than δ.

For the moment keep every actual gap separate.
Let a be the smallest first coordinate and b
the smallest second coordinate among the
δ gaps used for x at a call. They can come
from different placements. These are exactly
the two levels of the first x. If an A at
this call produces level (j,k), then

```text
j ≤ a+1,            k ≤ b−1 .
```

Indeed the first z is at some Xᵢ with i ≤ a+1
since z precedes x on t. The X's occur in the
same order on both readers, so this is also
the first z on u. The order y before z on u
forces the first y there to be at Yⱼ with
j ≤ i. The Y's have the same order on both
readers. This proves the first inequality.
For the second, a W lies strictly between the
first v at Vₖ and the first x on u. There is
no W inside any Vₖ. Thus the first x cannot
be at level k or earlier on u. This strict
separation is needed because the Vₖ themselves
admit unlimited subdivisions.

If the call pays a mark at (d,h) we also have
a ≤ d and b ≤ h. Finally B requires a = N,
since X_{N+1} must precede x on t.

### An upper bound from production

Every actual δ gap and ordinary mark at (d,h)
satisfies d+h ≤ N. Induct on the calls. It
holds initially. Taking two coordinate minima
at x gives a+b ≤ N, since these minima are no
greater than the coordinates of any one of the
selected δ gaps. The two inequalities above
give j+k ≤ a+b. Residuals keep their levels.
This proves the bound.

### A lower bound from payment

Follow the payment of any mark at (d,h).
At an A continue from its fresh m. Times
strictly increase, so in a finite solution
we finish at B. If there were r calls of
A on this path before B, then

```text
N ≤ d+r,            0 ≤ h−r .
```

The first coordinate can increase by at
most one at A and B requires a = N. The
second decreases by at least one and cannot
be negative. Thus d+h ≥ N.

Combining the bounds gives **equality**
for every mark in a successful schedule,
and r = N−d = h. Every step on the path
from Z advances exactly from (d,N−d) to
(d+1,N−d−1), until the B payment. In
particular all N ordinary levels

```text
(1,N−1), (2,N−2), ..., (N,0)
```

occur and are pairwise incomparable. A
single call cannot pay two different
levels. Indeed following the payer would
give the same r for both. This also
distinguishes the payer of Z.

The argument allows repeated placements.
It also survives identifications by using
a common filling at several old gaps.
Expand each such placement back to its
actual constituents. First readings on a
word are minima, and set memberships are
unions. Only δ constituents can supply x,
and similarly for each of the other colours.
Physical extra occurrences of an index leave
the first emissions unchanged. Keep only
first readings of their fresh names. Thus
the same two bounds apply.

## 3. Attainment and separation at exit

For i from 1 to N make an A using

```text
z at Xᵢ,   y at Yᵢ,   v at V_{N−i},   w at W_{N−i} .
```

Use x in the guard of the current mark,
starting with G₀. On t this is between Xᵢ
and Yᵢ. On u it follows W_{N−i}, which
follows V_{N−i}. In particular x pays
the current mark. The fresh mark has the
next required level. Finish with B at
X_{N+1} and the last guard. Thus N calls
pay ordinary births and one more pays Z.

### Why the trees cannot do it all

In [the exit construction](payment_roots.md#4-further-payments-on-the-diagram)
all positions selected by the added trees
are in the layout **before** those trees.
No output of a tree supplies a position
for any of them. Original ordinary marks
were deferred. There are no bounded payers
or later intervals in this example.

Follow the added payment tree of Z. Every
level d from 0 through N must be paid on
this chain. At a payment of (d,N−d) the
first x levels must satisfy a = d and
b = N−d. Indeed a ≤ d and b ≤ N−d.
For A use the forced next level in the
two inequalities of section 2. For B
use a = N and b ≥ 0. Each constituent
supplying x has levels at least (a,b)
coordinatewise and sum at most N.
Thus **every** such constituent has
exactly this pair.

So even one added tree paying Z needs
old δ positions at all N positive levels.
Before the trees, each such position
required an original A at its level.
All N corresponding original marks still
have to be paid, on both readers. Hence
at least N distinct first payers of
original ordinary births are needed.
This is a property of any concrete
realization of the exit test. It does
not depend on a particular encoding
of a diagram.

The upper bound in the same convention
also holds. Run the attaining A calls
as the original part, deferring payments
and leaving pieces of their x placements
and all the guards available. For each
old mark independently replay the suffix
that pays it, selecting only old gaps,
including old guards and old V and Y
positions. For each repeated A place
y and v in residual pieces **after**
the original triple on their respective
words. The guard for the next payer is
then strictly before these two triggers.
The first lists continue to hold. All
pieces for different repetitions can be
taken disjointly. Thus N first payments
of ordinary births and one of Z suffice.

## 4. Controls and remaining question

Run `python3 -B payment_width.py`. The
[program](payment_width.py) checks the
attaining calls on both lists and then
all the separate suffix trees using old
positions. There are 3,275 tree steps
over N from 1 to 25.

For N from 1 to 5 it also tries all
nonempty subsets of X, Y, V and W for
their respective indices at A, and
minima from up to two δ positions with
sum at most N. Two suffice since there
are two readers. It allows x at the
same level as a mark, ignoring the
order within the level. It retains
1,729,657 passing A comparisons in this
relaxation. Iteration back from B, using
only the relaxed comparisons, recovers
just the stated N+1 levels, each with
the predicted remaining number of A
steps. No one x can pay two of them.
These are finite controls, not a Lean
proof.

The [one-reader result](payment_roots.md)
counts first payers before computing the
trees. The present example says that
extending it by counting only possible
tables and labels fails already on two
words with one payment index per table.
It leaves open a bound that accounts for
**how the ordered positions are supplied**.
In particular, starting from a finite
list of separate lines is different from
having these comparisons available only
as one choice among many on a dense line.
When the positions themselves are made
by earlier calls we must account for
the debts made in supplying them.
