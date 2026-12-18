# Interleaving finite copies of a list of demands

**An elementary order lemma.** Several readers can
see the same debts in opposing orders. They can
all require the same payer. When we can interleave
copies of the whole calculation on its input lines,
boundedly many first demands can suffice even for
an unbounded antichain.

This note proves the finite combinatorial result.
[Moving insertions at interval exit](move_copies.md)
gives the hypotheses needed to use it on marked
words for [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).
An unconstrained permutation of the marks is never
allowed.

## 1. A two-line example

Suppose three demands p,q,r occur in that order
on t and in reverse on u. Take two copies A,B.
Write their positions on the two lines as follows.

```text
t    Ap   Bp Bq Br   Aq Ar
u    Br   Ar Aq Ap   Bq Bp .
```

The order within each copy on each line has been
preserved. Ap precedes Bp and Bq on **both** lines.
Br precedes Aq and Ar on both. They thus cover the
six demands. The same works for an arbitrary length
when there is just one earliest demand on each of
two independently movable lines.

In the application a whole line can carry several
coordinates of *one* demand, and a position of
a line can be used more than once. It is important
that a line have **one order across all its uses**.
The reader of a coordinate cannot reorder the
copies independently.

## 2. Statement

Take finitely many finite linear orders called
lines. A layout has points on these lines. Several
labels can refer to a point. A copy retains every
point, all its labels, and every comparison on
each line. Different copies use disjoint points.
One can interleave their orders on each line
separately. Equivalently, embed finitely many
copies of a chain disjointly into an open
interval of rationals. The same copy identities
are used on all lines. Extra layout data play
no role as long as these moves are permitted.

Fix k ≥ 1 coordinates. A demand refers to one
point for each coordinate. The point for coordinate
i is always on the same specified line. Within
each line the coordinates of each demand are
in a prescribed nondecreasing order, common to
all the demands. In particular coordinates can
be equal. Use b for the number of nonempty
blocks of coordinates, one per line in use.
Also allow disjoint intervals of the same line
to act as separate blocks. They stay disjoint
and in their prescribed order.

Assume a bound L ≥ 1 on the number of demands
with any one specified point at any one
specified coordinate. For example L can count
the marks made at one placement. If a point
closes several demands, all these demands
stay there when it moves.

**Lemma.** One can take at least one and at most
M(k,L,b) copies of the *whole* layout and interleave
them so that at most M(k,L,b) demands cover all
the demands of all the copies. A demand covers
itself. For a different demand it is enough to
be **strictly earlier in every coordinate**.
In particular we do not use any order among
the labels of a tied point.

Here is one sufficient count. In this display
k,L are fixed.

```text
M(k) = k L
M(b) = b (L + k + 1) (1 + M(b+1))^(k+1)     for b < k .
```

The empty family needs one copy and no covering
demands. An arbitrary comparison on extra points
within a copy remains true. If a construction
calls for copies within a fixed part of a line,
move the whole part into that region in the
specified order. Points not used in the test
can always be included.

## 3. A cyclic interleaving

For each block i choose the first point cᵢ that
can be the **last** coordinate in that block.
Choose a demand pᵢ attaining it. Call points
through cᵢ low and the rest high, for this
block. Thus pᵢ uses only low positions in
block i. At most L demands in the layout
use just low positions in block i. Their
last coordinate has to equal cᵢ.

Make b copies, numbered cyclically. In block
i use the following order of contiguous parts.
Preserve the internal orders of the parts.

1. The low part of copy i.
2. The whole block in copies i+1, i+2, and
   so on around the cycle through i−1.
3. The high part of copy i.

For b = 1 this just keeps the old order.
Treat all unused lines arbitrarily, keeping
the required order inside each copy.

**Claim.** A demand of copy i that uses only
high points in block i is strictly covered by
p of the preceding copy. Specifically take
p_{i−1} in copy i−1.

In block i−1 the preceding demand lies in
the low part. In block i it precedes the
high part of copy i. In any other block
the whole of copy i−1 there precedes copy i,
since i−1,i are consecutive in that cyclic
order. This proves every strict inequality.
For b = 1 use p₁ in the same copy.

Consequently in each copy i it remains only
to cover the following demands.

* At most L using only the low part of block i.
  Keep all of them. They include pᵢ.
* Those using **both** parts of block i.

When b = k each block has size one and the
second case is empty. This proves the base
case, with k copies and at most kL covering
members.

## 4. Splitting a block

Suppose b < k. Work separately inside each
of the b copies. Within copy i divide the
second case according to the number of low
coordinates in block i. This gives fewer
than k classes. In one class the fixed
coordinate order says exactly which
coordinates are on each side of cᵢ.
We now have b+1 nonempty blocks for this
class. The parts of block i really can be
interleaved independently inside their two
separate regions.

Use the induction hypothesis at b+1 for
each such class, one at a time. When doing
so, copy the **entire current layout of
copy i**, keeping both sides in their
respective regions. On the other blocks
stay inside the whole portion of this
copy there. Thus the comparisons between
copies in the claim still hold. Even when
some portions have now been repeated more
than others, there is at least one copy
of each preceding p in its designated
region.

For a later class its block order and
assignment of coordinates to the two parts
are still valid throughout the enlarged
layout. Multiplicity at a point has not
increased, since points of different copies
are disjoint. When copying an already
covered class, keep the old covering
demands **in each copy**. This suffices
because their old strict inequalities remain
true separately. The low part of the first
case is handled the same way. In particular
we keep the required pᵢ's.

Writing T = M(b+1), there are at most Tᵏ
final copies inside one original copy i.
The low case contributes at most L Tᵏ
covering demands. Each of fewer than k
other classes needs at most T upon its
own treatment and at most a factor Tᵏ
afterwards. The displayed count of section 2
bounds both total numbers over the b
copies. Composition of disjoint embeddings
gives the required single interleaving.

This proves the lemma. It uses the location
of a minimum in a finite layout only in
the existence proof. M needs no information
on the number of points of the layout.

### Several families

For several families on the same lines take
a common bound T ≥ 1 for section 2. Process
the families in turn. Each is allowed its
own lines, coordinate orders and dimension.
The other families keep their within-copy
comparisons, so the same argument applies.
For h families at most Tʰ copies suffice
and at most Tʰ covering members per family
suffice. This statement uses the original
lines as the blocks for the initial treatment
of each family. If using fixed subintervals
from the outset, keep the same partition
for every family. A bounded list of points
kept out of all families will have at most
Tʰ times as many copies.

### Where the multiplicity enters

If one point contains an arbitrary subtree
of positions, bounding the number of marks
emitted **directly** at the point need not
bound the number somewhere below it. The
low case uses the actual multiplicity of
the chosen family. The proof does not bound
the number of mutually conflicting demands
inside an indivisible block. Likewise when
each of N coordinates lies on its own fixed
input line, the number of line choices for
the families may depend on N. This explains
the compatibility with the [two-word lower
bound](payment_width.md).

## 5. Controls

Run `python3 -B order_copies.py`.
The [script](order_copies.py) constructs the
interleavings. It projects every final line onto
each copy and checks the full old order, including
unused points. It also tests strict covering of
every demand not kept.

* On 5,913 permutations on two lines of sizes
  1 through 7, it keeps two covering demands each.
* On one line, for each of 1,140 families of
  three distinct nondecreasing triples on four
  positions, with repetitions allowed within
  each triple, it checks all 8,175 resulting rows
  in total.
* With seed 211219 it tests 500 mixed families
  with 3 to 7 coordinates, including equalities
  at a point in different demands. It checks
  37,770 resulting rows and uses at most 17
  copies per family in these controls.

These are finite controls of the lemma.
They do not test whether arbitrary movements
of a position are legal in a word calculation.
