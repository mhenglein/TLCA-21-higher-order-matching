# Three length measurements at the identity target

**Draft ordinary results and a failed reduction.** For the
[ordered graph tests at J](graph.md) I get a reduction from
Post correspondence with **one extra condition** on the graph.
It suffices that in each component the first clock successors
form a line in visit order. Tile vertices can have arbitrarily
many successors. They need not have unique names, and the
three length measurements can use different sets of positions.

* The third measurement forces a **common path** attaining
  both length bounds. Two independent bounds can accept a
  false instance even with a perfect clock.
* The extra clock condition has **no implementation in the
  tests here**. Without it, six clock positions suffice to
  accept the single false tile `(a,aa)`. Even a nondecreasing
  first-successor map can fail, by allowing different symbols
  at the same distance.
* The graph tests alone compile to pure αβη equations
  with one repeated unknown of order five at
  `J = λg.g (λx.x)`. The countermodels give **positive
  matching witnesses** for those incomplete tests. This is
  not an undecidability proof for J. A decision for all the
  graph tests is also not obtained.

[An exact test for the incomplete construction](lookahead.md)
shows that it always has a model with at most two tile
vertices if it has any. A fixed false instance also
survives every prescribed finite lookahead, even with
singleton pointers and nondecreasing clock successors.

The clock here is a finite list of symbol positions. It
records positions in words, with no reference to actual time.

## 1. Source and target

Use Emil Post's correspondence problem. Given finitely many
pairs of words `(uᵢ,vᵢ)`, seek a **nonempty** finite sequence
of indices with identical concatenations in the two coordinates.
Allow empty words. See
[Post (1946)](https://doi.org/10.1090/S0002-9904-1946-08555-9)
and [Halava and Harju, Problem 1 and proof](https://cyber.bibl.u-szeged.hu/index.php/actcybern/article/download/4125/4006).
We use the undecidability theorem. The three measurements
and countermodels below concern a proposed use of the
[graph construction](graph.md), which adapts
[Takeshi Tsukada's word and ring tests](https://hexagonmath.org/pdf/2612.02069v1#page=33)
and uses the repository's
[product at the identity child](../../../research/fixed_target/child.md).

Use a finite graph with a letter per vertex, allocation
order and a second total order V. An edge `d → e` on port
p means d occurs in the p-list at e. It goes forward in
allocation order. Lists and vertices may be used repeatedly.
Write `min` for first vertex in V. An anchor is the minimum
of a specified nonempty set of recipients. When defining a
minimum it is the **actual vertex**, not its letter, that
matters.

The [specification language](graph.md#1-a-finite-specification)
can compare the first endpoints of two indicated routes from
each d. We spell out the exact routes and tests below, since
identifying the first endpoint of a path with a composition
of first recipients is in general invalid.

## 2. Construction

There are tiles and clocks. A tile bears its index and
two bits saying whether it is initial and whether it is
last. Require at least one initial tile. Use a port N
from tiles to tiles. Each non-last tile d sends to at
least one tile, with the set of its N recipients denoted
`N(d)`. Last tiles have no N recipients.

A clock carries a symbol from the input alphabet or the
terminal mark `#`. Use a port s from clocks to clocks.
Each nonterminal clock has a recipient on s, a terminal
has none. Require all these s edges to advance in V too.
For nonterminal c, let `s(c)` be its first such recipient.
For a set C of clocks write `out(C)` for the union of
**all** its s recipients.

For each tile index i use the following three tracks.
Double means replace each symbol by two consecutive
copies, preserving order.

| Track | Number of steps | Required symbols along the steps |
|---|---|---|
| U | twice the length of uᵢ | double uᵢ |
| L | twice the length of vᵢ | double vᵢ |
| D | sum of the two lengths | any nonterminal symbols |

For a tile d and track h of length k, require a nonempty
set `P(h,j,d)` of clock recipients for each j from zero
through k. Use a separate port for each pair h,j, sharing
ports across indices. Disallow any out-of-range use.
Write `p(h,j,d) = min P(h,j,d)`. Each recipient for j < k
must have the required symbol at that step. At j = k
require terminals for a last tile and allow any clock
otherwise. In particular a zero-step track has one set,
and no step-symbol requirement.

Impose these comparisons.

1. At each initial d the three anchors at j = 0 coincide.
2. At each d and j < k require
   `p(h,j+1,d) = min out(P(h,j,d))`.
3. At each non-last d require
   `p(h,k,d) = min ⋃ { P(h,0,e) | e ∈ N(d) }`
   for each track h, using its own k.
4. At each last d require the three end anchors to
   coincide. This harmless strengthening still allows
   all the examples below.

The minimum on the right of rule 2 sees all recipients
of every clock in P. The minimum on the right of rule 3
may be supplied by different next tiles on the three
tracks. No functional behavior is assumed for these sets.

### Exact implementation of the comparisons

The following are ordinary graph tests. Use only the
indicated body lists and continuations, taking all others
empty. In each comparison traverse clock bodies in V.
A body reads its listed ports in order. Each reference
to an earlier vertex opens the prescribed continuation
there for that port. The only signs occur at the
distinguished d. The first sign determines the answer.

* A required outgoing port is tested by reading it at
  every possible receiver, taking its event at d positive,
  with negative default. Reverse the sign and default
  to forbid it. Port and letter restrictions are list
  restrictions. To require s recipients after d, read
  s at clock bodies, set the body at d positive and
  an s event at d negative. There is no self-edge.
* For two direct sets use the two respective ports at
  each clock. For `out(P)` use s at each clock and, at
  clocks referenced on s, read P's port. Compare to
  the direct next-step port. P and that port are
  distinct.
* For the union in rule 3 use the track's start port
  at each clock, and at tile vertices referenced on
  that port read N. Compare to the end port at clock
  bodies. The signs at d are on N and the end port.
  There is a special case for **zero** length where
  start and end are the same port. Use a separate
  duplicate end port then, with the same letter
  restrictions, require it nonempty and equate its
  first recipient with that of the start by a direct
  comparison. Use the duplicate in the comparison with
  the union. The start-port reference to d itself
  cannot reach d again, by allocation order.
* To require the first endpoint of one route at or
  before another, read that route first within each
  clock body, set its final event at d positive and
  the other negative. Existence was required separately.
  Swap roles for the other weak inequality. This
  enforces identity of the anchors even if the lists
  are long and unordered. Each comparison is a separate
  test.

The alphabet and number of ports depend only on the
instance. In the [compiled equation](graph.md#2-types-and-syntax)
the atom o has order one. The selectors have type
`o → o → o` of order two, the callbacks order three,
the allocators order four, and the unknown order five.
The target J has order four. The roles of the ports are
unchanged if one duplicates a port as just specified.
Only the graph tests above are compiled.

## 3. With the clock condition the reduction is exact

Here is the **extra condition**. In each connected
component of the graph, ignoring edge directions,
the clocks in V order are symbol positions followed by
one terminal. Each first s successor is the next clock
in this list. Empty components of clocks need no check.
Additional s edges to later clocks are allowed. The
graph tests already constrain the tile and clock edges
as in section 2.

**Theorem.** A correspondence instance has a solution
if and only if its graph tests have a finite model with
this extra condition. In particular model existence
with the extra condition is undecidable.

**Building a model.** Allocate one tile per index of a
solution, in sequence, marking the first and last.
Take N to be the adjacent pairs. Allocate a clock for
each position of the common doubled word and one final
terminal, in order. Use that same order in V and
connect successive clocks by s. Start U and L at the
first clock. Each reads its own doubled tile words in
order, so the two tracks use exactly the symbols on the
clock and end at the terminal. The total D length is
the average of those totals. It uses the same clock
and needs no particular letters. Give every pointer
its single indicated recipient, including duplicates
for zero lengths. This satisfies all comparisons. An
empty common word uses only the terminal.

**Extracting a model's path.** Fix a component with
an initial tile. Use the number of steps from a clock
to the terminal as its remaining length. The first
clock in any nonempty set has the greatest remaining
length. Rule 2 now advances exactly one position. The
first recipient of the earliest clock in the set is
its immediate successor. No later clock can supply
an earlier one. In particular a track reads consecutive
positions, and for a tile d with track length k its end
has remaining length exactly k less than its start.

Let `r_h(d)` be the remaining length at the start of
track h. By rule 3 and the terminal requirement,

```text
r_h(d) = k_h(d) + max { r_h(e) | e ∈ N(d) }.
```

Use zero in place of the maximum at a last tile.
Because each edge advances in allocation order,
every path following N to exhaustion ends at a last
tile. By backwards induction `r_h(d)` is the largest
total length on any such path starting at d. For
each track this maximum is attained.

**Why one path suffices.** At an initial tile d all
three remaining lengths equal one number M. Choose
an N path there of maximum total D length. Write
U,L,D for its three totals. Then

```text
U ≤ M,    L ≤ M,    D = M,    2D = U+L.
```

The last equation holds separately at every tile.
It follows that U = L = M. A path attaining the
maximum on a track must do so at every suffix, or
one could improve its total. At each transition on
this path the end anchor and the next start on
each track therefore have equal remaining length.
In the component's line that means they are the
same position. The two doubled words are read from
the same start through the same terminal without
any gap. They agree. Doubling letters is injective,
as one can take every other letter. The tile sequence
is nonempty and solves the correspondence instance.

### A weaker sufficient condition

The argument only needs numbers on the anchors
occurring in one initial component with the following
properties.

* A last end has number zero. Numbers decrease by
  one at each track step.
* At each non-last tile and track, the end number is
  at least every next start number on that track.
  Equality to one of them follows already from
  rule 3, since a minimum of a finite union comes
  from a member attaining its own minimum.
* Equal numbers on positions read for U or L carry
  the same symbol. No agreement with D symbols
  is needed.

Indeed these give the maximum equations, and the two
paths of symbols still read the same sequence of
numbers. Equal numbers no longer need to identify
the actual positions. This condition can be checked
on a given finite graph by computing the maxima,
checking consistency for every anchor and comparing
letters. The component containing a chosen initial
tile suffices. Enforcing such conditions in all
solutions of a matching instance is a different
question.

## 4. What fails without the missing condition

All examples below allocate the displayed tiles
first, then the clocks in V order, and use the same
total order for visits. In each pointer sequence a
plain index denotes a singleton set. An s arrow
denotes the whole set of immediate clock recipients
when only one is given. Unlisted edges are absent.

### Six clocks, one tile, no branching in N

Take just `(a,aa)`. After any positive number of
uses the two lengths differ. Use a single initial
last tile, five a's and a terminal at index 5.
The arrows and pointer lists are

```text
s    0→4   1→2   2→3   3→4   4→5
U    0       4   5
L    {0,1}   2   3   4   5
D    {0,2}   3   4   5
```

All start anchors are 0. Rule 2 allows the three
different next anchors because the extra recipients
1 and 2 reach earlier positions than the recipient
of 0. Each s step advances, and s is even single-valued.
All comparisons hold, with a common last endpoint.
Thus the compiled tests have a matching witness
despite the false source instance.

Six is least for this one-tile graph with the stated
advancing-edge tests. A track of length four needs
five strictly increasing anchors. With just five
clocks its steps must be adjacent in V. At each step
only the earliest current member could reach the
adjacent next clock. Thus its first s recipient is
that next clock. Any shorter track from the same
start must take the same steps until it stops, since
later members cannot advance less. Its terminal
would have to be an intermediate nonterminal of the
long track, a contradiction.

### A nondecreasing first successor is still insufficient

Use three tiles in the indicated order, the first
initial with both others as its possible N successors.
Both other tiles are last.

```text
0   (a,aa)       1   (ab,c)       2   (ad,b)
```

No correspondence solution can use tile 1 since c
never occurs on the top. None can use tile 2 since d
never occurs on the bottom. Tile 0 alone cannot work.

Use the following clocks, with the list of s targets
written underneath.

```text
index    0  1  2  3  4  5  6  7  8  9 10 11 12
symbol   a  a  a  a  a  a  b  d  c  b  d  c  #
s        1  2  4  5  6  7  9 10 11 12 12 12  -

tile     U                L                 D
0        0 1 2            0 1 2 4 6         0 1 2 4
1        2 4 6 9 12       8 11 12           4 6 9 12
2        3 5 7 10 12      6 9 12            4 6 9 12
```

The first successor is nondecreasing. All pointers
are singletons. The end minima at tile 0 are
`min(2,3) = 2`, `min(8,6) = 6` and `min(4,4) = 4`.
Both paths attain all three length maxima. But clocks
6,7,8 have different letters at remaining length two.
Equal positions by number alone would not guarantee
equal symbols. This also refutes a proof that tries
to replace the extra hypothesis just by monotonicity.

### Why the third track matters even on a line

Drop D only. Use the same tile graph, with

```text
0   (a,ab)       1   (bcd,d)      2   (d,cd).
```

A solution would have to start with tile 0. It
would then need tile 1 to supply the first b on
top, and the next symbols would disagree, c above
and d below. Take the linear clock `aabbccdd#`,
with s moving to the next position. Use consecutive
tracks specified by these inclusive start and end
indices.

```text
tile      U       L
0         0..2    0..4
1         2..8    6..8
2         6..8    4..8
```

U and L have equal maximum length eight, attained
only through tile 1 and only through tile 2
respectively. No common path attains both. D
would need length eight from the initial anchor,
but its maximum is three plus four, only seven.
This is the error prevented by the third measurement.

## 5. Checks, obstruction and next step

Run from the repository root.

```sh
python3 -B experiments/closed_children_overnight/j_five/clocks.py
```

**PASS with Python 3.9.6.** [The bounded examples](clocks.py)
check the numerical conditions and replay the first-sign
comparisons on the three countermodels and three honest
models. The honest ones include one-sided empty words and
a single doubly empty tile. All 262 directed comparisons
pass. Changing one pointer in each of three separate
controls produces six failed comparisons. For two positive
sets of tests and one changed control, 66 individual
comparison rows agree with β-normal η-long evaluation
and the finite interpretation. The two evaluators share
the typed syntax. These checks use the labels present
in the model. They do not test a full packed equation
or replace the unrestricted extraction argument of
[the graph note](graph.md). The five-position check
considers 315 forward maps with nonempty sets of targets,
including maps that are not functions.

An additional limit on a possible repair is worth
recording. The present graph language is closed under
disjoint union of two models of the same specification,
with any interleaving of their V orders preserving the
orders on each part. Keep edges within each part and
preserve its allocation order. At a marked vertex all
events in the other part are silent and never enter
its part. List conditions and occurrence requirements
are preserved. Thus a proposed repair requiring one
global terminal, or global monotonicity under arbitrary
interleavings, would have to explain how it escapes
this closure. This is why section 3 uses components.

The immediate question is how to recover the local
number and symbol conditions of section 3 under arbitrary
solutions, or to design a different clock representation.
A proof using only the displayed comparisons would have
to explain the explicit false instances. No claim of
a complete reduction at J, independent review or Lean
verification is made.
