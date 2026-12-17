# Counting the simultaneous returns at a prescribed cut

**Draft theorem at J.** Keep the shape and the readings of
[the cut example](opposite_cut.md#1-the-rows-and-the-cut).
Even allowing all the binary inputs dⱼ to change together,
the two opposite orders on k blocks have the following
**least** numbers of local-return rows just after the k calls
to Z.

| Convention | Increasing | Decreasing | Total |
|---|---:|---:|---:|
| Identify equal rows only | k | 2^k − 1 | k + 2^k − 1 |
| Also discard implied rows at this cut | k | k | 2k |
| After inserting an initial u₁ in the decreasing word | 1 | 1 | 2 |

The first two counts are for the original words. The last
one holds with either convention. There are five input rows
independent of k. The counts are **not** lower bounds for
the least width of a solution to this input. They show
why a procedure that keeps the unary positions unchanged
can need unbounded width.

## 1. What is counted

Use the [single-source rule](tokens.md#2-a-smaller-kind-of-move)
on the prepared rows of that example. Recall that our unknown
has order five over one atom of order one, with αβη
conversion and simultaneous capture-free substitution.
We count distinct local-source rows at the cut. Each such
row asks for p from one marked column. We keep the physical
columns, their order and all the global data. In the first
convention no subsumption, new constraints or renaming steps
are added to the rule. The second line permits dropping a
row at this cut if a retained row with the same globals,
source and columns has some projections weakened to constant
misses. Passing that retained row implies passing the
dropped one by monotonicity.

The only possible original source on each row is E.
Its value on Tₜ reads word t, even after erasing p to b.
In particular its erased values for different t are
distinguishable. Supply a constant hit for one word and
a constant miss for the others. So local rows from these
different Tₜ cannot be identified. On A,B,V the Z calls
can all use just the indicated continuation with no returns.
It suffices to count what happens on the Tₜ rows.
After the cut one can complete any successful family of
tests on the given body by the [same rule](tokens.md#3-why-these-moves-suffice)
or just use the positive cut conditions.

## 2. A formula for arbitrary fixed words

Use the same notation as in [the storage formula](opposite_cut.md#2-the-formula).
In particular hⱼ occurs in the first word for every j.
Cⱼ is the intersection of the sets of u indices occurring
before the first hⱼ in each word containing hⱼ.
Choose a function f with f(j) in Cⱼ for every j.
If this is impossible the shape is impossible.

Fix a word t. Write A(i) for the first position of uᵢ
and B(i) for the first position of any hⱼ with f(j) = i.
Use infinity for absence. If B(i) is finite then A(i) < B(i).
Count all nonempty lists

```text
i₁ < … < iₛ      B(i₁) < infinity
                 B(i_{a+1}) < A(iₐ)   for 1 ≤ a < s .
```

Equivalently, for increasing i set N(i) = 0 if B(i) is
infinite, otherwise set

```text
N(i) = 1 + sum of N(j) over j < i with B(i) < A(j) .
```

The cost for t is the sum of its N(i). The minimum
for equal rows only is **the minimum over f of the sum
of the costs over t**. In particular a single shared
assignment `dⱼ = x_{f(j)}` attains this minimum even
among arbitrary terms in the d positions. The choice
of f precedes the sum over the different words.

## 3. Forced moves through the Z prefix

On a Tₜ row, even after a return, Z is the dark operation
`c D (K (c L I))`. A successful sufficient move has a
continuation. Its new entries for x,u must be one of

```text
(D,D)    (D,I)    (L,I).
```

In the last case it also has to ask for the return
`(D,H)` with the old source erased.

Indeed, if the continuation has x a projection, then
`λx u.x p p` would pass that test and every possible
return test except (D,H). Yet Z fails on it. This is
a countertest in the **ordinary** implication defining
sufficiency. Hence (D,H) is required. To meet it the
actual callback, with its old source erased, must have
head u in long normal form with x,u free. The only
other possibilities are b or x and they would miss.
Restoring the old source cannot change a u head here.
In particular the continuation needs u = I and no
return (H,D) can be met. A continuation (R,I) is
impossible. The countertest `λx u.u (x b p)` would
pass it and every possible return except (H,D),
and Z fails on it.

Conversely (D,I) alone suffices by monotonicity, as
does (D,D). The pair of tests (L,I) and (D,H)
suffices by [the evaluation rule](opposite_cut.md#2-the-formula).
We can follow just the continuation and, when present
as a forced split, this return. At a return the old
local mark, if any, becomes D. All x values on the
selected histories are now L or D.

## 4. A common choice for all the histories

Start with an arbitrary successful body of the specified
shape and its positive proof. Use the selected T cut rows
of section 3. Include also the tests Tₜ(Pₜⱼ) from
[the reader argument](opposite_cut.md#3-what-the-reader-must-return).
These extra semantic tests are consequences of success,
whether or not they occur in the proof.

On every selected row each dⱼ is L or D. Indeed the
three-way relation on A⁰,T,V from that argument still
applies. Erasing the global source at T and allowing a
local unary to be D do not change it. The same is true
of the relation on A⁰,B⁰,V and any list of T tests
from [section 4 there](opposite_cut.md#4-why-computed-functions-do-not-save-space).

For a given j take **all** selected T rows where dⱼ
is L, together with its extra tests Tₜ(Pₜⱼ), where
it is also L. Some xᵢ must be L on the whole list.
Otherwise every x has a D somewhere on the list
and all raw variables preserve the latter relation.
The result of dⱼ on common distinct holes would
violate it, since it gives L,R,L at A⁰,B⁰,V.
As before this works also in the presence of earlier
h,v. Choose f(j) = i. The extra tests ensure i ∈ Cⱼ.

In particular whenever the cut word must get through
hⱼ before hitting its source, the corresponding xᵢ
is L. There is no earlier hit from an h, since each
d on these rows is L or D.

## 5. The lower and upper counts

For each t start with no mark and stop position infinity.
With mark j the stop position is A(j). At step i of the
Z prefix, if B(i) is strictly before the stop, the
continuation must have xᵢ = L. To see this follow only
continuations from there to the cut. This supplies no
new hits in the remaining blocks. The word must get
through the h at B(i) to reach its source. Section 4
forces xᵢ = L. Thus section 3 forces the return at i.
Continue down **both** histories. The return changes
the stop to A(i).

The resulting lists of return indices are exactly those
in section 2 if we keep only these forced splits, always
taking the continuation elsewhere. Distinct lists at the
cut give distinct rows. At their first difference one
history has xᵢ = L and the other xᵢ = D, and later
moves do not change that column. The empty list is
global, all others are local. This proves the lower count.

For the converse use the displayed raw assignment for f.
Split with (L,I) and (D,H) exactly when B(i) precedes
the stop. Otherwise take just (D,I). Every stop change
moves strictly earlier in the word, since A(i) < B(i).
At the cut, before the final stop every u passes. Any
earlier mark that has been erased lies after this stop.
Each h that must pass used an index i with B(i) before
the final stop, hence it received a split at i and
took the continuation. Its xᵢ is L. Thus the word
reaches the marked u, or its original p if there was
no mark. The other three rows pass as in the storage
formula. This proves the exact minimum.

## 6. Opposite orders and discarding weaker tests

Take k = m with the two words reading the pairs `uᵢ hᵢ`
in increasing and decreasing order. Then f is forced
to be the identity. In the first reading only singleton
lists count. In the other every nonempty subset occurs
in increasing index order. This gives k and 2^k − 1.

Every index is a final mark in each reading. These marks
remain distinct even after discarding implied tests.
In the decreasing reading the list `1,2,…,i` gives a row
with mark i and both entries D at every earlier position.
At all later positions it has L,I. In the construction
of section 5 this is a retained stronger test for every
row with final mark i. Thus exactly k rows there suffice
if such discarding is allowed at the cut.

Finally prepend u₁ in the decreasing word and choose
f constantly 1. Both readings now have just one split.
Each needs at least one since each contains h. This
gives the third line of the table. It is a change of
the readings, not a rule for simplifying the original
proof while keeping the body.

## 7. Checks

Run `python3 -B return_count.py` here. Among 192 choices
of a continuation and a set of returns, 120 pass the
ordinary implication on all 24 inner callback tables.
There are 30 pairs of such moves with a table meeting
them after source erasure, including 20 with the forced
split. A direct minimum calculation tries the three
surviving forms of move without inspecting the reading
until the cut. On all 3,240 feasible word and assignment
pairs for three u and three h occurring once each it
agrees with the formula. The costs 1,2,3,4,5,7 have
counts 540,1728,774,132,60,6. The program also checks
opposite readings and the one-guard change through k = 8,
including the direct minimum through k = 5. These are
bounded controls for the mathematical argument.
