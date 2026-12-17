# A shortest path through the arguments at order five

**Draft decision and lower bound for [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).**
At `J = λg.g (λv.v)` the two orders `u x` and `x u` can
alternate. They can even change on different sets of inputs
at every step. In the family below the **least number of calls
before the first final test** is a distance d in a graph on
the arguments of that test. No path means no solution.

For r inside tests the original [single-source rules](tokens.md)
need at least d distinct simultaneous local returns at one cut
and at most `2 + r 2^d` at any one node of a suitable solution.
The lower bound allows **every** argument and the entire
witness to change. In particular four requests can force a
chain and a return count of at least k, for any k, with just
one binary and one unary slot per continuing callback. Only
the arity of an order-three parameter needs to grow.

This differs from [the earlier alternating example](alternating.md),
which fixed the words *written by the witness*. Here words are
part of the **input**. Unknown terms are unrestricted. The
proof uses the agreements of that example and the project's
[one-source calculus](tokens.md). It is ordinary mathematics
with [bounded checks](distance.py). It is not independently
reviewed or formalized in Lean. Section 8 gives the limits.

## 1. Parameter family

Use one atom o of order one and arrow order
`max(1 + domain order, range order)`. Work up to αβη with long
forms and simultaneous capture-free substitution. Use the
[prepared rows at J](rows.md#1-terms-and-levels). Our unknown
has parameters

```text
Z   : C → o                 S = o → o
Y_M : C → P → o             P = o → o → o
F   : P → S^k → o           C = P → S → o
b   : o .
```

A power gives a list of k arguments. The parameter orders
are 4,4,3,1. The unknown has order five and J has order four.
The witness may copy or ignore any parameter. The spare b is
an argument. No g or p is available to the witness.

Take k ≥ 0 and r ≥ 2. Let T be a set of r indices. Include
one Y_M for **each nonempty proper subset** M of T.
The inside inputs are indexed by T. In Y_M call the inputs
in M the E inputs and the others the G inputs. For Z use any
one fixed nonempty proper subset N in place of M. Write L,R
for binary projections, I for identity, D for constant b
and H for constant p at the indicated arity. Write K and K₂
for unary and binary constant formation. Put `a_d z = d z b`.

| Input | Z c | Y_M c d |
|---|---|---|
| A | `c L I` | `c L a_d` |
| B | `c R D` | `c (λl r.d b r) D` |
| E | `c D (K (c L I))` | `c D (K (d (c L I) b))` |
| G | `c L D` | `c (K₂ (c L a_d)) D` |

For the final parameter write `F X h₁ … hₖ`. At input t
choose any word wₜ on 0,…,k containing 0. A letter j > 0
acts by hⱼ. Letter 0 acts by `v ↦ X v b`. Read words
outermost first. Use these supplies and goals.

| Input | F X h₁ … hₖ | Goal |
|---|---|---|
| A | `g (λv.h₁ (… (hₖ (X v b)) …))` | `g I` |
| B | `g (λv.X b v)` | `g I` |
| t in T | `wₜ(p)` | `p` |

At k = 0 omit the h's. These are pure simultaneous tests,
before on A,B and inside on T. Use the
[product at J](../../../research/fixed_target/child.md#many-tests-one-equation)
for a single equation. The call and row counts are on this
prepared list. For open witnesses specialize additional
atoms to o and extra names to functions ending in b.
This preserves a successful conversion. Alternatively work
with the resulting long body and a spare from the start.
The constructed witnesses are closed after abstracting the
parameters.

## 2. The graph and an example

Call j **full** if present in every word. In particular 0 is
full. Draw an arrow i → j from a full i if in **some** word
the first j is strictly before the first i. Start at 0 and
seek any non-full vertex. Let D* be the shortest distance,
or infinity. Repeated letters after the first do not matter.
When specializing a letter in an inside word it transmits,
misses or hits, so a second visit cannot change a successful
pass through its first one.

For example use four rows and these two words.

```text
U     1 0 3 2
V     0 2 1 .
```

The shortest path is `0 → 1 → 2 → 3`. Use N = {U}.
One solution has body

```text
Z (λx₃ u₃.
  Y_{V} (λx₂ u₂.
    Y_{U} (λx₁ u₁. F x₁ u₁ u₂ u₃) x₂) x₃) .
```

Subscripts U,V denote singleton sets. The argument at 1
lets U check its unary before its binary. Now V needs the
same unary *after* the binary. Its binary input at the
next link needs a check at 2. At 3 the other word finally
does not use the unary. If V is extended by 3 at the end,
no vertex is non-full and there is no solution.

We prove the following assertions.

* Every solution starts with a chain of Z or Y calls down
  their c bodies to a first F. Its length is at least D*.
* Every finite D* is attained.
* At the node for that F every solution and every proof
  in the single-source rules needs at least D* local rows.
  The upper bound at the start uses d = D*.

Only calls on the indicated path count towards length.
Their other arguments and all arguments of F are arbitrary.

## 3. A forced chain and one assignment on each row

After a Z or Y call write xᵢ,uᵢ for the two variables bound
in its c body. In this proof number calls chronologically,
so the free variables of a link dᵢ come from strictly smaller
indices. Picture the inside values of xᵢ,uᵢ as additional
columns on a row. Normal forms of first-order functions
over b,p are projections or constants.

For fixed d at an inside input the exact tests are

| Call | Required hits of c |
|---|---|
| Z on E | `c D H` and `c L I` |
| Z on G | `c L D` |
| Y on E | `c D H` and `c L a_d` |
| Y on G | `c H D` and `c L a_d` |

Use the two-point order b < p. For Y on G a missed inner
call gives `c D D` outside, also a miss by monotonicity.
For Y on E with `a_d = I` the analogous computation gives
the two tests. With `a_d = H` the first suffices and implies
the second. With `a_d = D` the actual test is `c D D`.
The conjunction implies this. With its two variables free,
c can start with neither x nor u, by the first and second
tests respectively. It must give p. Z follows directly.
The same inspection shows a useful fact about **origin**.
Give different occurrences of p distinct tags and pass to
the last test in each line, called the inner test. On a hit
its surviving tag is the one in the original call. In the
E case where c starts with u the outer answer is
`d (c L I) b` and the inner answer uses `a_d` at u.
They agree on the tag, whether d selects its left argument
or returns its own pin. A constant c is immediate.
On G at Y a nonconstant successful c must start with x.

At the root and after any such prefix every inside input
still has a passing assignment in the next c body, extending
each earlier one. In particular at every xᵢ there is a
passing assignment with D, by an E test on that block.
On B all uᵢ are D. Thus none of these variables can head
the remaining term. The spare cannot either. The only
possible heads are Z, Y and F. In a finite long body this
forces the stated chain to F. This argument gives no
restriction on the arguments dᵢ or those at F.

Follow only the inner tests on each t. Before A and B,
erase g to constant b in the links and in the arguments
of the first F, retaining the outer g at that F. This gives
the following assignments.

| Input | xᵢ | uᵢ |
|---|---|---|
| A | L | I at Z, otherwise `a_{dᵢ}` |
| B | R at Z, otherwise `λl r.dᵢ b r` | D |
| t | L | `a_{dᵢ}` at Y, I or D at Z as above |

Denote erased A,B by A⁰,B⁰. The entries written using dᵢ
use its actual value on earlier columns on the same row.
On A⁰ each uᵢ is I or D. On B⁰ each xᵢ is R or D.
Write M₀ for the actual first F's binary argument and
Mⱼ for its j-th unary argument. We have

```text
A⁰     M₀ = L       every Mⱼ = I for j > 0
B⁰     M₀ = R .
```

Indeed the fresh variable bound under g at this F must
pass through all the displayed functions. Earlier d's
and the M's cannot capture it. Before erasure a constant
containing g could not supply it either. Erasing g preserves
each required projection.

## 4. Comparing uses on A and on the inside inputs

We give the two logical relations used in the proof.
A relation at ground type is lifted to arrows by requiring
related results on all related arguments. Thus expressions
in related assignments preserve the relation by induction
on abstraction, application and variables. The following
uses [the relations of the alternating example](alternating.md#3-three-relations)
with several inside inputs.

**Disjointness on A⁰,t.** Interpret the atom as the two
points 0 < 1, functions as monotone maps, b as 0 and p
as 1. Related bits cannot both be 1. All globals respect
this.

* F on A⁰ is constant b. For the G case of Z compare
  L,I with L,D. In the E case a hit of `c_A L I`
  forces `c_t L I` to miss, giving `c_t D D` outside.
* At Y the two unaries `a_d` are related, which proves
  disjointness for the inner calls. In the G case a
  missed inner call gives a missed outer call. For E
  assume `c_A L a_A` hits. If `a_A = D` it is related
  to every unary, so the outer call on t misses. If
  `a_A = H` then `a_t = D`. Otherwise `a_A = I`
  forces `a_t ≤ I` and `c_t L I` misses. In both
  latter cases the outer call has D,D and misses.

The inner assignments in section 3 also respect
disjointness by induction, since the two x's are L and
the unaries are related. This works even when A's u is D
and t's is H. Thus on t each Mⱼ with j > 0 is I or D.
M₀ is L or D. For instance if A returns the first hole
put 1 there on A, 0 there on t and 1 in the second
hole on t. This rules out R and H on t. Since the word
must hit, we conclude

```text
on each t,   M₀ = L   and   Mⱼ = I for every j read on t .
```

Its pin therefore comes from the displayed p of that F.
By the tag observation of section 3 the same is true at
the root. This fact will matter in counting returns.

**Agreement when all rows participate.** On A⁰,B⁰ and
all t simultaneously, use an atom with b,p and at least
two other distinct elements, with full function spaces. Require that if all results
differ from b, the first two agree. All globals respect
this relation. F has b at A⁰. At Z and Y the outer
binary argument to c has D somewhere on E and its
unary argument has D on B. Thus both are related
regardless of the nested calls. A column with a D
anywhere also respects this relation.

**Direct reads.** Specialize an expression of first-order
type in the globals on each indicated input, leaving
older x,u and the final holes free. Follow the normal
form on the assignments of section 3 to its result.
On any projection result this is a finite path through
old variables, each of which must project. A direct read
is a variable used on this path.

If the expression projects on both A⁰ and t, their sets
of direct reads coincide. Suppose a variable was read on
just one. Give it constant 1 on that side and D on the
other, leaving all other columns alone. Put 0 in all
holes on the reading side and 1 on the other. These
assignments are related by disjointness. Both results
are 1, which is impossible. This test does not change
the assignments of other variables defined with its
help. At a direct read all columns are independent inputs.

A second consequence is central. If an expression gives
L at A⁰, R at B⁰ and L on every t, some xᵢ **directly
read at A⁰** has value R on B⁰. Otherwise put D just
on A⁰ at the unread x's. Every old x now has a D on
A⁰ or B⁰. All u's have D on B⁰. Give the holes two
common distinct names different from b,p. The unchanged
answers violate the agreement relation. This argument
applies to M₀ and to the links, with their own older
columns.

## 5. Why a shorter path cannot suffice

For a letter j, take the direct reads of Mⱼ at A⁰. Whenever
uᵢ of a Y call is included, also include the direct reads of
dᵢ there. Iterate towards smaller block numbers. Call the
result R(j). No link is added for an x, since on A⁰ and
on all inner inside assignments the binary value is
always L. At Z there is no link.

On each t reading j this same computation gives **exactly
the same set**. Indeed the terminal results on both sides
are projections. Each included uᵢ must transmit on both
sides, so its dᵢ is L on both when present. Apply equality
of direct reads again, working backwards. An included uᵢ
of Z cannot occur on a G input of Z.

**The earlier unary.** Suppose `xᵢ ∈ R(j)` and an E input
of this block reads j. Some letter h on that input at or
before its first j has `uᵢ ∈ R(h)`.

To prove this, change just this block from its inner test
to D,H on that input. Use the earlier inner assignments
unchanged and use the inner rules again at all later blocks,
**recalculating** the links. The result at F must still
hit. Suppose uᵢ is absent throughout the indicated prefix.
A letter there with neither xᵢ nor uᵢ in its set retains
its projection. One with xᵢ but no uᵢ becomes a miss.
Here is the induction proving both statements. Earlier
columns are unchanged. Later binary columns remain L,
and later Z unaries are fixed. At each later u of a Y
used in the calculation, d formerly projected left.
If one of its direct reads has changed to D, the first
such read now ends the path at b. Otherwise it still
projects left. Thus the u changes to D exactly when xᵢ
is among those reads or their included predecessors.
There is no path to the changed H by the assumed absence
of uᵢ. Apply the same argument to each terminal argument
of the prefix. Its first loss would miss, and there
is a loss at latest at j. This is a contradiction.

**Following the links.** Begin at j = 0. Section 4 gives
an xᵢ in R(0) that is R on B⁰. While j is full and such
an xᵢ has been found, pick an E input of block i and use
the earlier unary. Move to h, using the edge j → h when
h differs from j. If h is not full we have reached the
goal. Otherwise the uᵢ is used on every t and on A⁰.
It cannot come from Z, since Z has a G input. Hence

```text
dᵢ = L on A⁰ and every t,     dᵢ = R on B⁰ .
```

The first part follows from transmission of uᵢ, the
second from xᵢ on B⁰. Section 4 gives a strictly older
xₗ read by dᵢ with R on B⁰. It belongs to R(h).
Continue from h with this xₗ. A move with h = j
also consumes a block. Strict decrease forces a non-full
letter within the length of the chain. Deleting stays
and cycles gives the claimed path and lower bound.

In fact this path can use only unary arguments with a
nonempty R(h). No identity argument written as I can
contribute. We will use this stronger conclusion below.

## 6. Printing an optimal chain

Take a shortest path `i₀ = 0, i₁, …, iₙ` where n = D*.
For step j from 1 to n let Mⱼ* be the inputs on which
the first iⱼ comes before the first iⱼ₋₁. These sets
are nonempty. They are proper too. At the last step
iₙ is missing somewhere. If an earlier step moved
earlier on all inputs, the next step would have given
a shortcut from iⱼ₋₁ to iⱼ₊₁.

Here change notation and number the new blocks from
**innermost to outermost**. Put a Y with mask Mⱼ* at
block j, binding xⱼ,uⱼ. At the first F use x₁ as X,
uⱼ as the argument at iⱼ, and I elsewhere. For j < n
use xⱼ₊₁ as dⱼ. Take a t₀ missing iₙ and use

```text
dₙ = λl r. Y_{ {t₀} } (λx u. x l r) R .
```

This gives L at A, R at B and L on every input that
reads iₙ. If N = Mₙ* and iₙ occurs on just those inputs,
Z may replace this last Y and its link. The two before
calculations follow immediately.

For the inside calculation put `Xⱼ z = xⱼ z b`. In the
body of block j there is a word with Xⱼ at iⱼ₋₁ and
uⱼ at iⱼ. Earlier letters on the path have already
become identities. Keep all outer binary variables in
{L,D,H} and unaries in {I,D,H}. This suffices since
it includes all the evaluations used by the supplies,
also when a constant contains a nested call.

* On E the first uⱼ comes before Xⱼ. The outer call
  reads the preceding part W of the word, then
  `dⱼ (c L I) b`. This deletes Xⱼ and replaces uⱼ by
  `a_{dⱼ}`. Indeed if W is constant it already decides
  the answer. Otherwise W transmits, so the repeated W
  in the inner call changes nothing. Repeated occurrences
  of a letter may always be dropped after its first use.
* On G the first Xⱼ comes before uⱼ, or uⱼ is absent.
  The outer call reads the prefix before Xⱼ then
  `c L a_{dⱼ}`. The same prefix argument gives the
  same edit.

This proves the word description for the next block.
The last new unary is I wherever read. The word returns
its final p on every t, proving sufficiency.

**Arbitrary distances on two words.** For k ≥ 1 start
both words at `0 1 … k`. In U swap each pair j−1,j
for odd j. In V do it for even j. Delete k in the word
where it was not swapped. Only a swap can give an edge
to a larger index, and it increases the index by one.
All the consecutive increases are edges. The exact
distance is k. For k = 3 these are the example of
section 2.

## 7. Counting simultaneous returns

Use the [original moves](tokens.md#2-a-smaller-kind-of-move),
identifying equal rows and keeping the ordered columns.
On each initial input there is only one possible global
source parameter F. Mark its surviving **written**
occurrence in any successful computation. Erasing all
other occurrence sites preserves the hit, by tagging
the rigid g or pin p and substituting into the conversion.

**Lower bound, with arbitrary witnesses.** Consider the
cut just at the first F in an arbitrary proof. On an
inside input t, any global-source row at this cut must
get p from the displayed p of that first F. Here is why
this conclusion applies even to quiet tuples in the
proof that differ from the inner assignments above.
Trace such a row back to the root. It was the unique
continuation at every ancestor. All other tests on
these moves use the erased source and hence survive
erasing any set of p occurrences from the witness's
supplied globals. Keep just the occurrence supplying p
in the evaluation of the cut row. By sufficiency of
the moves, the root still hits. Thus this occurrence
must be the actual surviving site. By sections 3 and 4
it is the displayed p at the first F. In particular
every unary read on this cut row transmits. There is no
shifted A or B row here, since F erased on these inputs
is constant b. The before rows can only use transmitting
unaries on A and none on B.

On each remaining row at the cut, a local-source row,
specialize the arguments of F to projections and constants.
Its word ends in b since F is erased. At most one unary
argument supplies the winning constant on that row.
It is also possible that X supplies it. Equal rows
cannot have different winning arguments. Even if two
erased F supplies were identified by their positive
inside tables, those tables determine the order of
first occurrences. Give each letter a transmitting,
missing or hitting value independently, using L,D,H
for letter 0. One H tests presence, and one H with
one D compares two present letters. Keep each unary
argument supplying such a win on some row. Replace **all
the other unary arguments at this occurrence** by I.
This preserves every row at the cut. In particular on a
local row the unaries preceding the win already transmit.
Sufficiency above the cut gives another successful term.

Section 5 now gives a path through only the kept unary
arguments. Taking a simple path, its length is at most
their number, which is at most the number of local rows.
This proves the lower bound d without keeping any prescribed
reading of the original witness. It also works for a cut
where implied tests were dropped by monotonicity within
the same source and global data.

**Upper bound.** Use the construction with n = d Y calls.
A and B have one quiet continuation each in the c child,
respectively `(L,I)` and `(R,D)`. In the link require L
or R by a return test at the corresponding ground hole.
Those tests hold after erasure. An inside row needs at
most two tests in c and one in the link. To check this
directly use the following choices for a successful
application on an inside row. When the link returns L
its projection survives erasure.

| `a_d` | c tests on E | c tests on G | link test |
|---|---|---|---|
| I | `D,H` and `L,I` | `H,D` and `L,I` | return at first hole |
| D | `D,D` | `L,D` | none |
| H | `D,H` | `H,D` and `L,H` | continuation at `b,b` |

A quiet test in c is a continuation. For G when `a_d = D`,
`c L D` alone suffices by monotonicity, even when the
candidate link changes. For E in this case use `c D D`
as in section 3. For a test with H in c the old source
must be erased. If c already gives p with both slots D,
use just this continuation and no link test. Otherwise
every indicated test with H that hits at a **stop**
continues to hit on erasure. To spell out one exception,
for G with `a_d = H` the test `c L H` could in principle
use the old source after projecting left. In this case
`c L D` already hits, so take just that continuation.
More generally use `c L D` alone at G whenever it hits.
In all other cases `c L H` there must take H. At `D,H`
or `H,D` a hit other than the new H would already work at
`D,D`. These rules meet the single-source convention and
the implications hold for all denotable alternatives.

At F each row sends at most one test to any particular
child by the [order-three argument](factor.md#1-where-a-row-can-branch-along-one-path).
All its arguments here are variables or identities. Links
other than the outermost are variables. In the outermost
link the connector of section 6 only receives the before
projection tests and tests requiring L on inputs other
than t₀. On t₀ its unary is not read and `c L D` suffices
in the outermost G call. In the connector the fixed
callback `λx u.x l r` can use L,D for A and these inside
inputs, R,D for B with a right-hole return at the
connector's link R. Thus there is no additional doubling
there. Use η-long variables throughout. Consequently
`2 + r 2^d` bounds the **total** number of rows at every
single node, and so bounds its local rows. If counting
across a whole cut instead, multiply by the number of
nodes of the printed finite witness.

## 8. Checks and scope

Run `python3 -B distance.py` in this directory. The
[program](distance.py) checks 72 pairs of inside tables
and unary values for the conjunctions. The upper-bound
choice of moves passes on 45 successful configurations,
with 594 tests of conclusion on alternative supplies
meeting the chosen demands. The program checks 342
typed rows, including deliberate changes to a unary,
a link or the connector. It uses long normalization, a
finite observer and separate head reduction.

A second calculation compares graph distance with a
bounded search that **allows extra global queries**.
Represent a first-order function by a tree on its older
columns, global binary queries, holes and constants as
in the [cut calculation](cuts.md#2-a-finite-obstruction).
For a link or a terminal argument record only whether
it gives the requested projection, gives a constant hit
inside, or fails that test. For a binary argument the
requested projection is R on B and L elsewhere. The unary
case ignores B. Saturate these vectors under the older
columns and all binary global tables respecting disjointness
and total agreement of B with all inside inputs when none
of these components is b. This latter relation works
without A by the same outer-call proof in section 4.
Use constant p on the inside inputs and b before as
an extra possible leaf. Retain maximal vectors and
generate cuts by the conjunctions of section 3. This is
a small control calculation only. It gives these counts.

| r | k | Last depth tested | First hit at 0, 1, … | No hit through that depth |
|---|---|---|---|---|
| 2 | 2 | 2 | 0, 42, 4 | 75 |
| 3 | 1 | 1 | 0, 12 | 15 |
| 2 | 3 | 1 | 0, 1002 | 1399 |

The two calculations agree for each listed word tuple.
The words here have no repeats. The proof allows repeats.
The counts are bounded checks, not the necessity argument.

The result does not require the two inside words to be
different, or compatible with a common order. It does
require the specified supplies and the available masks.
A is important because it uses **every** unary. For
instance a unary ignored on A could return the pin
unconditionally on all inside inputs via another F.
Without the common projection, direct reads need not
agree. The general order-five bound at J remains open.
