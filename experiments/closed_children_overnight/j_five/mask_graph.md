# Which earlier calls can supply several choices together?

**Draft theorem for [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).**
The [shortest path on arguments](distance.md) needed a call
for each nonempty proper subset of the inside inputs. Here
one can give **any nonempty list** of the displayed calls.
The earlier numerical distance can be too small. In one
[example](#7-examples) four unary arguments need five calls.

The final parameter may now take arbitrarily many arguments
of any first-order arities. On the two before inputs it may
ask for different projections at **many** arguments. Either
input may ignore any argument. On the inside inputs it may
use arbitrary first-order trees. Allow several final parameters.

The result is a decision and an exact least length of the
main chain for these supplies. It gives a computable sufficient
bound on simultaneous local returns. It does not require a
prescribed witness shape. A call can supply a terminal
argument and several links at the same time. To check this,
record **where its unary is read first**. This is a set
of argument positions. An earlier call must cover the whole
set. Choosing an earlier call separately on each input
would lose the requirement of one common term.

This uses [the preceding distance proof](distance.md),
the [earlier alternating chain](alternating.md) and
[inside synthesis](cuts.md#1-a-fixed-finite-family-of-global-tests).
It is ordinary mathematics, without independent review or
Lean verification. [The program](mask_graph.py) checks
bounded instances. The unrestricted question remains open.

## 1. Inputs

Use [prepared lists](rows.md) at `J = λg.g (λv.v)`.
One atom o has order one and arrows have order
`max(1 + domain order, range order)`. Equality is αβη.
Use long normal forms, fresh binders and capture-free
simultaneous substitution. Put

```text
S = o → o       P = o → o → o       C = P → S → o .
```

There are two before inputs A,B with goal `g I` and
a nonempty finite set T of inside inputs with goal p.
The body has a spare b and cannot write g or p. In
addition to b take these parameters.

* A nonempty list of Z and Y parameters of types
  `C → o` and `C → P → o`. Either kind may be absent.
  For each specify a nonempty set M of inside inputs,
  called its mask. M may be all of T. Call t in M an
  E input of this parameter and every other t a G input.
* One or more F parameters, with arguments
  `o^{n_j} → o` for j in a finite set J₀ and result o.
  The list and arities may vary with F. Zero arity
  means o.

The Z and Y parameters have order four and F has order
at most three. The unknown has order five. Use the same
supplies as [the distance proof](distance.md#1-parameter-family).
L,R are binary projections. D means constant b, I is identity,
K and K₂ make unary and binary constants. Write `a_d z = d z b`.

| Input | Z c | Y c d |
|---|---|---|
| A | `c L I` | `c L a_d` |
| B | `c R D` | `c (λl r.d b r) D` |
| E | `c D (K (c L I))` | `c D (K (d (c L I) b))` |
| G | `c L D` | `c (K₂ (c L a_d)) D` |

On A and B require the body at each F to be `g (λv.W)`,
where W is any tree on the formal arguments, b and v.
An internal node j has nⱼ children. On t take any such
tree on the arguments, b and p. The trees on the different
inputs can be unrelated. The form on A,B matters. In
particular erasing g makes *every* F constant b.

An open solution can be specialized by collapsing extra
atoms to o and replacing extra names by functions ending
in b. Conversely the proof constructs terms closed after
abstracting the parameters. The [product at J](../../../research/fixed_target/child.md#many-tests-one-equation)
realizes these tests with a common substitution. We count
on the indicated list.

First require one expression P₀ solving just the inside
inputs. This is necessary and effective by the
[projection decision](../../../research/observations.md#projection-targets-at-every-order)
based on Padovani's cellularization. Use the globals
and b as parameters of the expression and test at p,
as in the [cut test](cuts.md#1-a-fixed-finite-family-of-global-tests).
After a positive decision enumeration gives a witness.
This step can also use an explicit P₀ when one is known.
It needs no order-five decision at J.

## 2. Turn the terminal tests into words

Guess the first F. Guess paths to v on A and B through
its two trees. Each path prescribes just one direction
wherever it uses the same argument, and cannot pass through
an argument of arity zero. Write α,β for the two partial
direction maps. On each position used on B alone guess
one of **literal** and **stop**.

Read each inside tree down to a leaf or an earlier stop.
Record a word wₜ on argument positions as follows.

| Position j | Action |
|---|---|
| α defined | Write j and continue at α(j) |
| B alone, literal | Continue at β(j) without writing j |
| B alone, stop | Write j and end the word successfully |
| Neither A nor B | End successfully without writing j |

A leaf p ends successfully. Discard the guess at a b leaf.
A ground argument in the last line ends the word too.
Repeated letters may be kept.

The positions available for the next step are those in
α and the B-only stops. Let B₀ consist of the available
positions with β defined. Choose a subset Q of B₀
containing every stop and every position with two
different prescribed directions. At each j in Q we must
make a binary choice, left for A and the visiting inside
inputs, right for B. It can be useful to make a choice
even when α and β agree. The left branch may then use
unaries that always miss on B.

For a set S of positions put

```text
T(S) = { t | wₜ contains a letter of S } .
```

Say S is **free** if T(S) misses some available mask.
It then has a binary choice without any old column. Use
the parameter of this mask in one of

```text
λl r. Z (λx u.x l r)        λl r. Y (λx u.x l r) R .
```

It gives L on A and T(S), and R on B. These calls in
arguments do not count on the main chain. In particular
the empty set is free.

## 3. The finite graph

Process the chain from the first F **outwards**. A state has

* remaining terminal positions j in Q with {j} not free,
* a collection of non-free sets S for links still to be
  supplied.

Initially take all the indicated positions and no sets.
Identical sets can be identified. A state with no demands
accepts.

For an edge choose an available Z or Y. Label each available
position by X, U or blank, using no U on B₀ outside Q.
Write X and U also for the two disjoint sets thus labelled.
Perform these checks.

1. In each word with any labelled position the first such
   position must have U on E inputs and X on G inputs.
2. For Z no G word may contain **any** U.

This edge can pay terminal demands in X. It can also pay
link demands S with `S ⊆ X ∪ U`. Pay at least one demand.
Remove the ones paid. For Y add one demand for U unless
it is free. This addition takes place **after** removal,
even if exactly the same set was paid. At Z add nothing.

With m available positions at most m demands are present,
counting the two kinds together. For example
`(1 + m + 2^m)^m` bounds the number of states by encoding
a sorted padded list. For m = 0 there is just the empty
state. Find a shortest accepting path by breadth first
search, taking the minimum over all the finite guesses.
It is safe to pay every eligible demand on taking an
edge. Adding payments does not increase the next state's
requirements. A later edge that has nothing left to pay
can simply be skipped, since it would only add a demand.

**Claim.** No accepting path means no solution. Otherwise
the minimum is exactly the least number of Z or Y heads
from the root through c bodies to the first F. There is
no bound in advance on the terms at the links, on their
use of earlier variables or on the arguments at F.

## 4. The first readings in an arbitrary solution

We use two consequences of the [inner tests](distance.md#3-a-forced-chain-and-one-assignment-on-each-row).
An inside hit requires the final test in each line below,
and also the other test where present. H is constant p.

| Call | Tests on c |
|---|---|
| Z on E | `D,H` and `L,I` |
| Z on G | `L,D` |
| Y on E | `D,H` and `L,a_d` |
| Y on G | `H,D` and `L,a_d` |

Follow both obligations to see that the term must have
the claimed main chain. At each step x,u are the variables
bound in c. The binary x has a miss on some E row, and
this row continues through every later c. Each u misses
on B. Neither can head the remaining body. Thus a finite
successful term must reach a first F.

Follow just the **last** tests to obtain one passing inside
assignment per t. On A,B erase g everywhere except at
this first F. Work on its arguments and all the links
with the erased globals A⁰,B⁰. On A⁰ and every t each
x is L. Each u at Y is `a_d`. At Z it is I on A⁰ and
E, D on G. On B⁰ the x is R at Z. At Y it is R when d
is R, otherwise D. Every u is D on B⁰. The actual before
hit has to transmit the fresh v through its visited
arguments. A constant made from an earlier g cannot do
this. This gives consistent paths α,β with the indicated
projections, unchanged on erasure.

Use the following two relations, lifted at arrows by
preservation on related arguments.

**A⁰ and t.** On the two points b < p related bits cannot
both be p. Use monotone maps at arrows. All globals and the
last-test assignments above respect disjointness, exactly
as in [the two-input calculation](distance.md#4-comparing-uses-on-a-and-on-the-inside-inputs).
For clarity this uses no restriction on the F trees beyond
constant b on A⁰. At Z and Y the L inner arguments agree
and the unaries are related. A G outer call cannot turn a
miss there into a hit. For E at Y, if `a_d` on A⁰ is D,
then it is related to any outer unary. If it is H,
`a_d` on t is D. If it is I, `a_d` on t is at most I
and a hit of the A⁰ callback forces `c L I` to miss
on t. These last two cases give D,D outside. The Z
calculation is the case of identity.

Hence an argument projecting on A⁰ can only use that
projection or miss on t. Indeed put 1 at the chosen
hole on A⁰ and 1 at all *other* holes on t. A t using
the argument in its successful run must see the
projection.

Normalize such an argument on each input with its older
variables and the holes free. On a projection result
read the path to its hole, taking the indicated arms
of the older variables. The ordered list of their
**first** reads is identical on A⁰ and t whenever both
project. To see equality of sets, change a name read
on just one side to constant 1 there and D on the
other. Give 1 at all holes on the other side and 0
on the reading side. Both results would be 1. At a
reversal of two first reads, put constant 1 at the
earlier of the two on each side and D at the other,
with all holes 0. Again both give 1. These tests
treat older variables as independent arguments.

For each such position j also include the reads in
earlier links. When a u at Y is read it transmits on
both sides. Its link d therefore selects L on both
sides. Immediately at this u, insert the list of reads
of d on its way to the left hole, recursively. Work
towards strictly older blocks. No insertion at x or
at Z is needed. The resulting lists still have identical
orders of first reads. Keeping just the first read of a
repeated name before inserting its list does not affect
this order. The first copy already inserts every name
of each later copy. These expanded lists are defined on
A⁰ and are valid on every t visiting the position.

**Agreement with B⁰.** Take any subset V of T meeting
every mask. Use B⁰ and these inside inputs, with or
without A⁰. On a set of ground values with b,p and
enough fresh names use the relation
`if all results differ from b then all agree`.
All globals preserve this relation. F is constantly b
on B⁰. In each outer Z or Y call a binary argument
has D on some E input in V and the unary has D on B⁰.
Use full functions at arrows, lifting the relation
as above.

Consequently, for an expression on these inputs giving
a projection on B⁰ and a non-miss everywhere, the
**first head with older variables free is common**.
Give every old variable its own constant name, common
to all rows. Give distinct common names to the holes.
Every result still differs from b, because the open
head could not have been b. Equality of names now
identifies the head. In particular when an expression
must select different holes on A⁰ and B⁰, with non-misses
on V, the common head must be an older x, and it must
be R on B⁰. A unary would miss there. Different holes
are not necessary for this conclusion if the expression
reads any old variable on A⁰.

## 5. Extracting a path

At the first F follow its actual inside trees with the
last-test assignments. At a position j used only on B,
collect **all** inside inputs visiting it.

* If this set misses some mask, choose stop.
* Otherwise apply agreement without A⁰. A common hole
  gives literal β(j), with no older read at this
  position. A common older head must be an x projecting
  right on B⁰. Choose stop in this case too.

Positions used on neither side end the word. On positions
with α, disjointness forces the indicated direction
whenever they are visited. Thus each recorded word is a
prefix of the successful calculation with the indicated
omissions. In particular the word cannot end unsuccessfully.
A stop may now be visited by fewer inputs than before.
A stop that is still non-free has its common x as
first head on every visiting input. Count just that
read there, with no other reads in that position.
Count no reads at a free stop.

Activate every required position in Q. Also activate
positions used on both A,B that have older reads on
A⁰. At each non-free activated position with α, apply
the common-head argument with A⁰ using T({j}). We
obtain a first x projecting right on B⁰. This also
holds at non-free stops. Assign each such root demand
to its block.

For any block label j by the first of its own x,u
in the expanded list at j. Leave it blank if neither
occurs. Use the special convention above at a stop.
The labels are independent of which visiting t is
used. Positions absent from every word may be left
blank. They cannot have a non-free terminal demand,
and removing them from a U set keeps T(U) unchanged. Each block has X at the positions assigned to
it as a root. No U occurs at a position in B₀ outside Q.

**Why the first label must be correct.** Change the
block from its last test to D,H on E or, at Y, H,D
on G. The earlier assignments stay fixed. Recompute
all later assignments by the last tests. These choices
have to succeed. Up to the first read of the changed
pair the path is unchanged. At that first read the
value is the corresponding constant. This is true
even through the link insertions. At a later u used
on the path its link d originally returned its left
hole. Until a changed read it still does. On a first
changed read in d the constant becomes the value of
the whole unary. This follows by induction on later
links, or by inlining `u z = d z b` along the paths.
At a literal B-only position the free result already
was its hole. At a non-free stop the first x is a
literal head, so a D there immediately loses. There
is no demand past a shortened word. Therefore X
first on E or U first on G would cause a miss.
At Z a G input cannot read u at all since u was
already D on its last test.

When a block must be used on B⁰ for R and also has
a U position, its link at Y must give

```text
R on B⁰,     L on A⁰ and every t in T(U).
```

There is a U read on A⁰ at each such position and
on each input visiting it. No U is taken from a
shortened stop. If U is non-free, agreement gives
one strictly older x as the first head of this link.
Assign the resulting link demand to that older block.
At every position in U the expanded list includes
this x, so the older block will have X or U there.

This proves extraction. Traverse the blocks from the
inside out, using only those assigned at least one
demand. For identical pending sets take any one
assigned older block when combining the demands.
All such choices are on the unprocessed side. The
finite graph can make these payments, so its minimum
is no larger than the original chain length.

## 6. Making a witness from a path

Number the edges 1,…,n from the first F outwards. Nest
the calls accordingly. A payment at edge i uses its xᵢ
as selector, so that the selector of a link is bound
strictly outside its use. At free sets use the expression
in section 2. For each Y use the selector of its U set
as d, including a free selector when U is empty.

At a terminal position where α is defined begin with its
chosen hole. At a B-only stop begin with P₀ instead.
For each of these positions j do the following.

1. Take i in the order 1,…,n. For U at j wrap the
   expression v so far in `uᵢ v`. For X at j wrap it
   in `xᵢ v b` unless this edge pays j as a root.
   At an unactivated B position use its β hole instead
   of b on the right. There is no U at that position.
2. If j is activated, take its selector with this
   expression on the left and its β hole on the right.
   This includes a root paid for by a free selector.
3. Abstract the holes. At B-only literal positions use
   the prescribed projection directly. At positions
   used on neither A nor B return P₀ ignoring the holes.

All new binders are fresh. Inserting P₀ uses only the
original parameters. There is no call to the term being
constructed. Before, every x projects left on A and
right on B, and every u transmits on A. This follows
from outside in using the selectors. Thus the terms meet
the prescribed before tests. Extra copies of g cannot
intervene since every relevant selector returns the
required hole.

**Inside calculation.** For each t the terminal answer
is a word ending at p. At an X test read `Xᵢ z = xᵢ z b`.
For this calculation give all remaining x's values in
{L,D,H} and unaries in {I,D,H}. This includes the actual
calls, since a nested ground result used as a binary
constant gives D or H. The second argument of xᵢ thus
does not matter. Every free selector used at a visiting
position gives L. A B-only stop or a position unused
on either before input returns the inside answer after
its indicated tests.

Eliminate blocks in order 1,…,n, using the
[word calculation](distance.md#6-printing-an-optimal-chain).
At Y, if the first read of its pair is U on E and X
on G whenever present, the effect on the word is
to delete its X and replace its U by `a_d`. On E
the prefix before the first U either decides the
answer by a constant, or transmits unchanged in both
copies of the continuation. On G the same argument
applies before the first X. If neither occurs the
word is unchanged. At Z on E delete both letters.
On G at Z no U is read and X can be deleted.

The replacement for a U at Y either transmits by its
free selector on t, or inserts an X of the block that
paid the link. **This insertion cannot invalidate a
label.** It is inserted at the position of a U of
a strictly inner block. The paying block has a label
at that same position by the subset test. Its own
explicit test there comes earlier in the word, by
the order of wrapping in step 1 or by the outside
root selector in step 2. Thus the inserted X is
never the first read of its pair in that position.
This covers several insertions from different links
at once. Repeated letters can be tracked without
deleting duplicates until their block is processed.

This verifies the first-label conditions when each
block is eliminated. All remaining words end at p.
Consequently the graph constructs a genuine solution
at its stated length. This proves the minimum claim.

**Simultaneous returns.** On a positive instance print
the witness including P₀, expand the selectors and
normalize. With h its ground-head height, let B ≥ 1
bound the total number of child tests from a single
row at any head in the [one-source rules](tokens.md).
The finite menus give such a B. Then `(2 + |T|) B^h`
bounds even the total number of rows on a cut by
counting a proof on this witness. On a negative use
zero. This is a computable sufficient bound, not an
estimate of the least return count.

## 7. Examples

Use one mandatory binary position 0, then ordinary
unary positions as in [the distance family](distance.md#1-parameter-family).
Here 0 needs opposite projections on A and B. A
also uses every unary. Number the inside inputs from
zero and encode a mask as the sum of 2^t over its t.

* A B-only stop is sometimes needed. Use two inputs
  U,V, Y masks 1 and 2, and F with arguments X,h.
  At A use `g (λv.h v)` and at B use `g (λv.X b v)`.
  At U,V take `h (X p b)` and `X p b`, respectively.
  The B literal R misses. Use a stop at X. The words
  are `h X` and `X`. Take Y with mask 1, label h by U
  and X by X. The U set is free by mask 2. The body
  at the terminal is `F (λl r.x P₀ r) u` with
  `P₀ = F L I`. Here x,u are the block variables.
  The left branch returns the common inside answer
  without inspecting l.
* With words `1 0`, `0 2 1`, `0` and just Y masks
  1 and 2, the earlier distance is one. Now the
  minimum is **two**. Position 1 must come first
  on input zero to allow X at 0. It cannot be paid
  for free since the first two words both see 1.
  Use Y masks 1 then 2 from the inside out, each
  with U at the next position. At 2 the first
  word is absent from T({2}). With mask 1 alone
  the second call is impossible. In that case
  every non-free demand leads to another one since
  the first word has to see U.
* With the words below take just Y masks 25,10,22,5.
  The finite search gives minimum **five** with only
  four unary positions. The indicated X and U sets
  give one path. Braces enclose positions.

```text
input     word              edge    mask    X        U
  0       0 2 1               1      22    {0,2}    {1,3}
  1       3 1 0               2       5    {3}      {1}
  2       1 0 3               3      25    {1}      {2}
  3       4 2 3 0 1           4      22    {2}      {3}
  4       4 3 0 2 1           5      25    {3}      {4}
```

The rows in the two halves of the display are separate
lists. An edge always acts on every input. Position 4
is free by mask 5. The simple path bound by the number
of unary positions cannot be used for these supplies.

## 8. Checks and remaining restriction

Run `python3 -B mask_graph.py` here. The checks include

* 67 typed rows with η-long normalization, finite
  observation and separate head reduction. They include
  B-only stops and literal choices, a ternary argument,
  and one call paying a root and two links.
* 3,853 comparisons of the computed minimum with the
  simple distance for the complete lists of Y masks.
* 726 comparisons through depth two with the bounded
  column search of [the distance check](distance.md#8-checks-and-scope).
  Its agreement test here uses every support meeting
  all the available masks.
* 1,200 more comparisons through depth one allowing
  either before input to skip either of two arguments.

These are small finite checks. The program uses direct
inside answers for the typed examples. It does not
implement the general projection decision. Section 5
uses the simultaneous disjointness of A with each t,
and uses the exact two tests at a Y to identify the
first required name. A general parameter may depend
on several other arguments, have a different action
on A, or allow incompatible first readings. No
normalization to the displayed form is claimed.
