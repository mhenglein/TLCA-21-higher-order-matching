# Compressing returns under nested sets of projections

**Draft ordinary proof for review.** At the identity child
`J = λg.g (λx.x)`, allow any number n of initial requests
at order five. This note gives two sufficient decision criteria
and a limit on extending the [two-test method](two.md).

At a cut, an old local is **available** on an original request
if the request gives it a projection. Suppose these sets of
requests are linearly ordered by inclusion as we range over
locals. Suppose also that no two colors needing returns can
be separated by a binary query on their erased inputs. Then
with q original requests still present, **at most q+1 returns
per color suffice**. No bound on the number of returns sent
by a single call is assumed in this local assertion.

[Section 6](#6-a-second-decision-theorem-without-nesting)
removes the nesting assumption if no pair can be distinguished
after passing an extra test through g. This allows projections
to be dropped at a first miss.

Without nesting, three fixed initial tests can reach cuts
requiring unboundedly many rows for a specified class of
compressions. Those cuts are solvable. The example does not
give a lower bound on decision procedures or on smallest terms.

## 1. Setting and route

Use one atom o of order one, αβη equality and long forms.
The question is to find one term satisfying ground requests
on a common unknown of order at most five. These are the
requests obtained from [arbitrary inputs at J](rows.md).
Use the [one-source reduction](tokens.md). Here are the
relevant conventions.

* A **color** t is one initial request, fixing the tuple of
  values for the leading parameters of the solution, called
  globals. Before, the required answer is `g I` with g fresh
  and `I x = x`. Inside, the answer is a fresh p. The spare
  b always misses. Erase the source to obtain the **dark**
  globals of color t, written over b alone.
* A cut has a common list of old local variables of types
  `oʳ → o`. Order five ensures they have only ground inputs.
  A miss means `K b` at any arity, ignoring all arguments.
  The witness has the globals, the locals and b, with no
  access to the private names g,p.
* Q consists of the q surviving original requests. Each
  uses the original globals of its color and has projections
  or misses for locals. R consists of **returns**. Each
  works inside on its dark globals, with one local given
  constant p and the others projections or misses. Each
  row asks for the same ground expression to hit.
* The support of x is the subset of Q having a projection
  at x. Call the supports nested if for every x,y one of
  their supports contains the other. The projection indices
  on a support need not agree.
* Two colors are separated if a ground term over the globals,
  b and two fresh ground holes returns one hole on one dark
  tuple and the other hole on the other tuple. This is a
  finite check by the [binary query test](cuts.md#1-a-fixed-finite-family-of-global-tests).
  In particular comparable dark tuples under the inside order
  cannot be separated.

The route is to follow the open roots of a common answer
on the returns, stopping a block at the first miss of any
original request still following the same path. Each stop
uses up a different original request. To reconstruct, several
occurrences of the same local in different branches must
share **one** replacement. Nesting makes their simultaneous
implementation possible.

## 2. A common tree for the returns

Assume R is nonempty, no pair of its colors is separated,
and M solves the cut. Construct a finite tree T with local
heads, which works on R without globals. We need a property
stronger than solvability on those rows.

At a node write σ for the path of local projection choices
to that node. Consider the rows of R giving exactly those
projections on that path. For each represented t, supply
its dark globals and substitute the projections σ in M.
Normalize leaving the remaining locals free. The result is
a first-order tree on these locals and b. Its root must be
a free local x. A b root would fail every such return.
All these roots coincide. Otherwise substitute for each
remaining local a function returning one of two new holes,
making the two different roots give different holes. This
is a separating query, since the same σ was used throughout.

Place x at this node. No row reaching it can miss there.
Constant hits stop, and projections go to the indicated
child, extending σ. Use b at children with no rows. A
variable fixed by σ cannot be the next free root, so the
construction terminates with no variable repeated on a
path. For a ground local all rows reaching it must stop.
Thus T solves R. More importantly,

> At any nonempty node x reached along σ by a return of
> color t, M still hits with just the projections σ, a
> constant hit at x and **misses everywhere else** on
> that dark tuple.

This follows from the open root before the remaining locals
are assigned. No assertion about an original global source
is needed for this property.

## 3. Partitioning T

Make the root a block start. Follow each row of Q down T
using its projections as long as possible. At its first
miss at a nonempty node mark that node as another start,
if it is not a start already. Stop following that row.
A path reaching an empty child stops too. Each row marks
at most one node, so there are at most q+1 starts.
The block of a node begins at the last start on its path,
including the node itself.

For a non-root start with variable x, some row of Q
projects at **every** earlier variable w on its path
and misses at x. By nesting,

```text
support(x) is a proper subset of support(w)
for every such earlier w.
```

In particular an original row projecting at x can safely
query any of these w. Its projection indices may send it
off that path.

For each return r that stops in the block starting at x
with path σ, keep one compressed return of r's color.
Use precisely σ, a constant hit at x and misses on all
other locals. Coalesce duplicates. There are at most q+1
such returns per color. Keep Q unchanged. By section 2
the **same** M solves this new list. This proves the
forward implication without increasing term size.

## 4. One replacement per variable

We give the converse with a finite certificate. For each
local variable x of arity r make a term Pₓ of that type,
using the old locals and b. Its inputs are z₁,...,zᵣ.
We require

1. on each original row with a projection at x, return that
   projection;
2. for each return, give at least the entry of x on its
   associated compressed return.

Inside, a hit is greater than every projection, and a miss
is least. On an original miss we need nothing. All right
sides of the replacement use the original locals, with
simultaneous capture-free substitution into the new answer.

**At one start labelled x.** Use that block of T, including
its x root. Under child j of the root replace every next
block start and every empty child by zⱼ, without entering
the next block. When x is ground this just gives x. On
an original row following the prefix and projecting at x,
this returns zⱼ for the chosen j. Before it could encounter
a miss it would have reached a new start. A return stopping
within this block gets p. A return passing into a later
block gets zⱼ, the original projection of x on this path.

**Combining starts labelled x.** Take the union of the paths
to these starts. None extends another, by non-repetition
in T. Follow this finite prefix tree with its actual local
heads. At a designated start use the expression just
constructed. On any branch leaving the prefix tree use
`x z₁ ... zᵣ` unchanged. Abstract the z. If x has no start
take x itself.

For an original row projecting at x, every prefix query
is available by the strict containment above, since each
belongs to a path to at least one of these starts. Either
the path leaves the prefix tree and x is used unchanged,
or the row reaches its start and the block gives the right
projection. This checks requirement 1 even if there are
many starts with label x.

For a return consider just the non-misses of its compressed
row. At its last start the block gives p. For a variable
on the earlier path, if its occurrence was a start the
corresponding block gives the correct projection. Otherwise
the return leaves the prefix tree for that variable before
the occurrence in question and uses the unchanged projection.
Indeed an occurrence not marked as a start cannot have a
later start of the same variable below it. This proves
requirement 2. There is no requirement on other variables.

A solution of the compressed question with all Pₓ substituted
now solves the original question by the [substitution order](rows.md#1-terms-and-levels).
The larger first-order terms are used only in reconstruction.

## 5. Effective rule and stopping argument

Neither T nor M is supplied to the algorithm. Guess a list
of at most q+1 returns per represented color on the **same**
local variables. Map each old return to one new return of
the same color. Check existence of the Pₓ above separately.
This is finite. For each x close first-order answer vectors
under all old local heads, starting with b and the ground
holes zⱼ. Coordinates are the old rows. A value is b, p
or one of the holes, with p unavailable on originals.
Entries are projections or constants, so these vectors are
exact. Accept a vector if it meets requirements 1 and 2.
A hit allowed in place of a projection is used only on
returns. The before order does **not** permit that inference.
This certificate suffices for soundness even for a guess
unrelated to any particular tree.

Here is one uniform input criterion for n initial requests.
For n = 0 use the spare or pure inhabitation. Otherwise require
no separated pair of colors. Choose a common linear order
on the initial colors. In the [ordinary finite menus](tokens.md#2-a-smaller-kind-of-move)
require the following property.

For every global head, take any subset of original requests
and at each of them any tuple of denotable arguments making
that application hit. There must be a simultaneous choice
of sufficient moves actually met by these tuples, including
the erased tests on fresh returns. For each child, **among
the originals continuing to that child**, the support of
each new local must be an initial segment of the chosen order
restricted to those originals. A child with no continuations
imposes no condition. A first-order head adds no new locals.

This condition is effective by the [finite tables](rows.md#2-computing-the-finite-data)
and the [test for returns after erasure](tokens.md#4-what-must-be-remembered).
It may be checked on the actual fixed supplies for simultaneous
ground tests. For nested inputs and source choices use the
finite disjunction, requiring coverage of all surviving
alternatives for a negative answer. The order can be tried
by finite enumeration. An easy sufficient test is to have
only one color ever receive any projections on continuations,
with arbitrary slots on the separate return tests.

Use B = n + n(n+1). Let K ≥ 1 bound the number of rows a
single parent can send to a child in the menus. Keep states
with at most BK rows, with all Q supports initial segments
in the restricted order. Equal rows of the same color and
equal columns of the same arity can be identified as usual.

* On at most B rows use the ordinary rules, including empty
  success by the spare. Keep only children with the specified
  ordered supports. Old supports are restricted to surviving
  originals, and the hypothesis permits all new ones.
* On larger lists use the compression above, checking its
  certificate and keeping Q unchanged. There are at most n
  colors of returns and q ≤ n, so the new list has at most B
  rows. The old supports on Q are unchanged.

Least closure is finite by [column counting](rows.md#5-what-bound-would-suffice).
Induct on ground-head count of a common answer, then list
size, for completeness. Ordinary moves decrease head count
at every required child. On a larger state sections 2–4
give a certified compression with the same answer and fewer
rows. The inverse certificates and ordinary term construction
give soundness. For pure witnesses also require the usual
inhabitation test and replace the spare in a successful term
by a fixed pure ground inhabitant of the leading context.
For unrestricted witnesses closing extra names to spares and
identifying extra atoms suffices, as in [the initial reduction](rows.md).

This input criterion is only sufficient. At an individual
cut sections 2–4 use only nesting there and absence of a
separating query among colors **represented in R**. They
do not require the fixed initial order on every move.

## 6. A second decision theorem without nesting

Here is a different effective hypothesis. **No condition on the
supports or on the menus is needed.** For each original tuple,
form its following auxiliary tuple over b.

* Inside, use the dark tuple.
* Before, replace g by `λk.k b` instead of `λk.b`.

Call this looking through g. It is a test on a tuple of
representatives, never a proposed change to the requested
answer. Require that no two of the auxiliary tuples are
separated by a binary query. This can be tested with the
same procedure as in section 1. It suffices, for example,
that they all be below one common inside tuple. Any
separation using some dark tuples would persist at these
auxiliary tuples. Indeed `λk.b` is least and application
preserves the inside order. A ground hole selected by a
term over b remains that hole, as seen by giving it p
and all other holes b. This also rules out a separation
between the dark and auxiliary tuples of the same color.

Use sections 2–5 with one extra permission. Before constructing
the blocks, a guess may weaken some projections on Q to
misses. Check the replacement projections on the **weakened**
Q, keeping the colors and their actual globals. The smaller
list uses these same weakened Q entries. This is sound even
if an original projection was needed by a particular old
solution. At a weakened coordinate every actual replacement
is above the miss. At an unweakened one it must still give
the prescribed projection on the weakened assignments.
Restoring the erased projections in the assignments can
only improve these values.

**Why weakening suffices.** Construct T on R from M as before.
Follow one original q down T using its old entries. If it
first misses at a nonempty node with prefix σ, we claim M hits
on q with only σ supplied and **all** other locals missed.

Supply the actual globals of q and σ in M. Normalize with the
remaining locals free. If q is inside, its head is p or a
remaining local, since b would fail. If q is before, the
ground result has one of these forms.

```text
a remaining local applied to its children
g (λu.u)
g (λu.x N₁ ... Nᵣ)        x a remaining local.
```

Indeed b as the answer, or b or a further g at the head
under g, could not give success after assigning the locals.
The only newly bound name in this inspection is u. In either
level, whenever there is a local root in this description,
looking through g gives that local as the open ground root.
In the last displayed case it substitutes b for u in the
arguments but leaves x at the head.

On a return reaching σ, its dark open root is precisely
the current node of T. Two different local roots would
separate the corresponding tuples, by the two-hole test
of section 2. So a local root on q would have to be the
very local where q misses. That would fail, even under g.
The remaining possibility is the unconditional hit p or
`g (λu.u)`. This proves the claim.

Whenever q first misses, retain just its projections in σ.
If it never misses, keep it unchanged. M still solves every
row. Stops on T are unchanged, since all weakened entries
are outside the prefix to the first miss.

In section 4, consider a row still projecting at x after
weakening. While it follows the prefix tree of starts
labelled x it cannot encounter a miss. Otherwise it
would reach its first miss at a proper ancestor of such
a start. The weakening would retain x only if it occurred
already before the miss. That is impossible since T does
not repeat a label on a path. This proves exactly the guard
property previously obtained from nesting. Within a block,
the first miss still marks the next start. The rest of
section 4 applies without change.

Consequently the finite decision of section 5 works with
the same B and K. Drop all support checks, keep all ordinary
moves and allow the finite choices of weakening only on
large lists. The head count in the completeness proof does
not increase. This theorem applies to arbitrarily many
fixed requests even when a continuation can be tested
in several ways. It does not assume a fixed conjunction
of inside tests.

## 7. Three inputs and arbitrarily many necessary rows for one rule

The following is a limit on **keeping the original projections**
in section 5. It also tests the extra permission in section 6.
All three input tuples and the types are fixed as k varies.

Let `S = o → o`, `D = S → o`, `A = D → o` and
`X : A → A → S → o → o`. These have orders 2,3,4,5.
Use I for identity, `K z = λw.z` and `Z = K b`. Set

```text
W d = d (K (d I))     E d = d I     O d = d Z.
```

Call the four globals l,r,h,a. All three rows below ask for
`g I` before.

| Color | l | r | h | a |
|---|---|---|---|---|
| t | W | W | I | g I |
| u | E | O | K (g I) | b |
| v | O | E | K (g I) | b |

These are simultaneous ground tests in the [J product](../../../research/fixed_target/child.md#many-tests-one-equation).
Inside W and E coincide. An argument d in the inside
language reduces to `λs.sᵐ w` with w either p or b after
erasing g. Both answers are w. Also O is below E. The
auxiliary tuples of section 6 coincide with the dark
ones here, with that of t above those of u and v.
In particular even a partial query cannot separate
any two of the three on their common domain.

### Reachable cuts

For k ≥ 2 take a chain of k calls alternating l and r,
starting with l. Under the ith callback bind xᵢ : S.
End the chain with

```text
h (x₁ (x₂ (... (xₖ a) ...))).
```

At the bottom take the original t row with all xᵢ identity,
u with identities just at odd positions, v just at even
positions, and Z at the other positions on u and v. In
addition take k returns of t.

```text
Rᵢ : I before i, K p at i, Z after i.
```

These lists are reached by ordinary moves. At W the
original continues with I and asks also for a fresh return
at K p. That return with the old source erased forces
transmission of the supplied ground value. More precisely,
on a before argument d it forces `λw.d (K w)` to be
identity by testing w at the fresh p. Thus `d (K (d I))`
gives d I. On an older return the one continuation at Z
suffices by inside monotonicity. At E and O simply use
the displayed inputs. Induction gives the lists above.
The end of the chain solves each list. These are possible
cuts, not forced cuts. In fact `λl r h a.h a` solves the
initial tests.

### What cannot be compressed

Keep all original rows with their projections. A proposed
compression may replace the k returns by a list of returns
on t. Associate each Rᵢ to a new row. Give each old xⱼ one
common replacement as in section 5, allowing even the dark
globals in these replacements. Require every replacement
to preserve the original projections and to be at least
the advertised entry of its column on each associated Rᵢ.
Require also a common solution N of the compressed list.

**Claim.** At least k new returns are necessary, even if N
can be chosen anew. This concerns the indicated certificates.
It does not constrain other changes to a solution.

At t, normalize each replacement for xⱼ with the locals
and its ground input free. It must be a word of unary locals
ending at that ground input. Moreover it uses **only indices
of the parity of j**. For odd j it gives identity on u,
so it must give identity with the same old assignments
and t's stronger dark globals. For even j use v. Testing
the input at p suffices. A word using an opposite index
would give b, as would a word ending at b. This proves
the assertion even for a replacement with many uses of
its globals.

With t's dark globals, normalize N leaving the x free.
It is a word in the x ending at b. For each Rᵢ, its
associated row must have a first hit in this word, with
only identity entries earlier. At this first hit the
replacement word for that letter must return p on Rᵢ.
It must contain i, so the letter has the parity of i.

Suppose the same new row serves Rᵢ and Rₗ with i < l.
Its first hit letter must match each index in parity, so i and
l have the same parity and l ≥ i+2. Its replacement word
contains both i and l. Compare its position to the first
hit position for Rᵢ₊₁. These positions differ by parity.

* If the shared hit comes first, its word must be at
  least identity on Rᵢ₊₁. But it contains l and cannot
  contain i+1, so gives a miss.
* If the hit for Rᵢ₊₁ comes first, its word must be at
  least identity on Rᵢ. It contains i+1 and cannot contain
  i, so gives a miss.

Thus no two returns share a row. The original k rows and
identity replacements show sharpness.

With section 6 the difficulty disappears. The h head gives
unconditional success on u and v, so all their local entries
can be weakened to misses. The chain from x₁ through xₖ gives
a replacement for x₁, abstracting the last input. On t it
gives identity on the original and constant p on every Rᵢ.
One return with a hit at x₁ and misses elsewhere suffices.

## 8. Why looking through g matters for weakening

Dark compatibility alone is not a reason to weaken at
a first miss. Here is a small mixed cut. Let x be unary
and y binary. Use a global

```text
a : (o → o) → (o → o → o) → o.
```

On a return set `a f k = f b`, x constant p, y constantly b.
On two before originals take these supplies.

```text
a f k = g (λu.k u b)       x = Z       y = first
a f k = g (λu.k b u)       x = Z       y = second
```

The common expression `a x y` works. Both dark originals
have a constantly b, so there is no separation. The return
has open root x, a miss on both originals. Weakening
everything on both originals would leave **no solution**.
A successful head would have to be a. Under the resulting g
the second argument k must pass both `k p b = p` and
`k b p = p`, with the locals missed. Another a gives a g
head and cannot return p there. With g erased inside, k is
one common projection or a miss, none of which works.
Looking through g gives `k b b`, which is separable from
`f b` using two different constant holes for f,k. Thus the
hypothesis of section 6 really tests information lost by
ordinary erasure. Section 5 alone needs no weakening here.

## 9. Checks, status and next question

Run [nested.py](nested.py) with Python 3.9.6 and no packages.

```sh
python3 -B experiments/closed_children_overnight/j_five/nested.py
```

* The first-order control uses two binary, two unary and
  one ground local. The tree has eleven nodes, with the
  second binary local used on both sides. Take the return
  stopping at each node, with all unrelated entries misses.
  Test pairs of projection-or-miss originals. The program
  checks 409 nested pairs without weakening and all 666
  pairs after retaining just the prefix to the first miss.
  Across the 11,825 reconstructions the same replacements
  pass the required projections and dominate the compressed
  entries. In 48 pairs a label starts two different blocks.
  These are tests of section 4. Arbitrary weakenings of
  arbitrary original demands are **not** licensed by this
  first-order calculation.
* For k = 2 through 8 the script checks the three typed
  tests of section 7, their products and the combined proxy.
  Separately it closes profiles of unary words on the k
  returns, restricted to one parity at a time or with both
  parities allowed. A subset recursion minimizes the number
  of distinct first advertised hit positions. At a position
  no pending row may miss. Discharge any nonempty subset
  on which the chosen word gives a hit. Other hits may
  wait because they also dominate identity. Arbitrary
  repetitions of the available profiles are allowed. This
  relaxed minimum is k in the first case and one in the
  second, agreeing with the constructions.
* Nine control evaluations check the example of section 8,
  including the failures after weakening and the separation
  after looking through g.

These are bounded checks, with no Lean or independent review
claim. The remaining problem includes cuts where different
return colors can be separated while a still active original
cannot participate in that separation. The next question
is whether the original can be protected while a partial
query chooses different replacement trees.
