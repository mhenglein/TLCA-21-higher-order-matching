# A quadratic minimum for simultaneous returns with two unary slots

**Ordinary proof for review at J.** For every n ≥ 3 there are
2n prepared requests with the following exact costs in the
[original single-source rules](tokens.md#2-a-smaller-kind-of-move).

| Peak over the derivation | Minimum |
|---|---|
| Local returns | **n²−n+1** |
| All rows, including the original sources still present | **n²+1** |

There is one before request. Every order-four parameter has the
same type, taking just **one callback with two unary slots**.
The unknown has order five. Its number of parameters grows with
n. The lower bound applies to every successful witness, even
when one may repeat, omit or rearrange parameters. It already
holds at the first use of the parameter supplying the before hit.

The result is quadratic in the **number of starting requests**.
The input table itself uses quadratic space in a direct listing.
This is neither a lower bound on running time nor an obstruction
to a computable bound depending on the input. These examples
fall under [a sufficient decision test](probes.md). Compare
[seven rows with growing callback arity](sharp.md).

## 1. The family

Use [the conventions and three-row example](joint.md#4-three-starting-requests).
In particular use one atom o of order one, arrows of order
`max(1+domain order, range order)`, αβη equality, long forms
and simultaneous capture-free substitution. Write

```text
S = o → o               C = S → S → o              Y = C → o
I = λx.x                Z = λx.b                   H = λx.p
K a = λx.a              J = λg.g I                 X : Yⁿ → C → o
D c = c I I             A c = c H Z                L c = c (λx.c Z (K x)) I .
```

The orders of S,C,Y,J,X are 2,3,4,4,5. Let n ≥ 1.
Choose m distinct nonempty subsets B of {1,...,n} covering
that set. Let M be the number of incidences (B,i) with i in B.
Write the parameters of X as y₁,...,yₙ,e. Use n+m+1 requests.

| Request | Supply at yⱼ | Supply at e on u,v |
|---|---|---|
| q, before | D | `g (λx.u (v x))` |
| tᵢ, inside | A for j=i, D elsewhere | `u (v b)` |
| s_B, inside | L for j in B, D elsewhere | `v (u p)` |

The spare b and inside pin p are ground. The requested results
are `g I` before and p inside. The [product at J](../../../research/fixed_target/child.md#many-tests-one-equation)
places each inside trial under `g (λp. ...)` and removes b.
Thus these are pure inputs with a single repeated unknown.
We count at the prepared requests and their descendants, as
in [the earlier measure](sharp.md#1-the-input-and-the-measure).
We do not minimize over different presentations of the input.

One elementary fact about L will be used throughout. For
**every** inside callback c,

```text
L c hits    iff    c I I hits and c Z H hits.
```

Indeed its normal form is a word in the two unary names u,v
ending in b or p. An empty word needs endpoint p. For a word
starting with u, the restart always gives b. For a word starting
with v the restart is identity and the endpoint must be p.
This proves the equivalence. In particular L ≤ D on these
inputs, and `c Z I` hitting is sufficient by itself. For the
latter statement a u anywhere in the word would preclude a hit.

The erased inside tuples are all distinct even by inside
observations. At yᵢ use `λu v.u p` to separate D from the
erasure of A or L. To distinguish a t from an s, use e at
`H,Z`. The erased t gives p and the erased s gives b.
Each original tuple has just one possible global source,
namely e on q and on s_B, and yᵢ on tᵢ. Neither duplicates
nor an alternative source choice can remove any initial row.

## 2. Witness and forced prefix

Use the following long body, with the two compositions
expanded into unary abstractions.

```text
λy₁ ... yₙ e.
  y₁ (λu₁ v₁. ... yₙ (λuₙ vₙ.
    e (λz.u₁ (... (uₙ z) ...)) (λz.v₁ (... (vₙ z) ...))) ...)
```

On q all slots are identity. On tᵢ the pair H,Z at i makes
the first composition return p. On s_B, expand the equivalence
for L from outside in. Test I,I or Z,H independently at
each j in B and I,I elsewhere. If none change then e hits.
Otherwise the second composition returns p regardless of the
first one. This proves success.

Now take **any** solution. In long form the path to the first e
has only applications of the yⱼ, with **no intervening use of
a bound unary**. Here and below the path enters the body of
the sole callback. To see this, consider the first other head.
The spare b fails on q. If the head is a first slot of a yᵢ,
choose B containing i. Test Z,H for this occurrence and I,I
everywhere else on s_B. All these tests must work by the
equivalence for L. But this head gives b. If it is a second
slot, on tᵢ this head gives b. These are all alternatives to e.
The argument works after [closing extra names](rows.md#1-terms-and-levels).
In the original derivation a head with a constant miss cannot
serve q either.

Each i must occur in this prefix. Otherwise take q,tᵢ,s_B with
i in B. On s_B improve all other yⱼ to D, using L ≤ D.
Now every prefix call uses D on the three requests. Substitute
identities at its binders and drop the call. Replace inactive
yⱼ even in the arguments of e by their common dark implementation
D. This gives a term starting at e in the impossible
[three-request situation](joint.md#4-three-starting-requests).
All uses inside the arguments, including arbitrary further
calls to yᵢ or e, were allowed in that proof.

There is also a version for the first-order operations of
[joint.md](joint.md#1-exact-question). At least n ordinary
higher calls must precede e even there. For each i use the
same three requests and improvement. In a representation
with no ordinary yᵢ on the before path, all ordinary prefix
calls become D and may be dropped as above. First-order
operations remain first-order operations. In their definitions
inactive parameters can be specialized to D, and the removed
unary binders to I. The operations still pass their chosen
holes on the dark before assignment. Even calls hidden in
them are allowed in the three-request obstruction. This proves
the claim. For the rest of this note we use **only the original
rules**.

## 3. What reaches e

Follow the forced prefix in a successful single-source
derivation. Each local return born on the way survives to e.
Indeed it has only dark globals, so it must send a continuation
to the sole child, keeping its mark. There is no intervening
use of a local head. The original q and each original s_B
survive for the same reason, since their y entries are dark.
Different old marks stay distinct, and a new one marks a
different column. One may keep all columns of the actual
syntax when following these rows. Even if equal columns
are identified, a column carrying a particular row's unique
hit cannot coincide with a different column on that row.

**At least one local return from every tᵢ.** Suppose none is
sent. The original request must continue all the way. Indeed
no y here can hit on a constant b callback, so the empty
move is insufficient. At e improve all older slots on this
original tᵢ from misses or identities to identity. The
application at e still succeeds. Also take q and an s_B
with i in B. On both we can use identities throughout,
directly from the successful syntax by the L equivalence.
Improve the other yⱼ on s_B to D. Substituting away these
older slots now contradicts the three-request result exactly
as in section 2. This proves the contribution of n.

**At least one return of s_B at a yᵢ for every incidence.**
Fix i in B. Suppose the original s_B never sent a fresh
test at any occurrence of yᵢ in the prefix. At every such
occurrence its sole continuation must assign Z to the
**first** slot. Otherwise `λu v.u p` would pass that
continuation but fail L. Sufficiency quantifies over all
denotable arguments, so this is impossible.

At e take the following assignments for the older slots.
They make the same written e application succeed.

| Request | Each pair from a yᵢ | Each other pair |
|---|---|---|
| q | I,I | I,I |
| tᵢ | H,Z | I,I |
| s_B | Z,I | I,I |

The first two follow directly from the term evaluated on
the original requests. In particular it does not matter how
a move handled tᵢ. The third follows by improving the actual
original continuation entries of s_B. Improve its other
yⱼ to D as well.

The contradiction of [section 4 of the three-request proof](joint.md#4-three-starting-requests)
still applies. Here are the details for the extra parameters.
Darken q except at the leading e. Its two arguments U,V
must give I on the dark assignment because their composition
has to transmit x. For the two older slots of yᵢ the triples
are `(I,H,Z)` and `(I,Z,I)`. The rest are `(I,I,I)`.
All satisfy the relation excluding a simultaneous hit.
For the upper input used in that proof set all older slots
to I. This dominates the s_B entries, and erasing p still
dominates the dark before tuple. Thus neither U nor V can
be H on s_B. Both must give I there for `V (U p)` to hit.
The relation now forbids H on tᵢ for either one. This is
inconsistent with `U (V b)` hitting.

This proves the M further returns. Different i in a given
B require marks born at different calls, and the different
erased tuples distinguish different starting rows. In total
at e we have at least **n+M local returns** and **n+M+m+1
rows**. Nothing here assumes a particular number of uses of
a yᵢ or a particular choice of moves on later copies.

## 4. Moves attaining both bounds

Assume **n ≥ m+1**. Since the sets cover, M ≥ n.
Use the witness of section 2. For each j in prefix order use
the following sufficient moves at yⱼ.

* At D take the single continuation I,I. This also applies
  on local returns of a tᵢ with i < j.
* At A on tⱼ stop the global source and take the fresh
  test H,Z. It suffices by definition of A. With the old
  source erased, the first composition still reaches H.
* For an original s_B at L use the continuation I,I and
  one fresh test Z,H. This is the equivalence of section 1.
* For a local return of that s_B at a later L take **just
  the continuation Z,I**. This suffices by section 1.
  The earlier H in the second composition remains available.

In particular no return has to create another at a later
prefix call. At e there are exactly the counts in section 3.
A tᵢ return has just its own H in the first composition,
and an s_B return has just its own H in the second. After
erasure, the other older slots and the e at these inputs
are exactly those specified by the moves and the erased
globals.

Write U,V for the arguments at e. Here are all its tests.

| Request at e | On U | On V |
|---|---|---|
| q | fresh p | fresh p |
| original s_B | fresh p | fresh p |
| return of tᵢ | continue at b | none |
| return of s_B | none | continue at b |

The two tests on q force the two unary functions to transmit
their input before. After shifting, only their ground argument
can supply p. A unary before expression over b,g that passes
this test must be identity, by its long form. On the original
s_B each function sends p to p, which suffices for the
composition on p. Both pass even with the original source
erased, since the older slots on those rows are all identities.
On either type of local return, the outside function of the
composition gives p already on b. Its other input can only
improve. These tests therefore work on arbitrary denotable
arguments and are met by the given compositions.

Before any further identification, the two children have
n+m+1 and M+m+1 local rows, respectively. Neither exceeds
n+M. Only unary heads and the final ground input remain.
They stop a hit or pass identity to the sole child. They
cannot increase the number of rows. This proves both
minima, including the inside-only parts. The lower bounds
of section 3 hold even when n < m+1.

## 5. Two choices of the sets

For one set containing everything, n ≥ 2, this gives
**2n** returns and **2n+2** total rows from n+2 requests.
For n ≥ 3 take m=n−1 and

```text
Bⱼ = {1,...,n} minus {j},          j=1,...,n−1.
```

Now M=(n−1)². This gives the claimed quadratic formulas.
For n=3 the two sets are {2,3} and {1,3}. At e, three
returns from t and four from s are present, plus the two
original s requests and q. In the attaining moves U gets
six rows and V gets seven.

This family has a bound because of the indicated choices
on *later* calls. The general question is how to control
further tests when an earlier return needs another order
of the remaining unary slots. The argument here does not
impose these choices on arbitrary inputs.

## 6. Reproducible checks

From the repository root with Python 3.9.6 use

```sh
python3 -B experiments/closed_children_overnight/j_five/joint.py
python3 -B experiments/closed_children_overnight/j_five/incidence.py
```

[The incidence checks](incidence.py) test the L equivalence
on all ten callbacks. The sufficient single continuations
on their own are precisely Z,I and Z,Z. The program follows
the moves, preserving the old assignments and erasing a
source when specified. It checks each child composition and
counts after identification. For the second family at
n=3,4,5,6 the peaks (local, total) are (7,10), (13,17),
(21,26), (31,37).

In both families 512 typed requests are checked in a
normalizer and a separate evaluator, and 27 products by
normalization. Controls reverse the calls, duplicate a call
or drop one. Dropping i fails precisely tᵢ in this construction.
The proof for arbitrary solutions uses the relation in
[joint.md](joint.md#3-a-relation-excluding-every-first-order-split),
not bounded enumeration. These results await independent
review. There is no Lean verification of the minimum.
