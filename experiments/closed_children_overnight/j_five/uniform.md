# One repeated call and a final binary tree

**Later draft result.** [Section 23.3](order-five-j.pdf#page=99) uses
the proposed list decision to make the search below effective. It also
gives a family needing exactly 2 · m! calls for m ≥ 2 and the
[sharp maximum](order-five-j.pdf#page=201) for supplies that ignore
every right argument. See the [four-call example](remaining_review.md#four-calls-for-two-slots)
and [cost by list size](remaining_review.md#exact-cost-when-every-right-argument-is-ignored).
The [later two-slot proof](both_review.md#seven-are-necessary-and-sufficient)
gives an exact maximum of seven over these lists. Six are sharp
without literal initial projections. The exact maximum is four
for observers applied only to I.
The earlier argument and logarithmic
example below explain what a uniform length bound would imply.

**Draft equivalence for review.** The simultaneous-return question
at `J = λg.g (λx.x)`, with order-five unknowns, reduces to the
following problem. Use one atom o and set

```text
P = o → o → o       Cₘ = Pᵐ → o       Uₘ = Cₘ → o .
```

Here m ≥ 1, and a power on a type denotes a list of arguments.
We have a finite list of supplies for **one** variable Y of type
Uₘ. Each supply uses only b and g and sends a callback constant
at z to z. We seek a single natural number d and a single binary
tree T. On every supply we require

```text
Y (λf₁. Y (λf₂. ... Y (λf_d. T) ... ))   =   g (λx.x) .
```

Each fᵢ is a block of m binary functions. Each internal node of T
selects one such function and gives it the left and right subtrees.
Every leaf is b. No variable need be queried twice along any path
of T. In particular d calls in the written prefix suffice even
if the original uses of a parameter branch, duplicate or nest.

A computable bound on the **least** feasible d as a function
of m alone would give the requested computable bound on
simultaneous local returns. Conversely a sufficient computable
bound on returns would give such a function. Section 6 gives
an unbounded family of exact least d and a limit on testing for
stabilization. The general bound remains open in this note.

The argument uses [two levels and finite preparation](rows.md),
[exchanging a local test and a call](segments.md#3-sort-a-path-between-exceptional-nodes),
[single-source moves](tokens.md) and the
[obstruction for a list of rows](cuts.md#2-a-finite-obstruction).
No part of this reduction is claimed as a Lean theorem.

## 1. Scope and the spare

Use the [repository conventions](../../../research/problem.md).
Order starts at one and arrow order is `max(1+domain order, range order)`.
Use αβη conversion, long forms and simultaneous capture-free
substitution. The orders of P, Cₘ, Uₘ, `Uₘ → o → o` and J are
2, 3, 4, 5 and 4 respectively. Write `I = λx.x` at `o → o`,
`b : o` and `g : (o → o) → o`.

[Preparation](rows.md#3-removing-nesting-from-the-input) gives a
finite disjunction of finite families of independent lists, one
per unknown. This handles repeated and nested occurrences. Fix
one list. We seek one ground body M over leading parameters
y₁,…,yₙ of order at most four and the spare b. No g or pin p
is available in M. A before request gives supplies over b,g
and asks for g I. An inside request gives supplies over b,p,
after erasing g, and asks for p. Turn every **initial** inside
request into a before one by substituting g I for p. Indeed the
old ground normal form was b or p. This proves equivalence on
each M. Internal shifts during a call still require inside tests.

For unrestricted witnesses the [closing argument](rows.md#1-terms-and-levels)
maps additional atoms to o and additional names to functions
ending in b. For a closed pure witness also check inhabitation
of **the original unknown type**, even for an empty list. Given a
pure inhabitant, its long body in the original leading context
can replace b everywhere in the reconstructed M. This preserves
all hits by monotonicity since b is least. Rename under every
binder. If there is no such inhabitant there is no pure solution.
With a spare an empty list is trivial. Without parameters a
nonempty list cannot hit.

Use the [denotable comparisons](rows.md#1-terms-and-levels).
At a given level we compare by hits, also on all later levels,
on every denotable argument tuple. These comparisons respect
substitution under binders. At an arity s first-order type
`Bₛ = oˢ → o` a value is a projection or a constant miss or
hit. Write L and R for the binary projections, `K₂(t) = λl r.t`
and `D = K₂(b)`. On shifting inside, projections stay and
the two before constants become misses.

## 2. A common type for all the parameters

**Digits.** Use a(s) digits for the integers 0,…,s−1, where
a(s) is the least nonnegative a with 2ᵃ ≥ s. For a slot of
type Bₛ use `e(s) = max(1,a(s))` binary functions. Encode f
in digit position j by

```text
λl r. f v₀ … v_{s−1}       vᵢ = l or r according to digit j of i .
```

Use most significant digit first. For s = 0 use `λl r.f`.
Decode by abstracting s ground arguments xᵢ and using the
binary functions in order as the levels of a complete tree.
Leaf i is xᵢ for i < s and b otherwise. In particular at s = 0
the decoder applies one binary function to b,b.

Decoding after encoding is the identity in both denotable
comparisons. A projection follows its digits. A constant returns
its value already at the first query. The same proof works after
a shift. This is a semantic statement. For a free ternary f the
decoded body starts with f applied to subtrees involving f,
whereas the η-long identity use simply gives f its three
arguments. The open expressions need not be convertible.

**Packing.** Decompose each leading type as

```text
yᵢ : Cᵢ₁ → ... → Cᵢₖᵢ → o
Cᵢⱼ = B_{s₁} → ... → B_{sₕ} → o .
```

The s list can differ at every (i,j). Both kᵢ and h may be
zero. Set tᵢ = a(kᵢ), and let uᵢ be the maximum over these
callbacks j of the sum of e(s) for their slots. Take an empty
maximum or sum as zero. Use

```text
w = max({n} ∪ {tᵢ + uᵢ | 1 ≤ i ≤ n})         m = 1 + w .
```

A message to c of type Cₘ starts with a binary mode, then has
w binary fields. Pad every message on the right with D. Write
`tagᵢ(j)` for the tᵢ bits of j−1 as L,R. Form the following
single supply from the tuple y, with c bound once.

```text
Aᵢⱼ(c) = λf₁ … fₕ. c R tagᵢ(j) enc(f₁) … enc(fₕ) padding
Vᵢ(c)  = yᵢ Aᵢ₁(c) … Aᵢₖᵢ(c)
G(y)   = λc. c L K₂(V₁(c)) … K₂(Vₙ(c)) padding .
```

All lists in applications are spliced in order. The supply is
productive in the precise sense `G(y) (λf₁ … fₘ.z) = z` for
any z independent of those fresh variables. This also holds
after erasing g.

**Recovery.** For Y of type Uₘ recover yᵢ by the term

```text
Dᵢ(Y) = λv₁ … vₖᵢ. Y (λd z₁ … z_w. d (zᵢ b b) dispatch) .
```

The second arm dispatch is the tree on the first tᵢ fields
selecting by tag, with b in unused leaves. Leaf j−1 calls vⱼ
on the respective decoded slots starting just after those
tag fields. For kᵢ = 0 the entire arm is b.

Substitute G(y). At mode L the specified field returns Vᵢ.
At every call by yᵢ to Aᵢⱼ, mode R selects the dispatch arm
and its tag selects vⱼ. The digit calculation gives vⱼ its
original inputs up to the two-level comparisons, at every
later level too. Equivalently, the callback supplied to yᵢ
has the same value as vⱼ by extensionality. Thus Dᵢ(G(y))
and yᵢ agree. No bound on how yᵢ uses its arguments enters
this reasoning. There is no recursive definition of c.
Its two arms use only fields and the vⱼ.

Replace every yᵢ in M simultaneously by Dᵢ(Y). The resulting
body works on all G(y) by substitution. Conversely replace
Y in any successful body by G(y). This works even for a
body that builds unexpected messages, uses a field for
several purposes or duplicates Y. All binders in these
transformations are fresh. The construction concerns tests
at J. It gives no assertion about general type retractions.


## 3. A single prefix

Use Y,b as the only names. More generally allow as inputs
any before supplies Y productive on constant callbacks at
both levels. This condition on denotable values is decidable
by [finite tables](rows.md#2-computing-the-finite-data).
At ground type it suffices to check the two constants at
each level, including the supply shifted inside.

After long normalization the only ground forms are b, a
local binary application x A B and `Y (λf₁ … fₘ.N)`.
Define the depth to be the maximum number of Y heads on
one branch. Write `Yᵈ[T]` for the prefix in the introduction,
not for functional iteration at a single type.

**Lemma.** Every body of depth d agrees with a prefix of
length d at all these supplies. Extra ignored layers may
be inserted. This holds with older binary variables in
context, at all denotable assignments, at either level.

Prove by induction. An ignored layer acts as the identity
by productivity. A Y head uses the induction hypothesis on
its child under the new binders. At a binary node pad the
two children to the larger depth. Pull one layer of each
to the front by the identity

```text
x (Y (λf.A)) (Y (λh.B))    ≃    Y (λf.x A B[h:=f]) .
```

Here f,h are equally typed fresh blocks and neither occurs
free in the other child. If x projects, the same child is
taken. If x is constant, the new callback is constant at
its value. The same alternatives at later levels justify
the identity under enclosing calls. Iterate through the
paired layers. This is the two-child version of the
[local exchange](segments.md#3-sort-a-path-between-exceptional-nodes).
It uses one and the same Y in each copy.

When a path of T repeats a variable, the first use must
have projected to reach that point. Keep only the earlier
chosen arm at the repeat. This holds on every assignment,
so prune throughout by carrying earlier directions down
the path. The resulting T has depth at most md and at most
2^(md) leaves. For d = 0 it is just b.

To realize such a list as a pure one-atom input to matching,
use one unknown `Z : Uₘ → o → o`. On each supply Y use
`λb g. Z Y b` with its b,g bound, then use the
[temporary variable and product lemmas at J](../../../research/fixed_target/child.md#many-tests-one-equation).
The same Z can occur many times. A pure witness is
`λY b. Yᵈ[T]`. In the other direction any extra spare in an
open answer can be identified with the b argument for these
tests. Explicitly close extra names by a fresh spare first,
apply the product equivalence, then identify the two spares
in the successful conversions. A fresh rigid spare is
inert in the observer proof. This proves the same equivalence
for open and pure answers to the packed tests. The additional
ground argument matters. With m ≥ 1 the type `Uₘ → o` alone
has no closed pure inhabitant. Every ground head in a long
body would require at least one more ground subbody, with
only binary locals added.

## 4. A finite test at each height

One test enumerates the pruned trees. A second test puts
all nondeterminism into choosing moves on a finite forest.
It makes the quantifiers on the unbounded part explicit.

Take one root for each supply. Choose one marked level
between 1 and d per root. Use that supply just there and
its dark version (erase g to `λv.b`) elsewhere. On any
successful evaluation, tag g in the supplies by their
**written** level. Long normalization leaves exactly one
tag in the answer g I. Erase all other levels in this
conversion. This proves necessity even under duplication.
Restoration preserves hits. On a shift all levels are dark.

Use [single-source moves](tokens.md#2-a-smaller-kind-of-move).
Write a quiet block as an element of {D,L,R}ᵐ. Write H for
the constant at p and a return block for a quiet block
with one entry replaced by H. At each root proceed down
the levels in order.

* Before its mark choose a sufficient move of the dark Y
  with one quiet before continuation and a set of return
  tests. At the mark choose a sufficient move of the
  actual Y with just return tests.
* Inside choose a sufficient move of the shifted Y, with
  one quiet inside continuation and a set of return tests.

Sufficiency is the finite implication for **all denotable
callbacks** at the indicated level. If the callback hits
on the continuation when present, and hits inside on each
return block, the supplied call must hit. Each test gives
one child. Append its block. A continuation retains older
entries. A return goes inside and replaces any older H by
D. Thus an inside branch carries exactly one H. A node
requiring no tests ends successfully with no children.
The move theorem applies also to the decorated calls.
Before the mark only the remainder can supply g. At the
mark that remainder is dark, so there is no possible
quiet before hit. Inside only the old H can supply p.
As in [the marked search](segments.md#2-mark-one-syntactic-site-per-request)
the tests on erasure need the very same remaining body.

Pool the rows required **after d calls**. They are inside
words of length N = md. There is a suitable terminal T
exactly when the following finite condition holds.

> For every partial direction word σ in {*,L,R}ᴺ, take the
> rows agreeing exactly at every specified coordinate.
> If this group is nonempty, some * coordinate has no D
> anywhere in the group.

For necessity fix the specified projections in T. If any
row remains, b cannot answer it. Thus the first remaining
query must be safe for every row. For sufficiency start at
the empty specification. At a nonempty group use the promised
coordinate. Rows with H finish. Recurse on each direction
by fixing it there, using b on an empty group. This process
terminates since the number of stars decreases. It is the
[blocked-list criterion](cuts.md#2-a-finite-obstruction)
here with no extra columns or extra calls. Induction back
up the chosen moves proves sufficiency for the prefix.
Conversely a successful prefix gives the moves and a
common T as above. Choices may depend on the entire row
history. They cannot depend on the eventual σ.

In particular the remaining question is an existence
problem for forests of arbitrary common horizon with
fixed finite moves and a test on the union of their last
rows. Even the choice of moves after the marks matters.
Choosing them independently for each σ would interchange
two quantifiers.

## 5. The two bounds

If there is an effective sufficient d, search all heights
through it, or use d itself by padding. On success expand
Y, restore the original parameters, remove spares if
required and normalize. For the resulting long body of
height h in ground heads, let B ≥ 1 bound the number of
tests to **one** child from a single row of any original
move. This is computable from the finite menus. The
[single-source proof](tokens.md) applied to this very body
gives at most `(q+r) Bʰ` simultaneous rows at any one node
for q before and r inside initial requests. Their local
returns are a subset. For a bound over an entire cut one
may instead take B to bound the total number of tests
across all children. A local head contributes at most one
child row per input row. Take maxima or sums over the
finite preparation as needed. On a negative input use
zero. This procedure need not preserve the depth of the
compressed witness during expansion.

Conversely a computable sufficient return bound decides
solvability by [finite states](rows.md#5-what-bound-would-suffice),
adding the initial request count for continuing global
sources. For each m we can therefore compute a uniform
number D(m) as follows. List all productive before values
of Uₘ with representatives, including their shifts in
the equality test. Take every subset and use the single-Z
packing above. For each positive subset find its least d
by the finite height test, then take the maximum, including
zero. Equality of supplies on the tests suffices under all
uses of Y. This covers arbitrary prepared lists including
repetitions. It suffices even to decide the packed inputs.
Finiteness alone gives no stopping test for the positive
searches. The later draft uses [Theorem 23.1](order-five-j.pdf#page=87)
on the representatives first. This keeps rejected lists out of
the length search.


## 6. A family of exact least depths

For k ≥ 1 take k unary functions e₁,…,eₖ and k requests.
At request i let eⱼ be identity for j < i, constant at
g I for j = i, and constant at b for j > i. Use the
encoder of section 2. It has m = k+1 and the simple form

```text
F(c) = c L K₂(e₁(c R D ... D)) ... K₂(eₖ(c R D ... D)) .
```

Here F is the supply for Y. The least prefix length is
the least d with `2ᵈ ≥ k+1`.

**Lower bound.** Treat the eⱼ as free. With no earlier
variables the expanded normal form is a unary word in
the eⱼ ending at b. For any tree T its length is at
most `2ᵈ−1`. More generally supply every older binary
variable by L,R or a constant at a ground expression z.
The answer is a word of length at most `2ᵈ−1` ending at
b or at one of those z, counting z as an opaque endpoint.
All endpoints are independent of later binders.

At d = 0 follow T until b or the first constant. At the
next step write the remaining prefix as c, abstracting
its new block. By induction `c R D ... D` is a word of
length at most `2^(d−1)−1` with an old endpoint. The
outer application of c in F gives a word of at most
that length, possibly ending instead at one of the new
constants. Expanding that constant adds just one letter
and the first word. This gives the stated bound despite
copying c. A successful word needs all k letters. The
first index ≥ i on request i has to be i and must exist.

**Upper bound.** More generally realize any word of
length at most `2ᵈ−1` ending in an expression E over
older binary variables and b alone. For the empty word
use E and ignore all new layers. Otherwise split as
`u eⱼ v` with both parts of length at most `2^(d−1)−1`.
In the terminal tree test the first mode. Its L arm is
the recursive tree on the remaining blocks for u ending
in `zⱼ b b`, where zⱼ is the first block's field j. Its
R arm is the recursive tree for v ending in E. On the
outer call the mode selects L throughout the remaining
prefix. The endpoint calls eⱼ on the same callback with
mode R, which gives v ending in E. This is exactly the
specified word. In particular use `e₁ e₂ ... eₖ`. The
tree uses the same suffix blocks in its two arms.

For k = 3 the two modes d₁,d₂ and fields zᵢⱼ give

```text
d₁ (d₂ (z₂₁ b b) (z₁₂ b b)) (d₂ (z₂₃ b b) b) .
```

At the outer L the second call produces e₁ followed by
the first block's field 2. In that field the outer R
uses the second call to produce e₃ b. The complete
word is e₁(e₂(e₃ b)). One layer can only give one letter.

This shows `D(m) ≥ ceil(log₂ m)` for m ≥ 2. A single
list can give arbitrarily many consecutive negative
height tests followed by a positive one. This observation
concerns individual lists as m grows. It does not refute
a proposed stabilization theorem about the **entire**
family of positive subsets at a fixed m. The starting
unary example has lower order. Its encoded form has
exact order five and tests the cost of the normal form,
not a general lower bound on simultaneous returns.


## 7. Checks

Run from the repository root with Python 3.9.6.

```sh
python3 -B experiments/closed_children_overnight/j_five/uniform.py
```

The [program](uniform.py) checks 480 digit tests through arity
seven, and the failure of open convertibility at arity three.
It compares an original body, its one-parameter encoding
with a spare, and its four-layer prefix on 180 mixed inputs
(78 positive). Eight more cases test a live binder under g.
The k = 1,…,15 word controls compare open unary words after
expansion and run 359 row tests, plus 17 packed equations.
The rows use long normalization, a three-value observer and
head reduction. The terminal criterion agrees with closure of
truth vectors on 4,018 lists (2,835 positive). These checks
exercise the formulas. They do not construct the general
move menus or certify a bound.
