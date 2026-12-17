# An exact count when the unary readings are fixed

**Draft ordinary theorem for review.** At `J = λg.g (λz.z)`,
five fixed tests admit successful terms with a cut at which
**k** old branching functions are required, for every k ≥ 1,
if two opposite orders of reading the unary variables stay fixed.
This holds even if one may compute arbitrary new first-order functions
at the cut and keep any number of unary functions. A single extra
unary test in each reading reduces the requirement to **one**.

More generally, in the family below the exact minimum is the size
of a smallest set meeting each of a list of finite sets. If one set
is empty the fixed shape is impossible. This result concerns
**factorization at a specified cut**. It gives neither a lower
bound on the least width of solutions to these inputs nor a negative
answer to the [simultaneous-return question](tokens.md).
[A separate count](return_count.md) gives the exact minimum
of local-return rows under the single-source rule at this cut.

## 1. The rows and the cut

Use the [two levels](rows.md#1-terms-and-levels) and αβη equality
with simultaneous capture-free substitution. The one atom o has
order one. Put `S = o → o`, `P = o → o → o`, `I = λz.z`,
`K a = λ_.a` and let L,R take the first and second arguments.
D always returns b at the indicated arity. Before, the required
answer is `g I`. Inside, the required answer is p. The witness
has no direct access to g or p.

Take q ≥ 1. The witness is a function with parameters

```text
Z : (P → S → o) → o
Y : P → (S → S → o) → o
E : S → S^q → o
b : o .
```

Here a power lists arguments. Their orders are 4,4,3,1.
The witness has order five. Use these assignments, with
`a_d = λz.d z b` and `r_d = λz.d b z`.

| Row | Z c | Y d c | E v f₁ … f_q | Goal |
|---|---|---|---|---|
| A | c L I | c I a_d | g (λz.f₁ (v z)) | g I |
| B | c R I | c r_d D | g (λz.f₁ z) | g I |
| V | c L D | c D a_d | v p | p |
| Tₜ, 1 ≤ t ≤ q | c D (K (c L I)) | c a_d D | fₜ p | p |

These are ordinary pure tests at J. For instance write an inside test
as `λb g.g (λp.body)`, with target `λb g.g I`, and a before test
as `λb g.body` with that same target. The argument works at the
level of the prepared rows. See [preparation](uniform.md#1-scope-and-the-spare)
for the spare and [the fixed-child reduction](../../../research/fixed_target/child.md)
for combining rows. The displayed successful witnesses are closed.
If further free names and atoms are permitted, specialize extra atoms
to o and extra names to constant functions ending in b. This preserves
conversion, the fixed readings and the arities of the stored functions.
All necessity arguments therefore still apply.

Choose k,m ≥ 1. Write k nested calls `Z (λxᵢ uᵢ.… )` in
increasing index order. At this **cut**, all the `xᵢ : P` and
`uᵢ : S` are in scope. Continue with m nested calls
`Y dⱼ (λhⱼ vⱼ.… )`, again in increasing order. End in

```text
E (v₁ ∘ … ∘ vₘ) w₁ … w_q .
```

A word wₜ is a composition of unary u and h names, read from
outermost to innermost. Repeats and omissions are allowed, with
every h required somewhere in **w₁**. The empty word is I.

Keep the words and this layout fixed. Pass information from
the cut to the `dⱼ : P` by a common finite list of expressions
of types `o^s → o`, for arbitrary s ≥ 0. Each such expression
uses the four parameters and the old x,u. The d's may be
arbitrary terms over these expressions, the four parameters and
**all earlier h,v**. Expand definitions without capture.
Use of an old name itself counts as the corresponding expression.
Charge one for each list member with s ≥ 2. There is no restriction
on internal types in the definitions, nor on duplication. The fixed
occurrences of the u's in the words are free of charge. Higher-order
storage across the cut is outside the question.

## 2. The formula

For each t where hⱼ occurs, let Pₜⱼ be the set of indices i for
which uᵢ occurs **before the first hⱼ** in wₜ. Put

```text
Cⱼ = intersection of Pₜⱼ over those t .
```

The least charge is the least size of a subset of {1,…,k}
meeting all Cⱼ. Allow infinity on both sides.

Here is the evaluation rule behind the formula. On Tₜ a call
`c D (K (c L I))` hits just when **both** `c L I` and
`c D (K p)` hit. Indeed, in the two-point order b < p
the functions are monotone. If `c L I` misses, the outer
call is `c D D`, which also misses. If it hits, substitute p.
Thus it suffices and is necessary to test all assignments at
the cut indexed by subsets M of {1,…,k}.

```text
Tₜ(M)      (xᵢ,uᵢ) = (L,I)     for i in M
                       (D,K p)   otherwise .
```

This is a product of ordinary positive tests. It does not assert
that a [single-source search](tokens.md) has to keep all those
rows explicitly.

For sufficiency store the xᵢ indexed by a meeting set. For each j
take dⱼ to be such an xᵢ with i in Cⱼ. This succeeds on A,B,V.
On Tₜ(M) a tested hⱼ either acts as I, or has an earlier
`uᵢ = K p` in the same word. The word therefore returns p.

## 3. What the reader must return

For the converse, assume success. On A,B replace g by the
constant with value b **when examining the stored expressions
and the d's**, retaining the outer g in the final E.
Call these assignments A⁰,B⁰. For each row, evaluate the
earlier pairs h,v in order from the d's already supplied.
There is no dependency on a later d. A first-order result after
specializing the context normalizes to a projection or a constant
b or p. Before erasure a before constant may contain g. Such a
constant cannot equal the fresh bound variable of the final g.
The final g has to pass that variable through the whole composition.
Thus at A⁰ every dⱼ is L by the v word, and at B⁰ every dⱼ
is R by w₁.

We need two other facts. In particular, a constant p must not
allow the reader to stop before a required test.

**V.** Each dⱼ on V can only be L or constant b. To see this
interpret the terms in a flat ordered set with b least, p and
two distinct fresh hole values maximal, and all monotone functions
at arrows with pointwise order. Compare the contexts on A⁰ and V
by a common upper bound.

* Use Z and Y from A⁰, since replacing the I in each by D
  gives the V version. Use E from V since the A⁰ version is
  constantly b.
* Each old x is L in both and the upper unary is I. Any
  expression evaluated from these data has a common upper
  value by monotonicity.
* Induct on j. For earlier h,v use I as upper bound for each,
  since on V they are D and either I or D by induction, and
  on A⁰ they are both I. Thus dⱼ has a common upper value.
  On the two distinct holes A⁰ returns the first, which is
  maximal. The V result can only be that hole or b.

Now V has to pass through every v, so every dⱼ there is L.

**T.** On each Tₜ(M), dⱼ is L or constant b. Use the following
relation on triples in order A⁰,Tₜ(M),V.

> If all three ground results differ from b, they coincide.

Lift a relation to an arrow by requiring related outputs on all
related argument tuples. Terms preserve such relations whenever
their variables are related, by induction on variables, application
and abstraction. Here the parameters and local data are related.

* In Z, compare the three **outer** calls to c. For the binary
  argument T has D. For the unary argument V has D. The
  nested call in T can therefore give any ground value.
* For Y the h argument has D on V and the v argument has D
  on T, independently of d. This also handles all earlier h,v
  as separate inputs to later d's.
* E has b on A⁰. Each x is everywhere L or has D at T.
  Each u has D at V.

Test dⱼ on the same two distinct holes in every component.
Its results on A⁰ and V are the first hole. Its result on T
is therefore that hole or b. This proves the assertion. In
particular, with M = Pₜⱼ every u before hⱼ passes. Every
earlier h either passes or fails, and failure would lose the row.
It follows that **dⱼ must be L at Tₜ(Pₜⱼ)** whenever hⱼ occurs.

## 4. Why computed functions do not save space

For any finite nonempty list of T tests use the ground relation
on A⁰,B⁰,V and this list, again lifted at arrows.

> If every component differs from b, the first two agree.

All four parameters and all earlier h,v preserve it. The same
constant misses as above suffice. All the old u's also preserve
it. An old xᵢ preserves it if some T test in the list has
i outside M, since then xᵢ is D in that component. In
particular, **if the intersection of the listed M's is empty,
every stored expression preserves the relation.**

For j use the list of Tₜ(Pₜⱼ) from section 3. On common
distinct holes, dⱼ violates this relation. Hence some stored
expression must violate it. Assign j to one such expression F.
This argument includes uses of earlier h,v without any assumption
on the d's defining them.

Write s for the arity of F. A constant b in any component would
make F preserve the relation, so there is none. In particular
A⁰,B⁰ are projections, hence s ≥ 1. Apply the triple relation
of section 3 to F on s common, pairwise distinct holes different
from b,p. Its results on V and on **all** listed T tests must
be the projection chosen on A⁰. This argument uses only the
unrestricted old context, where the triple relation holds.
If B⁰ also chose this projection, F would preserve the relation
at every argument tuple. Therefore B⁰ chooses a different one
and s ≥ 2.

Combine the lists for **every j assigned to the same F**.
It still violates the relation, as seen on common distinct
holes. Hence some old index i belongs to every M on that
combined list. This i lies in Cⱼ for each such j. Pick one i
per used F. The result meets all the Cⱼ and its size is at most
the charge. This proves necessity and the formula.

## 5. Examples and scope

* With k = m and each word a permutation of the blocks `uᵢ hᵢ`,
  order indices by precedence in **every** word. The answer
  is the number of minimal indices in this partial order.
  Each minimal index is forced by a singleton C, and each
  index has a minimal predecessor, allowing itself.
* With q = 2 take the increasing and decreasing orders. Then
  Cⱼ = {j} for all j. For example the words `u₁ h₁ u₂ h₂`
  and `u₂ h₂ u₁ h₁` require two branching functions. Choosing
  d₁ = d₂ = x₁ fails on the second word when M = {2}.
* **If the words may change**, prepend u₁ to every word and
  take every dⱼ = x₁. Now one choice suffices. Even the
  original five rows are independent of k,m. One block of
  each kind works on that input. Thus keeping the same
  positions can be arbitrarily costly even on a fixed input.
* Any nonempty finite list of subsets of {1,…,k} can be
  realized. For test t put the u's of its subset first, then
  hₜ, then the remaining u's and all other h's. For example
  the demands {1,2}, {2,3}, {1,3} require two functions, although
  every pair shares a choice. An empty demand rules out the
  fixed shape even with the full old context.

Run `python3 -B opposite_cut.py` here. The 609 typed rows use
long normalization, a finite observer and head reduction.
For increasing first order and all second orders through k = 6,
the 873 comparisons give counts 154,339,267,96,16,1 at costs
one through six. On all 512 lists of three subsets of three
indices the script compares the formula with direct raw choices
on the guard assignments. The counts at impossible, one, two
and three are 169,169,168,6. The argument for arbitrary stored
expressions is mathematical. The script does not enumerate them.
