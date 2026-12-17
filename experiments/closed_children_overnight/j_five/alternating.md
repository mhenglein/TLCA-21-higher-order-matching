# Each step may need a fresh branching function

**Draft ordinary theorem for review.** Four fixed rows at
`J = λg.g (λz.z)` admit chains of any positive even length n.
In a successful chain with the displayed readings, **all n**
links need the newest binary function. This holds even if
all links can be changed together and all older variables
remain available. Any number of unary or ground expressions
computed from the newest function fail to replace it.

One moving binary function suffices. The result separates
the **number of changes** from the **number needed together**.
For a different example needing many functions at once with
fixed readings see [opposite orders](opposite_cut.md).
Neither example forces long chains in the original problem.

## 1. The chain

Use the [prepared rows](rows.md#1-terms-and-levels) with one
atom o of order one. An arrow takes the maximum of one plus
domain order and range order. Use αβη conversion and simultaneous
substitution avoiding capture. Set

```text
S = o → o          P = o → o → o       C = P → S → o
I = λz.z           K a = λ_.a          K₂ a = λ_ _.a .
```

Write L,R for the binary projections. Write D for constant b
and H for constant p at the appropriate arity. For a binary d
put `a_d = λz.d z b`. The parameters of the unknown are

```text
Z : C → o
Y₀,Y₁ : C → P → o
F : P → S → S → S → o
b : o .
```

Their orders are 4,4,4,3,1. The unknown has order five. Use
the following supplies. Goals are `g I` on A,B and p on U,V.
In a call to Yₜ, write E for U if t = 0 and V if t = 1.
Write G for the other inside row. In the table the E,G
convention applies **only** in the Y column.

| Row | Z c | Yₜ c d | F x u a e |
|---|---|---|---|
| A | c L I | c L a_d | g (λz.u (a (x z b))) |
| B | c R D | c (λl r.d b r) D | g (λz.x b z) |
| U | c D (K (c L I)) | if E use (1), if G use (2) | u (x (a p) b) |
| V | c L D | if E use (1), if G use (2) | x (e p) b |

```text
(1)  c D (K (d (c L I) b))
(2)  c (K₂ (c L a_d)) D .
```

As in [the cut example](opposite_cut.md#1-the-rows-and-the-cut),
there is no g or p available directly to the unknown. The rows
can be tested at J. The positive witnesses are closed, and extra
atoms and names in any open solution can be sent to o and
functions ending in b. All the necessities below apply to
unrestricted terms in the indicated positions.

Start with `Z (λx₀ u₀.… )`. For i = 0,…,n−1 continue with

```text
Y_{(i+1) mod 2} (λx_{i+1} u_{i+1}.… ) dᵢ .
```

Each link dᵢ may be **any term of type P** using the five
parameters and the x,u through index i. End with `F xₙ uₙ a e`
where a,e are compositions of the following unaries in order
from outermost to innermost.

```text
a   u_{n−2} u_{n−1}   u_{n−4} u_{n−3}   …   u₀ u₁
e   u_{n−1} uₙ       u_{n−3} u_{n−2}   …   u₁ u₂ .
```

There are no other changes to the chain. For example n = 2 uses
`a = u₀ ∘ u₁` and `e = u₁ ∘ u₂`. Empty compositions at n = 0
are I.

## 2. The positive direction

Use `dᵢ = xᵢ`. On A all x,u are L,I. On B all x,u are R,D.
Both before rows pass.

Let Eᵢ denote U at an even i and V at an odd i, and let Gᵢ
denote the other row. Put `Xᵢ(z) = xᵢ z b`. For the inside
suffix just after binding block i, the ground readings are
the following words applied to p.

```text
Eᵢ   uᵢ Xᵢ   followed by the pairs (uⱼ,u_{j+1}) for j=i−2,i−4,…
Gᵢ      Xᵢ   followed by the pairs (uⱼ,u_{j+1}) for j=i−1,i−3,…
```

Take only pairs starting at j ≥ 0. At n these are the
displayed readings. For i > 0 applying (1) to the first
word replaces `uᵢ Xᵢ` by `X_{i−1}`. Applying (2) to the
second word replaces `Xᵢ u_{i−1} uᵢ` by `u_{i−1} X_{i−1}`.
This is exactly the pair of words for i−1 with roles exchanged.
At zero Z passes both `u₀ X₀ p` and `X₀ p` on their respective
rows.

## 3. Three relations

Now assume success with arbitrary d's. When examining the links
erase g in A,B to constant b, giving A⁰,B⁰. The outer g in the
final F is retained for the goal. On A the fresh bound variable
has to pass through every unary. Thus on A⁰ every dᵢ is L and
every block is L,I. A constant before erasure could contain g
but could not supply this fresh variable. On B⁰ we have

* every u is D, and x₀ = R,
* for j ≥ 1, xⱼ is R if `d_{j−1} = R` and D otherwise,
* for n > 0, `d_{n−1} = R` by the final test.

Use relations at ground type and lift them at functions by
requiring related outputs on all related inputs. They are
preserved by terms with related assignments, by induction on
terms. In the first relation use the two-point order 0 < 1 and
monotone functions at arrows. Let b be 0 and p be 1. Normal
forms over b,p at ground type are exactly these alternatives.

**Disjointness on A⁰ and one inside row.** Two bits are related
unless both are 1. The globals preserve this relation. In
particular L pairs with L, I with I, and D pairs with anything.

* In Z the simple case uses L,D. For the nested case, a hit
  of `c_A L I` implies a miss of `c_T L I` on the inside row T.
  Hence `c_T D D` misses as well.
* Suppose `c_A L a_A` hits for a Y call, where a is `a_d`.
  The unaries a on the two rows are related. In (2) the
  inner call must miss, so the outer call misses. In (1),
  if `a_A = D` then the outer arguments are related whatever
  the inside unary. If `a_A` is constantly 1 then `a_T = D`.
  Otherwise `a_A = I`, so `a_T ≤ I` and `c_T L I` misses.
  In both latter cases the outer call has D,D and misses.
* F is constant b on A⁰.

In particular if each old x on T is L and each u is I or D,
then `dᵢ b b` on T must miss. Indeed on A⁰ use first hole 1,
second hole 0. The result there is 1. Thus `a_{dᵢ}` on T is
D or I.

**Agreement on A⁰,U,V.** If all three results differ from b
then all agree. **Agreement on A⁰,B⁰,U,V.** If all four differ
from b then the first two agree. Use arbitrary distinct fresh
hole names different from b,p when testing these two relations.
The globals preserve both. In the outer calls of Z and each Y
one inside row gives D for x and the other gives D for u.
F has b at A⁰. For the three-way relation a local column
everywhere L or everywhere I also preserves agreement. For the
four-way relation it suffices for each local column to have a D
somewhere. This last condition is relative to the rows of the relation.

## 4. Changing the tests one block at a time

For 0 ≤ r ≤ n consider this pair of histories S(r).

| Block j | On Eⱼ, (xⱼ,uⱼ) | On Gⱼ, (xⱼ,uⱼ) |
|---|---|---|
| j < r | D,H | L,D |
| j = r | L,I | L,D |
| j > r | L,I | L,I |

Say a history passes if after **each** block, substituting
the specified values up to that block, the remaining term
hits on the row. The remaining term still contains the actual
later calls. We will prove the following for every r.

1. Both histories pass.
2. For every i ≥ r with i < n, dᵢ on each history through i
   is L.
3. For every i < r, dᵢ is R on B⁰.

Here are the rules for passing to the next block. On Gⱼ a
hit of (2) requires `c L a_d` to hit. Otherwise the outer
call would be `c D D`, below the missed call. On Eⱼ a hit
of (1) always implies `c D H` hits. If `a_d = I` it also
implies `c L I` hits. If `a_d = D` then `c D D` hits, so
`c L D` hits. All comparisons use monotonicity on the two
points. For Z these rules give `c D H` and `c L I` on U,
and `c L D` on V.

**Start.** Begin with block zero as in S(0). At every later
block disjointness from section 3 allows only D or I as
`a_d` on each row. Use the rules to pass to x = L and
`u = a_d`. At the end U reads every u, and V reads every
u except u₀. There is no H. Thus every u with positive
index must be I on both rows. This gives S(0). A binary
normal form d with `a_d = I` must be L.

**Step from r to r+1.** Only the row Eᵣ changes. Keep Gᵣ
exactly as in S(r). On Eᵣ keep the earlier blocks and at
r take D,H by the outer-call rule. The three-way relation
still holds on all fields, since at this block the other
row has L,D. For dᵣ the other row gives L by induction
and A⁰ gives L. Applying three-way agreement to common
distinct holes shows that dᵣ on Eᵣ is L or D.

At j = r+1 on the changed row choose `xⱼ = L`,
`uⱼ = a_{dᵣ}`, using the rule for Gⱼ. The three-way
relation continues to hold since the unchanged row has
L,I. Continue this construction for **all j > r**.
At each step d on the unchanged row is L by induction,
so the same argument gives L or D on the changed row.
The rules allow `xⱼ = L` and `uⱼ = a_{d_{j−1}}`.
We have a passing pair, still without deciding between
D and I for these new unaries.

In the terminal reading on Eᵣ the unaries preceding uᵣ
have **exactly** the indices r+2,…,n, in some order.
The next unary after uᵣ is `u_{r+1}`. In U the initial
`xₙ` at its point of use is L, and in V it is also L.
There is no H before uᵣ. All the unaries of index ≥ r+2
must therefore be I. Consequently **every dᵢ with i > r**
is L on both histories. The only outstanding value on
Eᵣ is dᵣ.

Now suppose dᵣ is not R at B⁰. There must be a first
s > r with dₛ equal to R there, since the last link is R.
If r is last, the supposition is already impossible.
Through index s every old x has a D on one of the four rows.
Indeed indices through r have D on their E row, and indices
r+1 through s have D on B⁰ by minimality of s. Every u has D
on B⁰. Four-way agreement applied to dₛ on distinct common
holes now contradicts its L,R,L,L results. Thus **dᵣ is R
on B⁰**.

Apply four-way agreement once more, to dᵣ through index r.
On A⁰,B⁰ and Gᵣ its results are L,R,L. The value on Eᵣ
has to be D. This sets `u_{r+1} = D` on the changed row
and completes S(r+1). The argument includes r = 0 and
r = n−1, when one of the index ranges is empty.

## 5. The fresh function is necessary

At position i test dᵢ in S(i) through index i. Its answers on
A⁰,B⁰,U,V are L,R,L,L. Every earlier x and every u preserve
four-way agreement. So do the globals. The only possible
exception is xᵢ.

Even allow arbitrarily many extra expressions computed from
all this data **including xᵢ**, of ground type or unary type.
They preserve the three-way relation since the raw data on
A⁰,U,V do. They also preserve four-way agreement. Indeed
if any component is constantly b this is immediate.
Otherwise a ground expression is impossible since A⁰
has only b. A unary expression on each erased before row
has to be I. Applying it to a common fresh hole, three-way
agreement forces I at U and V too. The resulting tuple
preserves four-way agreement.

Thus no dᵢ expressible from those extra values and the data
other than xᵢ could give the four required answers.
This applies to **every** link in the very same successful
chain. The proof places no syntactic restrictions on other
links. In particular rewriting a link by changing its
neighbors as well cannot remove this need.

## 6. Checks and limit

Run `python3 -B alternating.py` here. There are 268 typed rows,
using long normalization, a finite observer and head reduction.
They include simultaneous edits. For example replacing each
dᵢ by `λl r.xᵢ l (x₀ l r)` still works at n = 4.
Using `λl r.xᵢ (uᵢ l) r` at every link loses both inside rows.
Among 861 sequences for n = 0,2,4 choosing independently
L,R,D or any available x at each link, a direct evaluation
finds only the newest-x sequence at each length. There are
1,050 disjointness comparisons on the relevant three-by-three
ordered tables and 156 checks of the terminal positions through
n = 24. These do not replace the induction for arbitrary d's.

The same four rows pass with n = 0. Even in the long witnesses
only the latest x has to be carried to the next link. Nothing
here proves a lower bound on simultaneous returns after changing
the witness. Bounding such changes by counting all essential
links in the given syntax would require a different argument.
