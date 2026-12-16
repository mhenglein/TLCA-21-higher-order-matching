# When a branching slot can be replaced by unary slots

**Result for review.** For one binary and one unary slot, one
formula works on **229 of the 285** productive dark tables.
Any list drawn from those tables has a computable sufficient
bound on simultaneous local returns at `J = λg. g (λx.x)`,
under the type hypotheses below. This extends the [208-table
bound](arms.md) and simplifies the formula.

There is also a converse **for this method of replacement**.
If a family includes the three simple supplies in section 4,
no family member outside the 229 can be added, even by changing
the formula or using arbitrarily many other operations with
unary and ground slots. This gives a maximal family under
inclusion. It does not bound the cardinality of a family
omitting those supplies. In particular it does not rule out a
decision procedure for every family. All three requests in
[the small obstruction](#6-three-requests) have a common
solution using the original call.

The proof works for any arity s ≥ 2 in place of binary.
The sufficient condition permits any number of additional
unary and ground slots. The converse here uses one additional
unary slot. These are ordinary arguments and [bounded
checks](anchor.py) on a draft branch. There is no Lean check
or independent review.

## 1. The test

Use [the two-level conventions](rows.md), αβη conversion, long
forms, simultaneous capture-free substitution and a single
atom o of order one. Order of an arrow is the maximum of one
plus domain order and range order. Write

```text
S = o → o                 P = oˢ → o
C = P → B₁ → ... → Bₖ → o     Bᵢ in {S, o}
Y = C → o                 I = λx:o.x .
```

The orders of S,P,C,Y,J are 2,2,3,4,4. We seek a body of an
unknown of order at most five. A prepared request tests this
body at one tuple of leading parameters. It asks for `g I`
before or p inside. The witness has the spare b and cannot name
g or p. A dark supply is written over b alone. Darken g to
`λh.b` and p to b. Compare by preservation of hits on all
denotable arguments, also after shifting a before value inside.

Fix a dark y of type Y. Write f for the slot of type P, H for
the remaining list of slots and πⱼ for projection j. A word W
is a list of distinct unary slots acting by composition with
the first outermost. Include the empty word. For fresh z₁,…,zₛ
and x write `f[j,x]` for f with x in position j and b elsewhere.
Compute

```text
P_W(z₁,...,zₛ) = y (λf H. W (f z₁ ... zₛ))
R_W(j)         = y (λf H. W (g (λx. f[j,x]))) .
```

Each P_W normalizes to b or one zⱼ. Call its direction absent
or j respectively. Write P₀ for the empty word probe. R_W(j)
is tested before. A hit implies that P_W has direction j, by
substituting `λv.v p` for g. For P_W one may just test each
position once with p there and b elsewhere.

Require both conditions for every W.

1. If P_W has a direction then P₀ has a direction.
2. If R_W(j) hits then P₀ has direction j.

The direction itself may vary on different requests.

**Bound.** On the prepared list allow arbitrary parameters of
orders at most three and order-four parameters whose callbacks
bind only unary and ground slots. For each other parameter use
a type Y as above and require this test on every one of its
dark supplies. Then there is a computable sufficient bound
on simultaneous local returns on the original list.

We use [the replacement lemma](arms.md#1-a-sufficient-condition-for-a-bound).
It suffices to give a single term dominating y on *every*
before and inside callback at each passing dark supply.
In this term the only access to y is via fixed leading symbols
of the unrestricted types above, implemented using y and b.
After tagging one source per request, the price argument leaves
at most the request count of the original restricted calls in
the whole extended answer. [Bounded promotion](promote.md) and
[the unary calculation](colours.md) handle these. Expanding a
successful answer and applying the [original rules](tokens.md)
to it computes a sufficient bound. On a negative decision use
zero. Use the [finite preparation](rows.md#3-removing-nesting-from-the-input)
for repeated and nested inputs. As in the replacement lemma
use b for open answers, and check inhabitation separately on
the original type for closed pure answers.

## 2. The term

Take P₀ as one additional symbol. The other, B, has this
implementation, with fresh binders everywhere.

```text
B(U₁,...,Uₛ,M) = y (λf H. M v₁ ... vₛ H)

vᵢ = λz. f (U₁ H) ... (Uᵢ₋₁ H) z (Uᵢ₊₁ H) ... (Uₛ H) .
```

Supply B with

```text
Uᵢ = λH. c πᵢ H
M  = λv₁ ... vₛ H. c (λz₁ ... zₛ. P₀ (v₁ z₁) ... (vₛ zₛ)) H .
```

Thus B binds only unary or ground variables in its arguments.
Its order is four. P₀ has order two. Empty lists mean ordinary
ground expressions. Neither definition of an added symbol
mentions c. Copying the argument c in the **use** of B is
allowed by the price argument.

After expansion the result is `y c′`. On an assignment f,H
at either level the callback c′ applies c with H unchanged and
one altered first slot f′. Write D for a constant miss and
Kₛ(a) for the s-ary constant at a.

* If P₀ has no direction, f′ = D.
* If P₀ has direction i, a constant f or f = πᵢ gives f′ = f.
  At f = πⱼ with j different from i we get
  `f′ = Kₛ(c πⱼ H)`.

The last line is the reason for calling c once more on the
**actual** projection. When this projection would have taken
the computation to a hit before reaching g, the constant
already supplies that hit. A constant cannot in general
return a variable bound later under g.


## 3. Why the term suffices

Use a long representative of c. With the slots still free
the ground tree has the following features.

* Before the first f, g or leaf, only unary slots can occur.
  This list can be reduced to first occurrences. An earlier
  constant stops, otherwise each repeated unary is identity.
* Inside, erase g. Reaching a ground slot ends a branch.
  Before, a ground slot in a quiet test is b. A quiet test
  uses just projections and misses.

**When P₀ is absent.** If the first branching head f is
reached after a unary word W in the open tree above g,
c cannot succeed at y. Inside, replace all children there
by p. This improves the callback to `λf H. W (f p ... p)`,
which misses by condition 1. A before success would also
give this inside success by first replacing g by `λv.p`
in the conversion. This leaves the path up to that f
unchanged. The same argument inside applies if there
is no g at all.

**Inside comparison.** For every c that succeeds inside,
c′ passes all its positive inside tests. With P₀ absent
the preceding observation shows that the erased tree
never needs f. With P₀ present the only possible change
on a positive test is to replace f by the constant at p.
This is an improvement inside. The same comparison holds
for the shift of a successful before callback. In the
absent case there is again no f above g. In the present
case the pointwise comparison needs only the particular
shifted bit to be positive. Thus `y c′` succeeds inside
whenever required.

**Before comparison.** Let `y c` hit before. Take a
[sufficient sparse move](sparse.md#2-the-finite-menu)
with shifted tests and one quiet continuing test δ met
by c. A continuation is necessary. Without one, erasing
g from c would preserve all the tests and leave no g.
The shifted tests have just been dealt with.

Run c on δ. If f is encountered before g, P₀ is present.
Any changed projection supplies the constant at `g I`.
The same unary prefix then gives that answer. If f is
never needed on the trace to the final bound x, changing
it has no effect.

It remains that c reaches g after the unary word W and
then uses f in producing x. In particular f projects to
some j on δ. The test callback

```text
λf H. W (g (λx. f[j,x]))
```

meets δ, since each letter in W passed. It has exactly
the same shifted table as c. Both erase to W applied to
b, even when a letter of W is used again under g. Thus
R_W(j) hits by the *same* sufficient move. Condition 2
gives P₀ direction j. Our term keeps precisely this
projection, even on shifting. This proves the remaining
before comparison, hence the bound.

The test is exact for **this formula**. If P₀ is absent
and P_W has a direction, `λf H. W (f p ... p)` hits inside
but the new callback is W on b. If condition 2 fails,
use the callback in R_W(j). The replacement cannot meet
any quiet test before. A missing or wrong projection,
or a constant formed outside g, cannot give the fresh x.
A dark y needs a quiet continuation. These arguments
use no bound on the size of the callback.

## 4. A converse for all such replacements with one unary slot

Now let H consist of one unary h. Put `Z = λu.b`, let D
be the miss at P and consider the following *anchors*.

```text
Aᵢ c = c πᵢ Z       (1 ≤ i ≤ s)       B₀ c = c D I .
```

Suppose one term over b, c and any finite list of fixed
symbols works at every member of a family containing the
anchors. Each symbol has an implementation over y,b alone,
the same implementation on every supply. Its type is of
order at most three, or of order four with only unary and
ground slots in its callbacks. Requiring the term to work
means that it preserves every hit of `y c`, before and
inside, on every denotable c. It need not be the term of
section 2. Neither its size nor the number of symbols
is bounded in advance.

**Claim.** Every member of the family must satisfy both
conditions of section 1. Consequently that test characterizes
existence of such a common replacement for families containing
the anchors. In this claim the implementations cannot use
other unknown inputs to distinguish the supplies.

Write T for the proposed ground term, in long form with the
fixed symbols still formal. They are evaluated by substituting
their implementations for the tests. In particular, the only
extra bound variables around a **written occurrence** of c
in T have ground or unary type. This follows by inspecting
the subformulas of the head types. The arguments of c itself
bind just ground variables. Arbitrary internal binders in a
symbol implementation do not occur in T.

We use three elementary facts.

### Matching a source across tests

On a successful before test mark each written occurrence
of c in T separately, before expanding the fixed symbols.
Distinguish occurrences of g in its supplied value by the
mark of that copy. Long normalization leaves a single mark
in `g I`. On a successful inside test use p and the mark in
the answer p. There is no g or p in the fixed symbols.
An occurrence copied during evaluation keeps its mark.

In a before conversion we may now replace each marked g by
either of the following, consistently for that test, using
a separate ground name zₗ at each written mark ℓ.

```text
λv.zₗ           λv.v zₗ .
```

Both turn the result into the name at the surviving mark.
On an inside test replace p by that name. If two tests
now give identical callbacks at every written mark and
their y supplies have a common **inside** upper bound,
the surviving marks agree. Indeed set one name to p and
all the others to b. Monotonicity carries the hit from
that test to the upper bound. At the upper bound with
the names left free the result is b or one name, since
all other data there are dark. It must be the given name.
The same argument applies to the other test. All upper
bounds below are dark terms. The two replacements of g
may be chosen independently on two tests. We can use
both choices in different comparisons of the same mark.

### A quiet visit to the source

Erase all g's or p's except those at the surviving mark
by substitution in the tagged conversion. The marked
application `c F V` then succeeds on **some quiet assignment**
of the surrounding bound variables. Here F and V use the
indicated fixed symbols and all other copies of c erased.
For a before success follow the unique before continuation
of the [sparse moves](sparse.md). A dark head cannot stop
that continuation without a g. It cannot send it to a
subterm with no g either. For an inside success use the
[single-source rule](tokens.md#2-a-smaller-kind-of-move).
At a dark head the old source must continue, because
the whole expression with that source erased cannot hit.
The new entries on this continuation are quiet. One may
treat the written copies of c as separate globals for
these arguments. Thus the descent must reach the unique
marked application. This proof still applies if the
surrounding operation invoked its argument repeatedly.

### A conflicting projection at the same mark

Suppose two tests with the same surviving mark force F
there to project to different indices on their quiet
visits. Suppose also that their y supplies and the erased
copies of c admit common dark upper bounds inside. This
is impossible. In each case shift the quiet visit inside.
The projection can be tested by supplying p at its index
and b elsewhere. Raise the surrounding unary variables
to I and ground ones to b. These are upper bounds of
both quiet assignments. Raise y and the erased copies
of c to their common upper bounds. The two hits persist.
But F on these common data is a dark first-order function.
It can be a miss or **one** projection. This is the step
which needs the bound on slot arities in the added symbols.
A bound binary variable could have two different quiet
projections with no such common upper bound.


## 5. The exclusions

Write `Cᵢ c = c πᵢ I`. This supply dominates Aᵢ and B₀
even before by monotonicity of application. Use the tests

```text
aᵢ = λf h. g (λx. f[i,x])           a* = λf h. g h .
```

The test at Aᵢ on aᵢ and that at B₀ on a* succeed.
Both callbacks become constant at the marker by the
first marking substitution. Their marks therefore agree
by Cᵢ. This is one common mark for all these tests. The
quiet visit at Aᵢ forces F to project to i.

We need two observations about the inside tables. Put
`Q = P_h` for the word consisting of h. Reduce each inside
callback tree so each slot occurs at most once along a path.
At a repeated query follow the projection already taken.
A constant would have stopped at its first query.

* If P₀ has direction i, Aᵢ is below y inside. A hit at
  Aᵢ is either the constant p or begins with f whose ith
  child is p. The bare probe with p there and b elsewhere
  suffices. Similarly, if Q has any direction then B₀ is
  below y inside. A hit at B₀ is p or `h p`, and the
  latter dominates the positive probe at Q.
* If P₀ is absent and Q has direction j, y is below Cⱼ
  inside. No f-rooted tree can hit since even `f p ... p`
  fails. Any success other than p has root h. Under it we
  have p or f applied to b's and p's, in which case the
  jth input must be p. For any i an inside upper bound
  for Aᵢ and this y is
  `λc. c πᵢ (λz. c πⱼ I)`. It improves Aᵢ, and at an
  h-rooted tree returns the value at Cⱼ.

**Wrong direction.** Suppose R_h(j) hits and P₀ selects
i different from j. Then Q selects j, so B₀ is below y
inside. Use `a = λf h. h (g (λx. f[j,x]))` on y. The first
marking substitution on a gives `h zₗ`, the same as the
second substitution on a* at B₀. Hence the y test has the
common mark. Its quiet visit requires V = I and F = πⱼ.
Compare with aᵢ at Aᵢ. The latter supply is below y inside,
and aᵢ erases to a constant miss, below the erasure of a.
The different projections at the common mark are impossible.

**Missing direction.** Suppose P₀ is absent and Q selects j.
Use the inside test `a = λf h. h (f[j,p])` on y. To identify
its mark first consider Cⱼ. The implementation works at Cⱼ
on aⱼ and a* by monotonicity from the two anchors, whether
or not Cⱼ belongs to the family. Normalize it at Cⱼ leaving
just c and b free. The result has the form `c F′ V′`, since
a b result would fail. In these two tests every c-headed
body begins with g after substitution. Therefore in F′
the jth bound variable must occur as the literal body to
return the fresh x in aⱼ. The same argument at a* forces
V′ to be literal identity. Thus the result at Cⱼ is
`c πⱼ I`. This also proves success there at

```text
a′ = λf h. g (λx. h (f[j,x])) .
```

By the first substitution a′ at Cⱼ has the common mark of
the anchors. By the second substitution it becomes
`h (f[j,zₗ])`, the marked inside callback a. Since y is
below Cⱼ inside, a has that mark as well. Its quiet visit
forces F to project to j. Choose i different from j and
use the upper bound of Aᵢ and y in the second observation.
The erasure of aᵢ is again least. The contradictory
projections finish this case.

The only other word is empty. If R for the empty word
hits, substituting `λv.v p` for g forces P₀ to select j.
This proves the converse.

## 6. Three requests

For s = 2 write L,R for the projections and `K a = λu.a`.
These requests already exclude every replacement of section 4.

| y applied to u | c applied to f,h |
|---|---|
| `u L Z` | `g (λx.f x b)` |
| `u D I` | `g h` |
| `u L (K (u R I))` | `h (g (λx.f b x))` |

The third P₀ selects L, but R_h(2) hits. The wrong-direction
proof uses only the three displayed successes. For any
omitted request there is a simple term on c alone solving
the other two. In row order these are `c R I`,
`c L (K (c R I))` and `c L I`. The full term `λy c. y c`
solves all three. Thus this is a restriction on the way
we seek a bound. It is not a negative matching instance.

## 7. Counts and checks

On the [exact catalogue](catalogue.md) the formula gives

| | Pass | Wrong direction | Missing direction |
|---|---:|---:|---:|
| Pass the path test | 89 | 18 | 8 |
| Forced change of branch | 140 | 30 | 0 |
| Total | 229 | 48 | 8 |

The constant miss, outside the 285 productive tables, is
harmless. The passing family includes all three anchors.
The [earlier two-branch formula](arms.md) passes on a subset
of these 229. Its 21 extra failures consist of 18 tables with
a direction and three without one.

Run `python3 -B anchor.py`. The [script](anchor.py) compares
the table calculation with typed applications at all 7,109
positive pairs and checks the inside comparisons in both
exclusions. It normalizes the three requests together using
[the J product](../../../research/fixed_target/child.md#many-tests-one-equation)
and checks each pair separately. It also checks 960 cases
with arities two through six, zero to two additional unary
slots and zero or one ground slot. These controls include
an identity test under g, repeated unary use and a wrong
projection. They use [head reduction](support.py), the
three-value observer and long normalization. The general
nonexistence proof is by source comparison, independent of
the size or number of helper functions.
