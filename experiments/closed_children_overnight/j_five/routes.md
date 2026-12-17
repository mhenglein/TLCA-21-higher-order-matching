# Many slots, with a second slot chosen by the first arm

**Draft bound for [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).**
For order five at `J = λg.g (λx.x)` we can allow
arbitrarily many slots in one callback if a finite
test passes. After a first slot f chooses arm i,
only **one other slot r(f,i)** needs to survive in
that arm. This slot can be different on each arm.
The test concerns successful calls only. It puts
no restriction on a callback starting with g.

The test admits the [two-slot case](diagonal.md)
without conditions. Section 5 gives a family using
n+1 slots in which every arm is essential. A
[three-slot example](#6-why-the-test-matters) fails
the test and defeats the direct extension of the
formula. This is an ordinary argument for review.
It is not a general bound or a Lean theorem.

## 1. Statement of the test

Use [the same conventions and preparation](diagonal.md#1-conventions-and-the-two-tests).
There is one input atom o of order one. At arrows
use `max(1+domain order, range order)`, αβη equality,
long forms and simultaneous capture-free substitutions.
Let `Bₛ = oˢ → o`, `S = B₁`, `g : S → o`,
`I = λx:o.x`. Require each leading parameter which
binds a branching slot to have the form

```text
y : C → o        C = Bₛ₁ → ... → Bₛₘ → o .
```

Here m ≥ 2 and all arities are positive after padding.
An absent second slot or a ground slot can be handled
by the [same padding](diagonal.md#1-conventions-and-the-two-tests).
C and g have order three, y and J order four.
Abstracting over y gives order five. Other parameters
cannot bind a branching slot and may take several
arguments. Initial inside tests are turned into
before tests. Write d for a tuple of global values
with g erased, Y for the resulting dark y. We can
omit constant b supplies from the test. Every other
Y starts with its argument and so returns z on the
constant callback at z.

For each y choose a slot r(f,i) distinct from f for
each slot f and each of its arms i. It can depend on
d under the additional rule in section 2. Write D for
a slot constantly b, H for one constantly p inside
and i for projection Πᵢ. Take a callback c, before or
inside, with **first slot f**. That means the long
body starts with an application of f. Define its
restriction T by

```text
T(x) = x_f (c(x¹)) ... (c(xˢ))
xⁱ_f = Πᵢ           xⁱ_{r(f,i)} = x_{r(f,i)}
xⁱ_a = D            at every other a .
```

Here x denotes the tuple of bound slots and s is the
arity of f. Slots in c are passed in their original
order. In particular f is fixed to i throughout the
chosen arm even if it occurs again, also below g.
Use fresh binders.

**Test.** At each such d,f and at both levels require

```text
Y(c) hits    implies    Y(T) hits .
```

Before the hit is g I, inside it is p. Quantify over
all denotable c at the given level starting with f.
Keep the real Y in both applications. There is no
bound on its use of the argument. The reverse
implication always holds by the positive order.
At f constant both callbacks return that constant.
At a projection i we just replaced some slots by
bottom. This comparison still holds on shifting.

This test is finite using the [denotable lists](rows.md#2-computing-the-finite-data).
To recognize f first, test for a hit inside with
just f=H and a miss with every slot D. For a before
value do this on its shift. With a leading g the
shift is b and with a leading p the all-D test
already hits. Thus the test and the construction
of T depend only on the compared values. For two
slots the restriction always agrees with c.

**Claim.** If these conditions hold throughout the
prepared list there is a computable sufficient bound
on simultaneous local returns. There is no bound on
the number of requests, uses or renewals of the
stored block. The conclusion for the original input
uses [finite preparation](rows.md#3-removing-nesting-from-the-input)
as usual. A failure of the test is inconclusive.

## 2. Choices and syntax

A fixed r(f,i) for each y,f,i suffices. More generally
choose r on each d. For each y,f,i require a single
ground expression Lᵢ over the globals, the saved block
and an extra ground input A. On each relevant d,
with F=i at the saved f and all other saved entries
D except the selected R at r(f,i), it must hit inside

* if R=H and A=b,
* if R is any projection and A=p.

These are finite [inside tests](cuts.md#2-a-finite-obstruction).
In particular they can be checked simultaneously over
the different d. Take the supplied globals dark.
One choice of all r and successful expressions
suffices. For a fixed r use `Lᵢ=R A ... A`. If a
supplied selector chooses between slots on different
d, one can also select between these expressions.
No test for an absent pin in the solution is being
assumed.

A simple **sufficient syntax check** for section 1
works on the open long form of Y with the callback
formal c. At every invocation `c V₁ ... Vₘ`, including
nested ones, check the following. For every formal
ground argument i of V_f occurring free in its body
after opening its leading binders, every V except at
f and r(f,i) must be the literal D. Do this for each f.
The body may use any number of its parameters. When
none occur the check at f is empty.

To prove this check, replace c by T throughout the
open body of Y. Compare the two instantiations by
induction from the inner calls out, with enclosing
ground binders given arbitrary denotable values at
the current or a later level. At a call, the induction
hypothesis permits using the same original arguments
in both versions. If V_f gives a constant, the
f-rooted c and T agree. If it gives projection i,
then its ith binder must occur. The syntax check
makes all the discarded arguments D already. This
proves equality in the two-level comparison at
the call, including inside the arguments of outer
invocations. A slot returning an enclosing variable instead of
its own parameter counts as a
constant for this comparison.

## 3. The local calculation

Use the [formula with a saved block](diagonal.md#4-the-expression)
at **every** slot, with these changes.

* F,f are the saved and fresh entries of the slot in
  question. Wᶠₗ is a copy of the original c with
  that slot replaced by Πₗ and all other slots fresh.
* In the probe cell for saved direction i and fresh
  direction l different from i use Lᵢ at every probe
  position except i. At i use Wᶠₗ. Thus a direct
  probe selecting i gives the fresh alternative.
  Any other selected arm gives Lᵢ.
* In the literal version on f at j use Lᵢ for the
  saved argument i different from j. Pass it as a
  constant unary. The fresh f sends every direction
  other than j to its own W, as before.

A fresh constant wins. In the ordinary version a
fresh projection with saved constant gives that
saved constant. Two equal projections pass their
arm even when the probe misses. As before A solves
the current inside rows of the parent. All supplied
operations are expressions over the globals and
ordinary variables. The new parameters crossing
from the fresh block are unary only.

### Why only two coordinates have to be compared

At a successful f-rooted call use section 1 and
work with T. In each arm i its remaining variable
is rᵢ=r(f,i). On a quiet path T can use f and then
at most this one further slot. Repeats of rᵢ can
be removed on that path. Inside the arm is b, p
or an rᵢ node with b,p leaves. A test written (i,k)
below specifies f=i and rᵢ=k, putting D everywhere
else. Write (H,D) for a hit just at f. Two tests
with different i may be using **different** second
slots. The notation does not identify those slots.

Choose sufficient moves of T at Y. They hold on c.
Use the original c for the main and alternative
holes. A hit proved for T on a promised vector is
enough for c. When an erased copy is required, use
the same comparison shifted inside. Specifically,
on fresh f=l the alternative gives p at any positive
fresh vector of T on this arm, since it fixes a
projection already present. Keeping g in just that
alternative similarly gives g I at T's quiet hit
on this arm.

For a before success the quiet pair (j,k), the
set E of arms with an rᵢ node on erasure, the
shifts (H,D) and (i,H) for i in E, and the lists
V,V₀ of [the probe calculation](diagonal.md#2-tests-for-the-first-slot)
all have exactly the stated forms. If rⱼ is needed
on the quiet path, the proof uses an rᵢ node on
**each arm i**, giving g I at (j,k) only. This
passes all the shifted tests since none refers
to a different second slot at the same arm.
Thus the result with distinct ground names at all
these leaves is the one at (j,k). This argument
includes the first use of rⱼ under g.

The corresponding [inside word](diagonal.md#3-an-inside-word)
is obtained by normalizing

```text
Y (λx. x_f (a₁ (x_{r₁} z₁₁ ... z₁ₜ₁)) ...
             (aₛ (x_{rₛ} zₛ₁ ... zₛₜₛ))) .
```

Here x abbreviates the full list and tᵢ the arity
of rᵢ. Choices of the aᵢ as I or constants and of
the leaf names print every restricted inside tree.
The word ends at b or at a single zₗₖ. In particular
the full list can require just **one** projected
second direction, at (l,k). The prefix lists use
(i,H) at the earlier letters. The proof of
sufficiency by printing the corresponding positive
trees applies without changing the arities. Even
if the same r occurs on two arms, their ground
children are separate terms.

## 4. Checking the induction with changing second slots

Here are the cases that use the slot indices.
At every before call that can keep all requests
choose main for a leading g or an agreed first
direction, and Wᶠⱼ when the first direction j
differs from the direct probe. If there are
different designated copies, use the strict
[split](diagonal.md#5-routing-the-before-requests).
Otherwise use ordinary storage, with the literal
version at f,j only if all designated that same
alternative.

* On a switch the outer quiet test is (h,D) at
  the direction h of the probe. At inner (j,k)
  with j different from h the fresh alternative
  supplies g I. At an inner shift (i,H) for i
  different from h use the fresh alternative on
  **its** rᵢ. For i=h the second hit is fresh
  and passes directly. At saved (H,D) use V₀.
  No other old slot is needed.
* In storage two quiet tests agree where needed.
  Use the original shifts with saved δ. At a
  different first direction the fresh alternative
  hits. At j keep the fresh second hit. For an
  outer shift at i different from j, the saved
  hit is at rᵢ. When testing fresh j use Lᵢ.
  The first test in section 2 applies, regardless
  of the entries at rⱼ. With saved j we only need
  a second projection or hit on the j arm and
  use the same rⱼ at both calls. This checks the
  ordinary choice of V₀ or V and the literal
  choice of V in [the shift calculation](diagonal.md#before-and-its-immediate-shifts).
* Use the [same reserved groups](diagonal.md#existing-rows-in-a-reserved-group).
  The first slot of every nonconstant callback in
  one group is the same as before. Restrict them
  all using the same r(f,i) on this d. If the
  quiet j arm did not use rⱼ before g, that arm
  in an existing restricted callback is a leaf.
  To see this follow its quiet path with the
  common older projections, stopping at any
  earlier constant. Cutting to D at the other
  slots cannot introduce a new second node.
  Thus the only possible second projection needed
  at j is again the recorded one. For a leading g
  no restriction was made. Existing successes
  there are constant p.
* In an [ordinary group](diagonal.md#ordinary-groups)
  use the same saved lists full or prefix from the
  word above. A constant row takes the same saved
  list at placement and just misses fresh. When
  the saved first projection i differs from the
  preferred j and the fresh first uses j, the
  saved **rᵢ** is nonmissing. This follows directly
  from the lists. In a prefix ending elsewhere
  because literal j is absent, fresh j cannot
  occur. Lᵢ therefore hits by section 2 and A=p.
  At a different fresh first direction needing
  an alternative we always use an actual positive
  test. When both first projections equal j, the
  only projected second entry needed is the one
  named in the word, at rⱼ. The literal version
  could be at this second slot. As in the pair
  proof, it then keeps the needed direction or
  gives a hit by the alternative on this actual
  positive test.

In particular, no comparison of a saved rᵢ with a
fresh rⱼ at i different from j has been made. On an
existing row the fresh alternatives and A are
available by [inside synthesis](diagonal.md#7-the-bound).
At a strict split the holes are copies of the whole
original callback and A is a separate ground hole.
On each before row only the designated hole needs g.
The operation on the holes has order four, so the
sparse move applies and all children have fewer
before requests.

Use the [same record and budget calculation](diagonal.md#7-the-bound).
Record indices in the full block and slot names
along with directions. The saved assignments are
unchanged on descent. A new row in a reserved
group after placement inherits δ. Every repeat
of a record has the same dark input and the same
slot map for that group. Within it the only
promised projecting coordinates are f and at
most one rⱼ with their specified directions.
All other entries can be weakened to D, since
the successful tests of T already use these
misses. Leading g uses its actual quiet assignment.
Thus the grouping condition is preserved.

In detail, let q count the prepared requests and
B bound all block assignment counts including at
splits, using products of s+2 over the slot arities.
With `c₀=0` and `cᵢ₊₁=B(cᵢ+2q)` use c_q ordinary
and q reserved group numbers. Count all records
on them to get N. The bound on promotions is
`q+(q+1)N`. Fixed choices for Lᵢ can be computed
before counting. The [finite calculation](promote.md#6-termination-and-scope)
then decides the list. At acceptance print and
expand a witness and apply the original moves.
At ground height h and maximum child count M≥1
per original test the bound `q Mʰ` suffices. At
rejection return zero. Include the original type
inhabitation test for pure solutions and the spare
convention for open ones as in the pair proof.

## 5. All arms can matter

Take s=n≥2 and use n further slots r₁,...,rₙ of any
positive arities. Route f at i to rᵢ and every arm
of each rᵢ back to f. Write Cᵢ(V) for an invocation
of the callback c with f=i, rᵢ=V and all others D.
Let Kᵢ denote a constant at the type of rᵢ. Write
rᵢ[z] for supplying b except z at one fixed position
kᵢ. Projection kᵢ at this slot is written Pᵢ.

First choose the supply

```text
Y c = C₁(λx₁ ... xₜ₁. A₂(x_{k₁}))
Aᵢ(x) = Cᵢ(Kᵢ(Aᵢ₊₁(x)))        2 ≤ i ≤ n
Aₙ₊₁(x) = x .
```

At arm 1 of f put `g (λx.r₁[x])`. At every other
arm put `rᵢ[b]`. This gives `g I`. Each of the n−1
other arms returns the binder through one more call.
Cutting any one of those arms to b leaves `g (λx.b)`
although the quiet test using f=1 and r₁=P₁ still
passes. In particular [the test on reads](older.md#hypothesis)
can fail. The direct probe of r₁ misses, although
that projection must be kept under g.

For a switch take the supply

```text
Y c = D₁
Dᵢ = Cᵢ(Kᵢ(Dᵢ₊₁))           1 ≤ i < n
Dₙ = Cₙ(Pₙ).
```

Now put `g (λx.rₙ[x])` at the last arm and `rᵢ[b]`
at all earlier arms. The first probe chooses arm 1.
The quiet choice is n. Every arm is needed and the
result is again `g I`. Both supplies pass the syntax
check on the same slot map. These are genuine calls
on n+1 slots. The bound allows the two supplies
together. Nothing here limits how many times the
same global may be used.

## 6. Why the test matters

With one binary f and unary r,t put `Z = λz.b`,
`K x = λz.x` and L,R the binary projections. Use

```text
Y c = c L (K (c R Z (λx.c L I (K x)))) Z
c f r t = f (r (t b)) (g t).
```

The first left branch leads to the right branch.
Inside g the final left branch returns x, so the
result is g I. The last application uses three
coordinates (L,I,H). On keeping only one other
slot on the left the arm becomes `r b` or b.
The former gives `g (λx.b)`, the latter b. No
choice of the retained right slot repairs this.
The section 1 test therefore fails.

The simple probe of f chooses L. Try the switch
from section 4 with the active right alternative
and erased main. The outer call saves F=L and
R′ constantly at its own return through the right
arm. The fresh call takes the left arm, restarts
on the right and disagrees with F. It therefore
uses the fresh right alternative. But on the last
re-entry at (L,I,H) the two first directions agree.
The fresh r is I, so the combined r is the saved R′,
which ignores the value of t. The result is
`g (λx.g I)`. This failure is independent of which
other slot the left rescue uses. The literal version
with main active gives `g (λx.b)`. The missing
variable is the inner x.

Ignoring the saved r repairs this particular switch.
It breaks a different successful call

```text
Y′ c = c (λx y.b) (K (c L I Z)) Z
c′ f r t = r (g (λx.f x b)).
```

Here the saved r must carry the return past the
first missing f for this double-call formula. This
pair tests two candidate rules. It does not rule
out other implementations of the slots or other
solutions of a matching problem.

## 7. Reproduction

Run `python3 -B routes.py` here. The [program](routes.py)
prints typed terms with independently named binders,
compares their long forms and checks the head reductions.

* For 3, 4, 5 and 7 slots it checks 40 positive
  rows, 60 required-arm cuts, 16 erasures of the
  designated source and four products at J.
* It checks the particular results of section 6
  and both choices of the saved fallback slot
  at L on the switch.
* It tests the ordinary lists with each f arm
  using its own binary second slot. There are
  15,352 pointwise comparisons for two arms and
  891,600 for three. These include a missing
  second probe and the literal version at each
  possible slot.

The program is a bounded check of the construction.
The return bound is proved by the ordinary argument.
