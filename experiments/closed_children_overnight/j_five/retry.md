# Which local choices first matter under g?

**Draft result for review.** At `J = λg.g (λx.x)` I get a finite
sufficient test for a computable bound on simultaneous local
returns. The leading parameters may have **any number of
callbacks and any slot arities** at order five. The test compares
two different before requests. All inside inputs are unrestricted.

The key distinction is where a selector first runs. If it first
runs on the way to g, then even the wrong choice can be repaired
by restarting the callback. If it first runs under g, a restart
from outside the binder loses x. All sufficient tests used in
a successful dark call agree on **exactly** the latter choices,
including the occurrence of x when there are several. Only
conflicts between such choices can force us to keep a branching
slot in the reduction below.

This does not give an unconditional bound. Section 5 describes
what can remain in an arbitrary instance. The argument is
ordinary mathematics with [small checks](retry.py). It has
no Lean verification or independent review.

## 1. The finite test

Use the [two-level reduction](rows.md), long αβη forms and
capture-free substitution. Order starts at one on the single
atom o and takes `max(1+domain order, range order)` on arrows.
Take `I = λx:o.x` and `g : (o → o) → o`. J has order four.
A prepared list for one unknown of order at most five asks
for one ground body over b and its leading parameters y.
The body cannot write g or p. A before request supplies terms
over b,g and asks for g I. Inside it supplies terms over b,p
and asks for p. Erasing g to `λv.b` or p to b gives a dark
term. Shifting before terms inside agrees with erasing g.

Write the types of the leading parameters as

```text
y : C₁ → ... → Cₖ → o
Cℓ = B₁ → ... → Bₘ → o       Bᵢ = oˢⁱ → o .
```

The list of slot arities sᵢ depends on ℓ. Empty lists are
allowed. A slot value is a constant miss D, a constant hit H
or a projection πⱼ. At ground arity there are no projections.
Call a tuple δ **quiet** when no H occurs. A slot branches
if sᵢ ≥ 2.

For each before request a and each y use the darkened supply
of y. Consider all successful tuples of before arguments c
with only one callback cℓ allowed to contain g. Use a sufficient
[sparse move](sparse.md#2-the-finite-menu) met by the tuple.
It has one quiet before test δ on cℓ. There may also be shifted
tests on any callbacks. For each branching slot i record j if

```text
δᵢ = πⱼ     and     cℓ(δ[i := H]) misses before .                     (1)
```

Here H is the constant at g I. Take the union of the recorded
indices for the fixed a,y,ℓ,i and write it L(a,y,ℓ,i).
All these sets are computable on [denotable tables](rows.md#2-computing-the-finite-data).
For the dark arguments one can erase the before representatives.
Section 2 justifies using any met sufficient move.

**Condition.** For fixed y,ℓ,i, if j belongs to L(a,y,ℓ,i)
and k belongs to L(a′,y,ℓ,i) with a ≠ a′, require j = k.
A single request may allow many choices when all other
requests have empty sets there.

**Claim.** A passing prepared list has an effective sufficient
bound. Check this per list of the finite preparation. As in
[the input conventions](rows.md#1-terms-and-levels), arbitrary
extra names in open witnesses can be closed by spares. For
closed pure witnesses also check pure inhabitation of the
original type and substitute the long body of a pure inhabitant
for b at the end. The spare is least and the substitution is
made under fresh binders. This also handles empty request lists.

## 2. The projection is intrinsic to the call

Normalize cℓ leaving its slots free. On a quiet successful
test first follow projections to a particular g, then follow
projections in its argument `λx.T` to a particular x.
A miss cannot occur on this path. Replacing a projected slot
by H before its first use gives a hit if that use precedes
g, and destroys the hit if that use lies under g. An unused
slot has no effect. Thus (1) means **first used under g**.
In particular a slot read on both sides of g does not qualify.

Here is why the two endpoints of this path do not depend on
the sufficient move. Work with one fixed successful tuple.
Tag every occurrence of g separately in the long callbacks.
Exactly one tag survives in the long ground result, because
identifying those rigid heads preserves the long form and
the result is g I. Take any sufficient move met by c. Keeping
only the g on its quiet hit path, erase all other g's.
This keeps the quiet hit and every shifted test. Sufficiency
gives a hit of y, so this particular g must be the surviving
tag, by substitution in the tagged conversion. A move with
only shifted tests would permit erasing even that g, which
is impossible for dark y.

It still matters **which occurrence of x** survives under
the one remaining g. Suppose x occurs n times in that
argument. Use a fresh rigid head `G : (oⁿ → o) → o` and
replace the selected call by

```text
G (λx₁ ... xₙ. T*) ,
```

using xᵢ at occurrence i of x. Normalize the whole application
of y with G free. On putting `G := λt.g (λx.t x ... x)`,
each rigid G becomes g with the corresponding ground binders
identified. This follows by induction on the long ground
tree with b, G and ground variables. No G node disappears.
Therefore the marked result had to be `G (λx₁ ... xₙ.xₖ)`
for one k. Now put b in all positions except the one used
on the quiet path, using x there. This change to G still
passes the same move, since it keeps the quiet hit and the
shift of the callback. Hence the position used must be k.

The two endpoints in the long callback determine the entire
path and its slot projections. A quiet test can vary away
from it. In particular every met sufficient move records the
same choices in (1). This argument also works when several
callbacks contain g.

## 3. Restarting on a mismatch

Select any subset E of branching slots in each callback.
For each i in E choose an index jᵢ. With its slot inputs f
fixed, replace c by the following c′. A state σ fixes some
slots of E to projections πₖ with k ≠ jᵢ. Put

```text
c′ f = R(∅)
R(σ) = c a₁ ... aₘ

aᵢ = fᵢ                                           if i is outside E
aᵢ = πₖ                                           if σ(i) = k
aᵢ = λz₁ ... zₛ. vᵢ z_{jᵢ}                        otherwise
vᵢ = λz. fᵢ t₁ ... tₛ
tₖ = z                    for k = jᵢ
tₖ = R(σ ∪ {i ↦ k})       for k ≠ jᵢ .
```

Every recursive use fixes one more slot, so this unrolls
to a finite term. Names are always fresh. At a fixed tuple
of denotable f, consider reachable states, which agree with
f wherever fixed. A constant fᵢ or a projection to jᵢ is
unchanged at an unfixed slot. A projection to k ≠ jᵢ becomes
constant at the answer on restarting with that slot fixed.

* **Inside**, c′ agrees with c on every tuple. Until a first
  unfixed mismatch the same tree is read. If it occurs,
  return the answer of the larger state, correct by induction
  on the number of unfixed slots. This includes every shift.
* **Before**, c′ has no hits outside those of c. Before
  reaching any g in c a mismatch again restarts, with the
  induction hypothesis on the full call. A constant hit
  supplied by f itself ends the test. If an explicit g is
  reached, a first remaining mismatch under it replaces
  the result there by a term independent of its fresh x.
  This cannot produce x. The other choices under g are
  unchanged. A nested g cannot produce x either.
* On a **quiet before hit** the hit survives exactly when
  every index recorded by (1) in E agrees with jᵢ. Indeed
  successive restarts fix precisely the mismatches encountered
  on the path **before** g, in order. They leave those first
  occurring under g unfixed. At the latter positions a
  mismatch loses x as above.

For a dark y on a successful tuple this gives an exact test
for the modified call. Agreement with (1) preserves a met
move, by the inside equality and the quiet calculation.
Conversely a success after replacement has a met sufficient
move, also met by the old tuple because there are no new
before hits. Use section 2 on its original quiet test.
Therefore agreement is necessary too.

**Making actual parameters.** For clarity, a recursive call
to c inside a fixed operation cannot directly know the
surrounding witness. Introduce one leading symbol for this
choice of E and directions at y. Its implementation uses
only y and b. It accepts separate arguments Mℓ,σ for every
callback and state. For Mℓ,σ pass the following actual term
at the edited occurrence.

* Bind the original slots outside E and one unary vᵢ per
  unfixed slot in E.
* Apply the old cℓ to these original slots, the fixed
  projections and the proxies `λz₁ ... zₛ.vᵢ z_{jᵢ}` in
  their respective places.

In the implementation call y on the c′ defined above,
using Mℓ,σ on the unchanged fᵢ and the displayed vᵢ in place
of `c a₁ ... aₘ` at each state. Substitution gives exactly
the formula. There are ∏ᵢ∈E sᵢ arguments per callback.
The symbol has order at most four. If E contains all the
branching slots, every new argument binds only unary or
ground variables. The implementation never calls a raw
argument of the witness other than via these parameters.

## 4. Changing one occurrence in the witness

Add all the symbols of section 3 with E full. Interpret
them by their implementations on each input. Expanding them
preserves the answer. We show that no original y with a
branching slot is needed on a passing list.

Use the [price argument](arms.md#1-a-sufficient-condition-for-a-bound).
A default on a type A ending in o returns one plus the sum
of argument sizes, where size is evaluation at defaults.
Interpret arrows by monotone functions on the naturals
and their higher types. Price an original y with branching
slots by its default plus the **sum** of prices of all its
replacement expressions, as functions of the argument values.
Price all other symbols, including added symbols, by defaults.
Use the unexpanded syntax for this price. A replacement
strictly reduces it, even after normalization. Indeed each
ancestor charges at least the default summand, transmitting
strict decrease on arguments at the defaults for enclosing
binders, and the other summands cannot increase.

Choose a successful extended long body of least price.
On each before request mark the written global occurrence
supplying the surviving g. As in [the marking argument](focus.md),
give each written occurrence its own tag in its supply,
also for the new symbols. Erasing g at all other occurrences
preserves the result by substitution, even under duplication.
Do not mark or erase the original inside requests.

Fix an occurrence of an original branching y. Follow met
sparse moves in these marked evaluations down to it. For
each before request at most one before test reaches the
occurrence. All the old locals on it are quiet.

* When this occurrence is the mark, every argument is dark.
  The modified arguments agree with them inside, so preserve
  all their before hits by the [erased-argument lemma](sparse.md#1-inside-observations-of-an-erased-argument).
  The implementation uses the actual supplied y.
* On every other before test reaching it the head is dark.
  The one marked occurrence lies in exactly one argument.
  Select jᵢ for each slot of each argument to meet all the
  recorded requirements there. This is possible by the
  condition of section 1 and the single before test per
  request. Choose arbitrarily where none are imposed.
  Section 3 preserves every such success.
* On **all** required inside tests at the occurrence, even
  with older local hits and arbitrary supplies, the arguments
  keep all their inside values by section 3.

For the second case use the dark y in the implementation
during the marked calculation. The replacements may copy
marked arguments. The old sufficient moves at the ancestors
are still met, using exactly the old assignments they request.
This proves success on the marked calculations. Restoring
all occurrences to the original supplies preserves the
hits by monotonicity. Normalize the edited syntax. This is
one cheaper body for the entire list, a contradiction.

Only the unrestricted heads with unary and ground slots
remain. Apply the [finite decision procedure for those
heads](colours.md), using the [word calculation](common.md)
and [inside synthesis](cuts.md). If successful, print the
answer, expand the symbols and normalize, doing the pure
substitution if needed. For height h in ground heads of
this answer and K ≥ 1 the largest total number of child
tests per move on the **original** list, return

```text
(q + r) Kʰ ,
```

where q,r count before and inside requests. By the
[single-source moves](tokens.md) on this answer, the bound
covers all rows even across a cut and therefore all local
returns. Return zero on a negative decision. The decision
procedure uses no assumed bound in this calculation.
Take a maximum over the relevant finite preparations.


## 5. What remains on an arbitrary list

Drop the condition. Make a finite library by applying section 3
to **one** branching slot of **one** callback, with any chosen
index, then doing the same on resulting symbols until no more
steps are possible. Keep all intermediate symbols. This stops
even though arguments are copied. Give a symbol the vector of
counts of its callbacks of each positive branching-slot count,
from the largest possible count down to one. A step on a
callback with t branching slots removes one at t and introduces
copies only at t−1. This decreases the vector lexicographically.
The length of the vector is fixed. The finitely branching
construction thus gives a finite, computable tree. Alternatively
bound each original callback's descendants by a tree of depth
its initial branching-slot count and branching at most the
largest slot arity.

Use the same price, now defined bottom up on this finite tree.
For **any** successful list there is a successful extended
answer of minimum price. Mark it as in section 4. At every
written global occurrence, **each** remaining branching slot
in **each** argument must satisfy the following.

> Two distinct before requests reach this occurrence, both
> continue into this argument, both first use this slot under
> their surviving g, and the projections needed there differ.

Otherwise choose an index agreeing with every actual requirement
there, using any choice for an empty set. One step of the
library and the argument of section 4 contradict minimality.
In particular an unbounded sequence of such bindings cannot
be explained just by incompatible shifted rows, by different
choices above g or by different choices made by one request.

On a syntax path the before requests can only drop out.
An occurrence that sends them to different arguments or
stops some therefore costs at least one request on continuing
down the path. Between such losses, all branching slots must
be in the **same** continued argument. With exactly two
requests left, every one of these slots is first used under
g on both, with opposite choices for binary slots. With
one or zero left no such binding remains.

A computable bound on the number of occurrences with retained
branching slots per path of some successful extended body
would suffice by [bounded promotion](promote.md) and expansion.
The argument above bounds neither this count nor the length
of a stretch with a fixed conflicting pair.

## 6. Examples and checks

For one binary f and one unary h write L,R for the projections,
`D = λu v.b` and `K t = λu.t`. Two examples of dark supplies are

```text
y₁ c = c D (K (c R I))      y₂ c = c R (K b) .
```

On the first, a quiet path of an application at the outer
call cannot use f at all. A result coming from the inner
call can first use f under g only with R. That happens on
`λf h.h (g (λx.f b x))`. The second supply admits just R
as well, witnessed by `λf h.g (λx.f b x)`. Thus the two
supplies can be mixed arbitrarily by the test at this
parameter. The first has no direction on `λf h.f u v`,
so it fails the [basic direction test](anchor.md#1-the-test).
For a concrete solution use a single body `y e` with
e supplied as the respective witness callbacks at these
requests. The order of `λy e.y e` is five. Extra b can be
supplied as a parameter for pure instances.

For the opposite phenomenon take `y c = c L I` on one
request and `y c = c R I` on another, with
`c = λf h.g (λx.f x x)`. Both hit. Both x's are written
under the same g. The quiet paths use different occurrences
and require different indices. Restarting with a single
common literal choice loses one hit. A global selector
can handle this particular pair. The condition is sufficient.

Run from the repository root using Python 3.9.6.

```sh
python3 -B experiments/closed_children_overnight/j_five/retry.py
```

The [program](retry.py) uses the [joint catalogue](catalogue.md).
For a binary and a unary slot the sets of possible directions
on its 285 productive dark supplies have these counts.

| None | L only | R only | Both |
|---:|---:|---:|---:|
| 119 | 75 | 75 | 16 |

For each successful before callback it checks the same recorded
choice across sufficient moves. At both literal choices, long
normalization, a three-value observer and direct head reduction
check 8,360 before and 5,858 inside applications. Exactly 504
before hits are lost, all predicted by (1). No inside hit
is lost. There are 128 further tests at a parameter with
two callbacks, including two early mismatches, repetition,
a late choice and a call into the other callback. Finally
58 tests check the marked binders and the replacement through
arity four. These checks exercise the equations. They do
not implement the general decision procedure.
