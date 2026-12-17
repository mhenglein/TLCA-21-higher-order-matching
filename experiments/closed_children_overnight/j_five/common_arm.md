# Answering from the common tree at J

**Draft ordinary theorem for [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).**
We can remove the common reply test of
[the previous arm construction](previous_arm.md) under
a condition on the *first* arm. For one global binding
one branching slot, here is a simple sufficient condition on
its dark supplies.

* Either all arguments at that slot ignore their arguments
  or project in just one direction for that supply.
* Or every such argument is a literal projection and
  **whenever a first arm is read it is the same one**
  for that supply. There is no restriction on the later arms.

These alternatives are per supply. The first direction
can differ between requests. In particular **all 24 supplies
in [section 5](#5-two-reflections-of-each-example)** can
be mixed at will. Two of them together make the earlier
test impossible. The new bound includes returns through a
different branch below g and growth of a branch on re-entry.

The change is in what is available at an inside test.
Use the original written argument, retaining a small
number of actual earlier slots. Replace the other older
slots by projections in a way shared by the whole list.
The resulting term can see an arm missing from the
actual argument of an inside row. There is no test of
syntax or equality by the term.

This gives a computable sufficient bound on simultaneous
local returns for the lists below. The proof uses the
earlier [marked positions](arm_tags.md) and [split using
a previous slot](previous_arm.md#4-splitting-with-o).
It is for review, with [bounded checks](common_arm.py).
The unrestricted bound is still open here.

## 1. Scope and condition

Use one atom o of order one, arrow order
`max(1+domain order, range order)`, long normal forms,
αβη equality and simultaneous substitution avoiding
capture. Take fresh binders also between copies. Write

```text
S = o → o       I = λx.x       g : S → o       J = λg.g I
P = oⁿ → o      C = P → Sᵏ → o                 y : C → o .
```

A power denotes a list, with n ≥ 2 and k ≥ 0. The orders
of P, C, y and J are two, three, four and four. Abstraction
over y gives order five.

Apply [finite preparation](rows.md#3-removing-nesting-from-the-input)
and the [spare convention](uniform.md#1-scope-and-the-spare)
as in [the previous theorem](previous_arm.md#1-terms-and-readings).
This covers repeated and nested unknowns in the input.
A list seeks one ground term over the leading parameters,
called globals, and a spare b. It cannot mention g or
the inside pin p. Make the initial inside requests before
requests by substituting `g I` for p and let q be the
resulting count. Before we require `g I` on supplies
over b,g. Inside we require p with globals dark, obtained
by erasing g to `λw.b`. An older slot of arity s can
have a projection or a constant miss D at b. Inside
it can also have a constant hit H at p. Use [positive comparisons](rows.md#1-terms-and-levels)
including the shift from before to inside.

Allow any number of globals y of the displayed form
with their own n,k. Other globals may have several
callbacks binding ground and unary slots. Turn any
extra ground slot of a displayed callback into a
unary one by constant supply and reading at b.
Test after these changes, on fixed representatives
of the [finite tables](rows.md#2-computing-the-finite-data).

For each such y and dark input t write Y for its supply.
Call the first slot f and the others r. Keep the first
requirement of [the previous theorem](previous_arm.md#2-hypotheses).
In the long form of Y with its callback free,

* either every f argument is a literal projection,
* or at some fixed i each is Πᵢ or ignores all its
  own ground arguments.

This includes the constant b. Call a pair (t,y)
**variable** if the second alternative does not hold.
Call t relevant if at least one pair at t is variable.

### One test for all the earlier choices

For every y, at each **relevant** t, consider the
word probes, also used in [the unary prefix test](prefix_unaries.md#1-conventions-and-the-word-tests),

```text
Pᵧ(U)(z₁,...,zₙ) = Y (λf r. U (f z₁ ... zₙ)).
```

Here U is any composition of distinct r's, outermost
first, including the empty composition. The zᵢ are
fresh ground names. A dark result is b or one of the zᵢ.
In the latter case say the probe selects i.

**Condition.** For each y there must be one n-ary
term Dᵧ over the globals and b selecting i at t whenever
one of these probes selects i there. No demand is made
on this term where every probe misses, or at an input t
that is not relevant. We use Dᵧ only in auxiliary
expressions.

This condition is effective. For each requested direction
give that argument p and the others b. On a dark input a
positive test forces exactly that projection. The finite
[inside problem](cuts.md#1-a-fixed-finite-family-of-global-tests)
is decidable by the repository's projection procedure
based on Padovani's cellularization. In particular, with
only one y, each relevant Y supplies a literal f at its
outermost call. Thus the empty probe selects some i.
The simpler hypothesis in the introduction suffices
with `Dᵧ = Pᵧ(empty)`. No condition on first directions
is needed at one-direction inputs in this single-y case.

## 2. Which written projections can be required

Use [sparse moves](sparse.md). If the head of a call
supplies g we can drop that before row and keep its
inside tests. Otherwise use the dark head. On a
successful before application `Y c` take its quiet
vector δ of projections and misses and the inside
positives of the erasure c⁻. Trim δ to the unique
[path](retry.md#2-the-projection-is-intrinsic-to-the-call)
to g and from g to its bound x. All tests are on
the original written argument with older variables
assigned. Repeated queries along one path can take
the earlier direction. A constant would already
have stopped at the first use.

We recall the [previous construction](previous_arm.md#3-a-previous-arm).
Keep the original full block once per pattern of early
directions while the set Q of continuing requests is
unchanged. At another occurrence of this pattern
use main for a request with f absent before g or
with early direction j equal to the first arm h.
Otherwise use sideⱼ. If the labels differ, the
[split proof](previous_arm.md#4-splitting-with-o)
gives a strict decrease. It uses only the first
requirement on the supplies. A common sideⱼ uses
[restart at j](retry.md#3-restarting-on-a-mismatch)
with a literal direction or a unary proxy for
one fixed direction per child.

When all labels are main use the [marked position
operation](arm_tags.md#5-the-two-calls). It saves
a full block F,R for each record but passes the
written body a slot implemented using that block
and fresh unary proxies. The actual implementations
may improve the **written** values promised to the
original body. Use those written values for all
grouping and descent. We need the following fact.

**Direction lemma.** Every projection promised on f
in this last case, before or inside, is selected by
some Pᵧ(U) at the row's dark input.

* For an early before request that projection is
  j=h, selected by the word U up to f.
* If g comes first after U and δ uses f under g
  at j, consider `λf r.U (g (λx.f b ... x ... b))`
  with x at j. The erased tree is the same and
  the quiet test still succeeds. Thus the application
  of Y still gives `g I`. Substitute `g := λv.v p`.
  This proves that Pᵧ(U) selects j.
* Inside, each group with first arm h may require
  just that projection. A disagreement for which
  the auxiliary answers gives H instead. The first
  arm is selected by Pᵧ(U) on its common unary prefix.
  For a group ending before f, use no projection.
  Likewise for the immediate shifted tests.

The last point uses the promises in
[the placement and reuse proof](arm_tags.md#6-reuse-and-termination).
These promises will be justified with the new reply
below. The direction lemma is applied inductively
to **earlier** steps only.

## 3. The common tree as an actual term

At any step keep track of three kinds of older
written branching variables.

1. **Raw.** At a decrease of Q, or when first saving
   a pattern of early choices, keep the actual new
   slot in scope. This includes the child of a split.
   Its assignment is the written assignment.
2. **Fixed.** In a restart state each written projection
   required at this slot has one fixed direction for
   the entire child. Retain that direction.
3. **Implemented.** The all-main operation of section 2
   binds a written slot implemented with the help of
   a saved block. Retain the corresponding y. A saved
   F used in its implementation is not itself a raw
   written f.

The distinction concerns the variable introduced
by descent into the argument of the original body.
For example an outer block at a placement is kept
in the syntax, but there is no such binder in the
original argument. A literal restart state may
substitute a fixed projection outright.

Group the inside rows as in [the cut invariant](ray.md#4-the-invariant-at-a-cut).
Use one dark input per group. For a written variable
the projections promised in a group must agree
where present. Also require **identical assignments
of every raw branching variable** throughout a group,
including identical constants. For a reserved group
of shifts from a before request include its erased
older assignments in these requirements. This is
valid at entry to the construction. Refine on raw
blocks as in section 4. At other steps there is
no new raw variable and the old entries persist.
The written projections of new variables agree
by the fixed direction in a restart or by the
promises of the marked position construction.

Let M be the current original callback in its
written context. Form M* by the following single
simultaneous substitution on the **older** variables.

| Older variable | Replacement in M* |
|---|---|
| ground | b |
| unary | I |
| raw branching | the actual retained slot |
| fixed branching | its literal projection |
| implemented branching from y | Dᵧ |

Leave the globals and the callback's own slots free.
This is a term using only available parameters.
In particular it does not refer to a group number,
a test vector or p. In a group on a relevant input t,
specialize its globals and raw slots there. Its
normalized tree, on the fresh slots, serves as the
**common tree** in the marked position proof.

To prove this, first normalize the original M with
the globals dark and the common raw variables supplied,
leaving the other written variables free. Its ground
heads are first-order slots or b or p. Where a member
promises a projection at an older variable, M* gives
that same projection by section 2. Where a member
promises a constant the member simply cuts there to
b or p. For an implemented slot at which Dᵧ misses,
no member of this group can promise any projection.
It is valid to use the miss as a common leaf and
allow a member to replace the whole subtree there.
One can keep the position of the substitution when
describing this cut. Thus every member is obtained by
pruning this one tree. Reducing repeated fresh tests
along each path commutes with pruning. On a reserved
group this includes the before erasure. In particular
its path up to g cannot encounter an earlier constant
miss and agrees up to that point with M*. In making
the common shape it is permissible to use even those
directions which no actual member needs. Use this
tree for B only when some member or the before erasure
reaches f. When all stop before f take the longest
required unary prefix as in the placement proof.

For clarity, when erasure reaches b at the former
g this position really is the end of the common arm,
unless the erasure stopped at a *different* b first.
Along the quiet path to g no older miss can cause
such a stop. One can mark that g by a separate ground
name at erasure. Passing through the same older
projections retains this name. The same observation
applies to U ending at g before any f.

### The reply

For a saved direction i different from the fresh
first direction h, use the following specification.
The r slots R are the actual saved unaries.

```text
Lᵢₕ = M* Πᵢ R .
```

Here is why it passes exactly the tests needed at
placement.

* A shifted stop on i from an early before call
  with j=h is a positive of the written erasure.
  It follows U and then arm i to a letter supplied
  H, with I at the earlier letters. It cannot rely
  on p elsewhere, since the older data there are
  dark. M* has the same prefix. This remains true
  of a stop visited under g in the result.
* On an existing inside group, take the [list B of
  the common tree](arm_tags.md#an-inside-list-that-works-for-longer-readings).
  In the tagged reading this cuts at the first visit
  to the largest position on h. Its saved stops on
  another arm i are all **on M* itself**. Hence they
  hit on M* even though some members may no longer
  have those letters. We use the reply only when the
  member still reaches f.

Both bullets require that t is relevant whenever such
a stop is needed. Indeed on a one-direction Y there
is no visit to another arm. One may factor each supplied
f through `λz₁ ... zₙ.v zᵢ` for a unary v. The written
arguments in all other positions of f then disappear
in the tagged reading. On a non-relevant group one
can consequently use the original common tree argument
with arbitrary compatible projections. No reply of
this kind is needed there.

These facts justify the promises used in section 2.
To recall their role, the operation at placement is
`y (λF R.y (λf r.main X s))` with fresh letters first,
`sₐ z = rₐ (Rₐ z)`. On a disagreement from saved h
the fresh copy at its actual projection answers.
If the saved direction is off h the fresh test at h
can instead take the reply just proved. The written
slot then has H. At a common projection only h needs
to be retained, since off-arm saved stops use only
the fresh first-arm list. The [comparison on h](arm_tags.md#5-the-two-calls)
uses the recorded maximum position there and is
unchanged. At a repeat, use the saved block and
the [parent inside solution](arm_tags.md#6-reuse-and-termination)
in the latter reply. In particular one never needs
M* to be constant across two occurrences of a record.

M* may use the whole original callback. It just
witnesses **existence** of the inside reply at one
step. Synthesize the reply on its required inside
tests as a whole ground term. It has access to
the globals, the retained raw slots and the saved
unaries. This uses the [inside calculation](cuts.md#2-a-finite-obstruction)
and the [bounded shapes for inside answers](colours.md#3-a-finite-list-of-operations-for-the-syntax).
It imposes no size assumption on the original M,
and introduces no recursive call to the current
search. All other recursive uses still descend
to proper original bodies.

## 4. Bound

Use exactly the [counts of the previous construction](previous_arm.md#6-a-computable-bound).
A new raw block occurs only on a strict loss or
when first saving an early pattern for that Q.
Each such change already refines the groups by
**all** assignments of the new block. Ordinary
groups at a change include the old reserved groups.
New reserved groups inherit the old raw assignments
of their respective before requests. Group numbers
suffice for records. We need not name the variables
used to form M* in a record.

Let P₀ be the sum of `(nᵧ+1)ᵠ` over branching globals.
Put L equal to `q + (q+1) P₀`. Take B₀ at least one
bounding the product of arities plus two, addition
within each factor, for one full block. Include the
fixed operations. Starting at c₀ = 0 iterate
`cᵢ₊₁ = B₀ (cᵢ + 2q)`. Let N count the
[finite records](arm_tags.md#6-reuse-and-termination)
on at most c_L ordinary groups and q reserved groups.
A sufficient budget of promotions on one syntax
path is `L + (L+1) N`.

Use [bounded promotion](promote.md#6-termination-and-scope)
and [the finite unary calculation](colours.md#6-the-finite-calculation).
The search is sound by expansion and complete on
passing lists by the construction. Use zero on
rejection. On acceptance print a witness, expand
the operations and undo padding. For pure solutions
also test inhabitation of every original unknown
type, even on empty lists. Substitute the resulting
long inhabitant bodies for the spare with fresh
names. This preserves hits by monotonicity.
For open solutions use the original spare convention.

Let e be the resulting long ground-head height.
If M₀ ≥ 1 bounds the total children of one row
in the [original moves](tokens.md), the computable
sufficient bound on simultaneous local returns is

```text
q M₀ᵉ .
```

This counts even all descendants across a cut.
Take maxima over preparation choices and sum for
lists kept together. The bound is computed by
a terminating search in a different syntax. Its
size is not claimed to be practical.

## 5. Two reflections of each example

Use just one branching global y with binary f and
two unaries r,t. Other globals with no branching
slots remain available. Write L,R for the
projections and `K a` for the unary constant at a.
Take these supplies with both orientations i,j of
L,R on the last three lines.

```text
12     c v                                 v any quiet triple
 6     c D (K (c i I a)) D                 i = D,L,R     a = D,I
 2     Aᵢⱼ c = c i (K (c j D (λx.c i I (K x)))) D
 2     Xᵢⱼ c = c i (K (c j (λx.c i I (K x)) D)) D
 2     Tᵢⱼ c = c i (λx.c j D (K x)) D
```

The first two lines have at most one direction each.
The remaining lines have literal directions throughout.
The empty probe selects i. If U starts at t the probe
misses. If it starts at r the second invocation uses
D at r in A and T. In X it invokes the third call,
which starts with r set to I. For U=r the probe thus
gets i. For U=r t the t of that third call returns
the argument passed to r, which starts with the t
of the second call, a miss. This proves the condition.

### Recovering an arm removed by a pruning

Consider [the incompatible pair](previous_arm.md#why-one-more-reflection-blocks-the-reply).
On Xᴸᴿ the actual callback is `f p b`. On Tᴸᴿ the
erased callback is `f b (t b)`. The required saved
stops are (R,H,D) and (R,D,H) respectively. No
one ground expression supplied only with Y, that
actual or erased callback, the saved unaries and
b can hit on both.

Here is a local calculation exhibiting the extra
information. With a raw binary w, a previously
implemented binary d and older unaries a,u,v use

```text
M f r t = f (a (w (r (t b)) (g r)))
            (u (d (w (r (v b)) (t b)) b)).
```

The displayed g is an already supplied global,
erased inside. The roles of w,d are distinct.

| Test | w | d | a | u | v | Specialized callback |
|---|---|---|---|---|---|---|
| Xᴸᴿ inside | L | D | H | D | D | `f p b` |
| Xᴸᴿ inside | L | L | I | I | H | `f (r (t b)) (r p)` |
| Tᴸᴿ before | R | L | I | I | D | `f (g r) (t b)` |

Both X calls hit, the second by the return from R
through L. T gives `g I`. Keep w, replace d by the
empty probe and a,u,v by I. On X the common tree
is `f (r (t b)) (r b)`, on dark T it is `f b (t b)`.
The two requested stops now both give p. Ignoring
the replacement of d loses the first X test.
Forcing w always to L loses the T test. This example
tests the local invariant, without requiring that
these three assignments be forced by an initial
matching instance.

### A boundary of the condition

There need not be one projection for all U.
For example take `Y c = c L (K (c R I D)) D`.
The empty probe selects L and the r probe selects R.
Our condition fails at this single variable pair.
The earlier [marked position argument](arm_tags.md#4-two-finite-tests)
handles this supply in isolation. Failure here gives
no obstruction to a solution of the matching problem.

## 6. Checks

Run from the repository root

```sh
python3 -B experiments/closed_children_overnight/j_five/common_arm.py
```

The [program](common_arm.py) gives these counts.

* On the 18 one-direction supplies and one orientation
  each of A,X,T it checks the tagged shapes, 1,992
  successful inside prunings reaching f and 259 early
  main successes. There are 14,228 comparisons of saved
  and fresh inside tests. All 140 inside and eight
  shifted off-arm replies hit on the common tree.
  Twelve fail on the actual pruning.
* On all 24 supplies and the [344 before and 150
  inside tables](asymmetric.md#8-reproduction-and-limits)
  it checks 11,856 original applications. It checks
  the double operation on 1,051 before and 465 inside
  successes with their own tree, and the split
  on the other 50 before successes.
* The three assignments above give 21 comparisons
  including the forced saved stops and seven products
  at J, four positive and three negative. Single rows
  use typed long normalization, the three-value observer
  and head reduction. Products use long normalization.

These finite checks test the local facts. They do
not implement the general search, and there is no
Lean verification or independent review of this draft.
