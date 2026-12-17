# Two before inputs and arbitrarily many inside inputs

**Ordinary proof on the draft branch.** Take the fixed
target `J = λg.g (λx.x)` and unknowns of order at most five.
The following test on a prepared list gives a computable
sufficient bound on simultaneous local returns.

* At most two different erased inputs occur **before**.
* No ground expression in the globals, the spare and two
  fresh ground holes returns opposite holes on those inputs.

There is **no test on the inside inputs**, including their
number or how a proposed separator behaves on them. Each
global can take several callbacks. Each callback can bind
any finite number of slots of arbitrary ground arities.
The body can copy all these variables. In particular one
can use this test with more than [three inputs in total](three_inputs.md)
and outside the [one branching slot](duo.md) and
[two slot](twoslots.md) type conditions.

The key observation concerns a call that keeps both before
inputs in the same child. If they need different projections
there, either we can remove one before input, or we can
**build the excluded separator**. For the latter construction
use the *union* of the erased callback trees. Simply following
one path can destroy a return through a different arm or
another callback.

This uses the results on [common quiet tests](probes.md),
[sparse moves](sparse.md), [moving a class inside](three_inputs.md),
[unary parameters](colours.md) and [bounded promotions](promote.md).
There are [small checks](union_probe.py). It has no Lean
verification or independent review. The two hypotheses
are sufficient. Section 6 describes the limit of the argument.

## 1. Conventions

Use one atom o of order one, arrow order the maximum
of one plus domain order and codomain order, long
forms, αβη equality and simultaneous capture-free
substitution. Write `S = o → o`, `I = λx:o.x`, `g : S → o`.
J has order four. Use the [finite preparation](rows.md#3-removing-nesting-from-the-input)
including nested occurrences and the [spare and pure
inhabitation conventions](uniform.md#1-scope-and-the-spare).
In one list, seek a single ground body over the unknown's
leading parameters, called globals, and a spare b. The
body cannot use g or p. A before request supplies the
globals over b,g and asks for g I. An inside request
supplies them over b,p and asks for p. Leave the latter
inside. Erase g to `λh.b` and normalize to obtain a dark
input d. Test α-identity component by component.

Write Q for the before classes grouped by d and R for all
inside rows at the current cut. R uses the original inside
inputs and the d from before. Each can occur on many rows.
A global has form

```text
y : C₁ → ... → Cₖ → o
Cᵢ = B₁ → ... → Bₘ → o     Bⱼ = oˢʲ → o .
```

Each callback i has its own list, possibly empty.
A local of type Bⱼ is given a projection or a miss D
(constant b) before. These are called quiet entries.
Inside allow also a hit H (constant p). A ground local
admits no projection. Use the [substitution order](rows.md#1-terms-and-levels)
including the inside shift at before level. D is least,
H is greatest inside. On each class the earlier quiet
assignments will be identical. This holds initially.

A separator is tested on d with its two holes free.
The only possible ground long results are b and the two
holes. One can decide existence by the [inside calculation](cuts.md#1-a-fixed-finite-family-of-global-tests)
based on Padovani's cellularization. At each input put p
in its desired hole and b in the other. Require p on both
rows. A miss on even one input does not separate.

## 2. One step preserving both classes

Start with any successful body. When a global head or
different children supply the surviving g on different
classes, use an ordinary step. More precisely, if **any**
class finishes at the head, or the continuing classes
split, every child gets strictly fewer before classes.
We can keep the whole fresh block in each child in this
case. For inside tests use the usual positive moves.
Local projections simply select children.

Consider instead a global step preserving both classes
in the same argument i. Use [the class construction](three_inputs.md#1-exact-problem-and-measure).
On each class the supplying site is common. Erase all
other g's for this step. In particular y and all other
arguments are dark. On a class a the erased y is the
y-component of dₐ. Take all positive inside tests of
the erased callbacks, as well as a common quiet tuple
δₐ in i. The [applied-subterm lemma](sparse.md#3-one-test-for-a-surviving-application)
gives sufficiency, including uses in the arguments of
another call. The original children satisfy the tests.
The same argument works for just one continuing class.

For each member of a, normalize callback i leaving
its fresh slots free. With the quiet tuple, follow
projections down to g and then under it to its bound x.
Record the **first** reading of each slot along that
whole path, with its direction.

* The list ρₐ up to g is common. It follows the erased
  tree to its b leaf. Every visited head must project.
* Keep also every slot used after g on at least one
  member. Its direction is common since δₐ was common.
  Drop all other entries of δₐ to D.

Use δₐ for this trimmed tuple from now on. The tuple still
works on the original arguments. A hit there implies
a hit at the old tuple by monotonicity, so the strengthened
test is sufficient too. In the erased trees delete repeated
reads on each path by taking the direction already selected
there. This pruning preserves every inside test at a fixed
assignment, including constant hits and misses. It terminates
because the starting trees are finite. The paths ρₐ are
now literal paths in the pruned trees.
## 3. Removing one class

Suppose a letter `f ↦ j` in ρₐ is absent from the
other class's δ. Retain the full block at this step.
In the child, call the new collection of all inside
tests R′, including those from both classes. Solve
these two problems.

* A keeps a and all of R′.
* B keeps the other class and all of R′. Add one inside
  row on dₐ with a's quiet local entries except that
  f becomes H.

The original child solves both. On the added test
the first f is reached before g, so erasing g and
hitting at f returns p. For reconstruction replace
f throughout B by

```text
λz₁ ... zₛ. f z₁ ... z_{j−1} A z_{j+1} ... zₛ .
```

Use fresh z and keep f free in A. The other class
misses or takes a different arm. On R′ this preserves
or improves f. On a, f now gives the constant g I.
Substitute g I for p in the added test and restore
the globals by monotonicity. This proves success for
all members of a including under binders and copying.

Equivalently, use the [extra unary version](sites.md#2-marking-and-moving-a-set-of-requests-inside).
In B use `u b` at arm j of each application of f.
Give u a miss on the retained class and a hit on R′
and the added dark row, leaving f itself quiet on
that row. The new body with u is a witness on these
tests. Solve this version recursively and implement
u by `λz.A`. It uses one fixed operation with two
recursive holes and no additional promotion.
This is the version used for the syntax count.

Hence it suffices to treat steps where **every
letter of either ρ is in both trimmed tuples**.

## 4. The union probe

Until the first loss of a class assume the only
earlier locals are unary or ground. We maintain
this by section 5. The same reasoning works for
older slots with a single common direction wherever
they project. Index the two classes by 1,2.

**Common heads.** For each callback separately,
the two pruned erased trees agree on their next
head at every common address where neither tree
has stopped at b. Indeed, if they disagree, set
each older local to its common projection if any,
otherwise D. This changes some D's to projections.
On either input it leaves unchanged all the old
non-b heads and their addresses. To see this,
normalize first with the older locals free.
The old assignments simply cut to b at some
occurrences instead of selecting a child.
Pruning of repeated reads respects these cuts.

Apply the written callback in this common older
assignment. Give the slots on the shared address
their indicated projections. At the first two
different heads use constants returning different
holes. Neither head occurred earlier on the path
after pruning, and the previous directions realize
all deleted repeats. Use D elsewhere. This is
a ground query in the globals, b and the holes
returning opposite holes. The hypothesis excludes
it. This proof works also when a different head
is a ground slot.

**Common extension.** In each callback take the
union of the two pruned trees, extending a b by
the other tree and taking the common head and
the unions of corresponding children otherwise.
Read the result as a literal first-order callback,
abstracted over its own slots. For either class,
replacing any b by a subtree can only add positive
inside tests. In i the paths ρ₁ and ρ₂ are prefix
comparable. At every shared nonterminal head
they read the same direction by section 3.
Thus the longer path ends at b in the union, and
**both** quiet tuples follow all of that path.

Suppose some slot f projects to distinct arms j₁
and j₂ in the two trimmed tuples. It cannot occur
on the longer path. In the active union tree replace
the b at its end by

```text
f t₁ ... tₛ     with t_{j₁} = z₁, t_{j₂} = z₂
                 and all remaining arguments b.
```

Use the unchanged unions in the other callbacks.
Apply the global y to this tuple. On class a put
g I for zₐ and b for the other hole. Every required
positive inside test of the callbacks still holds.
In i the quiet continuation reaches g I by the
longer path and f. By sufficiency, the dark y
returns g I. With the holes free the ground
normal form could only be b, z₁ or z₂. It must
therefore have been zₐ. This is the forbidden
separator.

In particular the proof did not ask the two
different directions to occur before g. Both
may first be needed **under** g. The probe
inserts a new answer at an earlier place, while
protecting all side tests in the union.

## 5. Counting and deciding

At a step with one class, or a step keeping both
classes to which section 3 does not apply, the
trimmed projections agree wherever defined.
Use [the unary construction](colours.md#2-reducing-a-fresh-slot-to-unary-inputs)
with one preferred direction per slot. Here is
the specialization.

In the continuing child take an answer T on just
its inside tests. The old child shows existence.
For a slot f with a prescribed direction j expose

```text
v_f = λz.f T ... T z T ... T     (z at arm j).
```

Use `v_f zⱼ` in place of each application `f z₁ ... zₛ`
in the recursive witness. Give v_f the identity before
at projection j and D at D. Inside, at direction j
take identity, at a different projection or H take
a hit, and at D take a miss. These entries have
the indicated implementations and the substituted
f dominates the old f on the required tests.
With no prescribed direction replace the whole
application by `v b` for `v = λz.T`, promised D
before and H inside. This covers ground slots too.
All these replacements work by comparison on
arbitrary arguments. Keep the old unary names.
Specializing the substituted written body to prove
coverage passes only these promised entries to it.

T and the other, inside-only children have
[bounded descriptions apart from older unary words](colours.md#3-a-finite-list-of-operations-for-the-syntax).
After retaining any full block, count it among the
globals of the finite vocabulary in this argument.
There are finitely many possible supplies for it.
No comparison of two erased before inputs will be
needed again once only one class remains.

This is an existence induction on the number of
classes and then global depth of the witness,
counting the original globals at cost one and
locals at zero. At a continuing unary replacement
the substituted witness does not increase the
child's depth. At a strict loss no depth estimate
is needed. Leading local heads either select
children or discharge a hit, so they can also be
handled by a final induction on syntax size.
For no before classes use the inside construction
directly. Promotions retaining full blocks cost
at most **two** along a syntax path. A loss at
the ordinary step or immediately in section 3
pays for each. A finite library includes the
operation implementing u from A. It does not
expand A separately at every use in the search.

Apply [the bounded promotion lemma](promote.md#6-termination-and-scope)
with budget two. This terminates independently
of the number of generated inside rows. On
rejection return zero. Otherwise print a witness,
or enumerate fairly after the positive decision.
Expand all implementations, replace the spare
in the pure case, and normalize. With h the long
ground head depth and M at least one bounding
tests per row per child in the [original menus](tokens.md#2-a-smaller-kind-of-move),
a sufficient simultaneous return bound is

```text
(q+r) M^h
```

for the q original before requests and r initial
inside rows, **before grouping**. Completeness
of those menus gives the derivation. Its row
counts grow by at most M per step. Apply the
[finite input reduction](rows.md#3-removing-nesting-from-the-input)
across the prepared alternatives.

## 6. Two checks and a limit

Let L,R be the binary projections, K t a constant
function at t, and D a miss of the required arity.
Use globals y,c,d with types

```text
P = o → o → o      C = P → P → S → o     E = S → o
y : C → E → o      c : C                 d : E .
```

The unknown `λy c d. y c d` has order five. On both
requests supply `d v = v b`. On the first request use

```text
y c d   = c L L I
c w f r = w (g (λx.r (f x b))) b .
```

On the second use

```text
y c d   = c L D (K (c L R (λx.c R D (K (d (K x))))))
c w f r = w (r (g (λx.f b x))) (r b) .
```

Both give g I. The trimmed tuples are `(L,L,I)`
and `(L,R,I)`. The early paths are `wL` and
`wL,r`. The union probe takes

```text
c w f r = w (r (f z₁ z₂)) (r b) .
```

It returns z₁ and z₂ respectively. Dropping the
outer r on the left, dropping `r b` on the right,
or setting d constantly to b **each** loses z₂.
This example demonstrates the separator alternative,
so it lies outside the theorem.

**What changes at three classes.** Modify [the earlier silent
selector example](silent.md) so the third class needs r
under g. Use globals
`y : (P → S → o) → o` and `e : P → S → o`.
Take `λy e.y e` on these supplies.

| Class | y c | e f r | Trimmed tuple | Early |
|---|---|---|---|---|
| A | `c L D` | `g (λx.f x b)` | L,D | empty |
| B | `c D (K (c R I))` | `r (g (λx.f b x))` | R,I | r |
| T | `c D I` | `g (λx.r x)` | D,I | empty |

All give g I. A and B need opposite directions
of f only under g. B needs r early, and A lacks
r. With just A,B one can move B by section 3.
For example `λf r.e f (K (e f r))` works in
place of e as argument to y on both. It loses T,
where r has to return x. No other direction is
early. This refutes a direct inference from
failure of the exclusive early move to simultaneous
prefix agreement on every pair.

Here **no pair admits a separator**. We include
the proof to cover unrestricted queries with
nested y. For A versus either of the others
relate ground answers b,z₁,z₂ except for the
two ordered pairs of opposite holes. At arrows
relate expressions taking related arguments to
related answers. Use terms over b and the two
holes. Variables given related assignments,
the shared ground names, application and abstraction
preserve this relation, by structural induction.
The dark e on A always gives b. For y use
related callbacks. On A the arguments L,D are
related respectively to D and to any unary
function on the other side. So these y are
related too.

For T versus B use the same argument with
the ground relation `b ≤ t` and `zᵢ ≤ zᵢ`.
The dark e on T is constantly b. For related
callbacks c,c′, if `c D I` gives a hole, so
does `c′ D I` with the very same result.
Normalize c′ with the slots free. The path
must consist solely of r's ending at that
hole. Hence `c′ R I` and `c′ D (K (c′ R I))`
also give the hole. This proves the claim for y.
There is no contradiction with [the three-input
theorem](three_inputs.md). That proof uses further
information about inside rows.

**Reproduce** from this directory with
`python3 -B union_probe.py`. It checks the two
displays by typed normalization, including the
failed changes and repeated reads. It also runs
the [285-table calculation](catalogue.md) at
one binary and one unary slot. Among 504 successful
supply and callback pairs first needing f under g,
pair each left choice with each right choice.
Of 63,504 pairs, 29,988 have an exclusive early
letter. In the other 33,516 the probe with the
longer r prefix returns the two desired holes,
including 612 pairs with unequal lengths.
This is a check of a finite instance of section 4.
The theorem uses the argument above for arbitrary
arities and callbacks.
