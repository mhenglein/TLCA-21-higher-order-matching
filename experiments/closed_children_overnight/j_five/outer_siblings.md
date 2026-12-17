# Change the other arguments only at storage

**Ordinary theorem for review.** Fix `J = λg.g (λx.x)`
with one atom. For two before requests and **arbitrary
inside requests**, there is a computable return bound for
this family of order-five inputs, with no test on supplies.

* A parameter may take any number of callbacks. At
  most one of them can bind more than one slot. In that
  exceptional callback at most one slot can branch.
  There is no bound on its unary or ground slots.
* Also allow all parameters binding no branching slot.

Slots have any ground arity. The exceptional callback
can differ from parameter to parameter. Either an ordinary
or an exceptional callback can carry both before requests.
For example with `P = o → o → o` and `S = o → o` the
following type of a parameter is allowed.

```text
(P → S → S → o) → (P → o) → (P → o) → S → o .
```

The result also allows any number of before requests with
**at most two different componentwise erasures**. Section 1
gives a version with more inputs and larger types, with a
condition only on before moves. We do not have an
unrestricted bound.

The [earlier test on siblings](siblings.md#inside)
can fail when a miss changes to a projection. Change
the siblings, meaning the other arguments of the head,
at the **outer call used to save a block**. Keep the real
siblings in the fresh call. To handle a single slot with
arbitrary siblings, factor the projection test into a
fixed choice and a unary guard. No block need be saved
in that case. This uses the idea of probing a coordinate
from the project's [one-operation proof](../../../research/stretch-operations.md).
The argument here is at J. There is no Lean verification
or independent review of the extension.

## 1. Setting and extended criterion

Use the [input and type conventions](siblings.md#1-a-test-on-the-given-inputs)
and [finite preparation](rows.md#3-removing-nesting-from-the-input).
In particular the atom o has order one, arrows have order
`max(1+domain order, range order)`, and J has order four.
Use long forms, αβη and capture-free substitution.
Seek a ground body over the unknown's leading parameters
of orders at most four (globals) and the spare b. It
cannot name g or p. Before, give inputs over b,g and
require g I with `I = λx:o.x`. Inside, give inputs over
b,p and require p. Shift before inputs by erasing g
to `λu.b`. Use the [closing and pure conventions](uniform.md#1-scope-and-the-spare).
Keep the initial inside inputs inside.

At a global y with arguments of types
`Cᵢ = B₁ → ... → Bₘ → o`, call position i active
if it alone carries the continuing before requests.
Here `Bⱼ = oˢʲ → o` and a slot branches if sⱼ ≥ 2.
Allow m = 0. The list of slots can depend on i.
Write `Y_s(c)` for a supplied y with active callback
c and siblings s. Use D for a miss at b, H for a
hit at p inside, and Πⱼ for a projection. A quiet
tuple has only misses and projections.

Here is the more general sufficient test. Use the
[before quantifiers](siblings.md#before) at each y
and possible active position i. For each subset
of requests at the current step, on each member
independently, take its dark y and any dark siblings
s, and c such that `Y_s(c)` hits before. Require
one of the following for that collection.

1. All directions first needed under g agree per
   branching slot, ignoring absences.
2. The active callback binds only one slot.
3. All siblings bind at most one slot each. For
   every member there is a met sufficient sparse
   move on Y_s whose quiet test agrees with its
   shifted tests wherever both project.

The [late-direction calculation](retry.md#1-the-finite-test)
and [finite tables](rows.md#2-computing-the-finite-data)
decide this. We give a further option in section 7.

Within an erased before class take identical earlier
quiet entries and the [common source and quiet test](probes.md#1-erasure-and-common-before-tests).
In using the test for classes require the same dark
siblings and one common met quiet test on the open
active callbacks of the class with all their shifted
positives. Require identical pruned erased trees
within the class. In 3 require a common met move
with the stated agreement. These are finite checks
using pruned trees and their erasures. In 1 take the union of all late requirements
within the class. A common met quiet test is available
for every class generated from an actual witness by
the common-source argument. One can always elect to
use requests separately.

For the family in the introduction, an active
callback with several slots has all the others
of size at most one. If 1 fails, its single
branching slot must be needed under g on both
classes. The common quiet entry for this slot in
each class has the recorded direction. No member
of that class can read the slot before g. The
early path is common by erasure. Thus on each class
the path up to g uses only unaries. On the shift
every hit stops at one of these with H. These
stops with their earlier projections imply every
shifted test, so 3 holds. When the active position
is one of the other callbacks use 1 or 2.

## 2. A projection with a unary guard

Keep [the distinction between written and implemented
locals](ray.md#4-the-invariant-at-a-cut). Older physical
variables are unary or belong to blocks already retained
at their real arities. Treat the latter as extra globals,
with their actual assignments. There may be arbitrarily
many old unary names. At every test the implementation of
each written variable dominates its promised entry, also
on shifting before. Use only the promised entries when
examining the original written term.

Here is a useful way to use a ground query P on k
holes depending on the physical context **above**
a step. The relevant demands are all inside. At a
before request use its erasure with quiet old data.
A demand there can require a specified projection.
At an already inside row it can suffice to return p
or **any** hole. The latter condition is just a
hit when all the holes are p. More generally one can
ask for any positive ground tests with b,p assignments
to the holes. Assume some P meets the demands.

Put

```text
G(z)       = P(z,...,z)
P₀(z₁,...,zₖ) = P(z₁,...,zₖ) with every old unary name set to I .
```

Then `G(P₀(z₁,...,zₖ))` meets the same demands.
To see this, supply the globals and earlier full
blocks, leaving the unary names and holes free.
The normal form is a word of unaries on a hole,
b or p. If any of the old entries cuts the word
to a constant, G returns that constant. Otherwise
it keeps the endpoint of P₀. This proves the exact
equality inside. On a required dark projection,
both G and P₀ have their required transmission,
which persists on restoring g. A hole selected
after erasure could not have been exposed by
cutting off a rigid g.

Use **one fixed query** on the globals and retained
blocks for P₀, and pass G as **one unary name**.
For precision first replace P by a solution of the
[inside synthesis problem](cuts.md#2-a-finite-obstruction)
on its required positive rows, with the holes as
extra ground locals. This has [bounded shape apart
from words](colours.md#3-a-finite-list-of-operations-for-the-syntax).
The remaining row data are finite up to the bound
on retained blocks. Deleting those word places to
compute P₀ gives a fixed query from a finite list.
G has only the allowed places for older words. In
particular an arbitrary earlier name need not be
passed as a new binary parameter. Before comparisons
for G and P₀ need only their positive promises at
the erasures.

## 3. Any siblings when the active callback has one slot

Suppose this slot f has arity k ≥ 2. With the
actual written siblings use the query

```text
P(z₁,...,zₖ) = Y_s(λf.f z₁ ... zₖ).
```

The expression means the original y and its
written siblings, with the older implementations
inserted. It is above the fresh binding. We give
its requirements on the original entries. All
these requirements are positive. The implemented
old data therefore suffice.

* On a before request take the quiet continuation
  and trim projections unused throughout the
  class. If f must project
  to j, P selects j at that erasure. Indeed the
  callback `λf.f b ... (g I) ... b` with the hit
  at j passes the quiet test. It also passes every
  positive shifted test of c. The erased c over
  b with just f free is either b or a tree starting
  at f, and can hit only at H. By sufficiency
  the dark Y_s returns g I on the displayed
  callback. If several requests form a class
  use a member reading f for this argument. With
  the holes free the same query must therefore
  have given the j-th hole. This works
  even when f is first read under g.
* On an existing inside row if Y_s accepts a
  bottom callback use an empty list. If c is
  constant p use the test at D alone. Otherwise
  c starts at f. At this row require P with
  all holes p to hit. It does, since `λf.f p ... p`
  dominates c. Use the following smaller list
  of fresh tests. If P with free holes gives p,
  use H alone. If it returns a hole j, use H
  and Πⱼ. Indeed the pruned tree is f on
  ground leaves. In the latter case its j-th
  leaf must be p. The callback starting with f
  and having only that leaf p then succeeds
  at Y_s. In the former case even f with all
  leaves b succeeds. These give the stated
  sufficient lists on the **written** data.
* At a new shift the only possible positive test
  on c is at H. Use the separate fresh hit
  below, even if P misses there.

Choose an inside answer A on the child lists,
including the shifts. The original child gives
existence. Use section 2 and pass the following
unaries with the indicated implementations.

```text
u z      = f z ... z
vⱼ z     = f A ... A z A ... A           (z at arm j)
X z₁ ... zₖ = u (G (P₀ (v₁ z₁) ... (vₖ zₖ))) .
```

Here X replaces the written f in the continuing
body. At each required quiet projection u,G and
the indicated v transmit and P₀ chooses the right
arm. This dominates the required f, including on
shifting. At a fresh inside H, u alone gives H.
No promise on P is used in this case. At an
inside projection j, every v except vⱼ gives
p and vⱼ transmits. Whenever the original j-th
argument hits, all inputs of the factored query
therefore hit. This gives the required comparison
when c starts at f. At D there is nothing to
preserve.

In the case of a constant p, c at the promised
entry D already gives p. Thus no test at a
projection has been assumed without the needed
query. These tests preserve group compatibility. Within
one inside group the P with written siblings
can select at most one distinct hole by the
[agreement of holes](siblings.md#3-a-path-in-a-family-of-partial-applications).
This comparison uses the actual written data,
before choosing the factored implementation.
In a reserved group, a callback starting at f
requires f already at the root after erasure
on the associated before assignment. The
successful route to g can only have been cut
sooner by a constant. Thus on that assignment
f projected, and the same agreement implies the
required direction inside. On other rows use
only H or D.

In the recursive search the written slot
can be represented by X using fixed first-order
applications and new unary parameters. On the
before rows give u and the used v identity at
required projections, unused v's misses, and
use the proven promise of G. On other rows use
the actual unary entries or weaker sufficient
ones. The positive comparisons work on arbitrary
arguments and hence under binders and copying.
There is no branching slot to retain at this step.

## 4. One slot in each of the other callbacks

We prove the new part of alternative 3. For a
ground sibling use b. For a sibling taking one
slot of arity k use

```text
Dₖ = λf.f b ... b .
```

There are k copies of b. Thus D₀ is I, since
the slot itself is ground. Write Y* for y with
these fixed siblings.

**Two properties.**

1. On dark data Dₖ dominates every dark sibling
   of that type in the two-level order. At a
   projecting slot a dark tree can only give b.
   At a constant, if it uses f then Dₖ gives
   the same constant. Otherwise it gives b.
   This also holds inside.
2. Suppose that, inside, the active callback
   uses b,p and a fresh ground hole z. If Y_s
   gives z with any siblings over b,p, then Y*
   gives z on the same callback.

For 2 work over b,p,z, using the relation at
ground type that an answer z must stay z. At
arrows require related results on every pair
of related arguments. All terms in the common
supplies and the active callback preserve this
relation by induction on terms. The old sibling
and Dₖ are related. At related slot assignments,
a result z in the old sibling can only come
from a slot constantly z. Indeed the slot on
ground arguments projects or gives a constant.
A projection followed through the finite old
tree can end only at b or p. In the constant
case the related slot must return z at the
tuple of b's. Ground siblings never give z.
This proves 2 without identifying the dynamic
invocations of a callback.

### Ordinary inside groups

Use the [groups and fresh-first table](siblings.md#2-the-fresh-test-goes-first).
In one ordinary group take all pairs `Y_s(c)`
at the fixed inside input t. Slot trees for each
argument are compatible within the group. Keep
the actual siblings for the **inner** application.
The outer one will use Y*. We first handle the
case where `Y*(λf.p) = p`, using f for the whole
block.

There is a path ρ such that

* `V = positives of Tρ(p)`, taken minimally, is
  sufficient for the outer Y*, and
* at every α in V and every member, the fresh
  tests `{β | c(nρ(α,β)) = p}` suffice for its
  **actual** Y_s.

Here T follows the specified path with p off
it. The table n takes a fresh constant first,
then a saved constant, projects on agreement
and hits at different projections. Use nρ to
weaken projections outside ρ to D.

Use the [path proof](siblings.md#3-a-path-in-a-family-of-partial-applications)
with this change. At a prefix σ probe only
members whose c really follows σ to a next
slot u. When there are none stop. Otherwise
these u are the same. For such members

```text
Y_s(Tσ(u z₁ ... zₖ))
```

can only be p or a name. Indeed replacing the
holes by p improves c on that member. All named
results agree by the common-tree argument on the
siblings. If a name zⱼ occurs, extend by u at j.
Otherwise finish just before u. At each extension
at least one member selects z in the probe T
with z at the new end. Property 2 gives this
outcome at Y* too. Thus at the final path V
suffices for Y*. For the empty path this was
the assumption on Y*.

For clarity, the fresh comparison still holds
even though some **nonparticipating** member
could have failed the probe which extended σ.
Follow ρ in that member's c to its first b or
p, or to the final u. If the first cut is at
ν, the matching `Tν(b)` or `Tν(p)` dominates c
and hence succeeds at its Y_s. A member reaching
the final u succeeds on `Tρ(u b ... b)` by
the last probe. At every step before its own
cut the member participated, so its probe
returned p or the correct path name. This
is exactly the information used to choose
the fresh tests. If α follows the path up to
the cut, take the positives of the matching
callback. Earlier departures hit by n, and at
the last u the required fresh H beats the
saved D. If α departs earlier, force the fresh
slot there to be nonmissing, avoiding the arm
of α when that arm is off the path. The probe
on this member establishes sufficiency, just
as in [the fresh comparison](siblings.md#3-a-path-in-a-family-of-partial-applications).
No implication between probes of two different
partial applications is assumed.

### Before and reserved groups

Use the before path ρ of projections to g
and quiet test δ of [the aligned move](siblings.md#4-before-and-the-rows-from-its-shifts).
Use S for the prefix stops, with H at the
stop and D beyond, τ for the path projections
alone and `V = S ∪ {τ}`. The outer Y* at this
erasure accepts the same δ and S move by
property 1. Hence it accepts `Bρ(p)` inside
and V suffices there, where B has b off the
path. At both new and old shifts the global
tuple is the original erasure. Y* does not
depend on the older variables. Use the same
δ and S for the actual inner before application.
At an immediate outer shift in S take V on
the inner call. At saved δ take the fresh
shift tests S. No mismatches are needed on
immediate shifts.

For a previously shifted row the actual inner
callback c′ follows the path to a possible cut
at b or p, including the erased g at its end.
This follows by agreement with the earlier quiet
entries wherever both project. On a cut at ν
with endpoint e use the minimal positives of
`Tν(e)` for the **fresh** tests. They suffice
since that tree dominates c′ and the original
application at that inside row succeeds. The
saved test is in V or δ. Compare the two lists
up to the cut. If the fresh test leaves the
path by a different direction, the saved slot
there is the path projection or a hit, unless
an earlier hit has already stopped the comparison.
This yields H. If it leaves by H, fresh priority
gives H. A saved H earlier also works because
the fresh test passes that slot. If both tests
follow ν, the endpoint must be p. The written
entries can therefore use just the common
prefix directions and the necessary hit.
The use of p off the path here is legitimate
on **existing** rows because the auxiliary A of
the parent can hit there. It is not being used
on the immediate shifts above.

## 5. Paying for a failed empty probe

Suppose instead that for some ordinary input t

```text
Y*(λf.p) = b .
```

At every ordinary row on t the original application
succeeds. Y_s returns p on the constant-p callback
by monotonicity. On the callback constantly z it
must thus give p or z. A result z contradicts
property 2. Therefore Y_s already gives p on
the constant-b callback on **every such row**.
Use an empty list in the active child on all of
them. This pays for one ordinary placement keeping
the actual block. Use the real siblings. No
doubling is needed here.

Keep the before moves of alternative 3, the
ordinary positive tests on the other inside rows
and the shifted tests on the before assignments.
A raw step by itself might give conflicting
directions on the reserved rows. It is important
to allow for them in the count.

Specifically, end this interval. On its active
child turn **all** surviving inside rows, including
the reserved groups and immediate shifts, into
ordinary groups. Keep their old group numbers
separate and refine by the full entries of this
one new block. Start empty reserved groups. Use
the same reset at any ordinary loss of a before
request. At either reset we may simply use all
the actual positive inside tests on the written
children. At the failed probe use no tests in
the active child for the discarded rows, retaining
the necessary tests in the siblings.

A failed empty probe cannot discard a current
before erasure. At that erasure Y* passes
the before move and hence `Bρ(p)`, so the empty
probe cannot fail. During a stretch with no loss
of before requests, no new input except their
erasures can appear. Count all inside
inputs outside the **current** before erasures
during that stretch. Each failed empty probe
decreases this count, even if there were several
groups for t. This is the reason to use a fixed
Y* on every row of the same input.

## 6. The bound

Use [the descent with saved blocks](siblings.md#5-descent-and-bound).
Alternative 1 restarts on all branching slots.
Alternative 2 uses section 3 with the ordinary
positive sibling tests. At a new shift H is
sufficient, even when the same slot before took
a projection. On existing inside rows section 3
uses at most one projecting direction per group.

Alternative 3 uses section 4 unless section 5
applies. At storage only the outer call uses
the fixed siblings. Use real siblings at every
inner call, including at repeats. As in the
earlier descent, implement those real siblings
independently by inside synthesis on all their
actual positive tests and all shifted positives
on the older quiet entries. Their improvements
are harmless by the substitution order and the
erased argument lemma. The chosen V and directions
are determined by the record. Old written and
physical entries remain distinct. The recursive
body uses the implementations for all old names.
The auxiliary A for different projections answers
just the parent inside obligations. Thus on the
continuing path the ordinary groups remain
compatible, and so do the reserved groups with
their before assignments.

Let l bound the number of different inside inputs
including all the initial before erasures. Use

```text
E = q + (q+1) l .
```

There are at most E interval breaks on any path
by section 5. Use B ≥ 1 bounding the number of
assignments to any one new block. From `c₀ = r`
take `cᵢ₊₁ = B(cᵢ+2q)` as in the [group count](ray.md#5-count-and-decision).
This bounds ordinary groups by c_E. Count a finite
overestimate N of records using that many ordinary
numbers and q reserved ones. Each record specifies
the global, active position, before set and quiet
choices, before paths and the ordinary paths
or absence. Thus

```text
E + (E+1) N
```

promotions per syntax path suffice. This bounds
the physical vocabulary of globals and retained
slots, and all query libraries in section 2.
Apply [the finite calculation](promote.md#6-termination-and-scope).
For a negative decision take zero. Otherwise find
an answer by printing or fair enumeration, expand,
substitute the spare in the pure case and normalize.
For long ground head depth h and M ≥ 1 bounding
the [original number of tests per row per child](tokens.md#2-a-smaller-kind-of-move),
`(q+r) M^h` simultaneous local returns suffice
by completeness of those moves. Count original
requests before grouping. Take the finite
alternatives of the input reduction as usual.

## 7. A test with larger siblings

Here is a further sufficient alternative to 3.
Keep its agreement on the before moves. For this
collection of before data find fixed terms for
the outer siblings, using the globals and b alone.
On each input they determine a partial application
Y*. Require two properties.

1. At each erasure used before the same move δ,S
   from section 4 suffices for Y* before.
2. At every inside input t and every path σ including
   the empty path, if **some** sibling values over b,p
   make `Y_s(Tσ(z)) = z` then `Y*(Tσ(p)) = p`.

These are the only properties of the outer replacement
used in sections 4–6. In particular it is enough to
hit on the artificial inside test. If the empty probe
does fail, property 2 still justifies section 5.

To decide this test guess denotable **lower bounds**
on the siblings per input, dark on before erasures.
Check both properties at these guesses using the
finite tables. For each sibling separately impose all
positive tests of its guessed values on the sought
term at the given inputs. This is [inside synthesis](cuts.md#2-a-finite-obstruction)
with a bounded block, using Padovani's projection
result as in that argument. At the erasures the
[erased argument lemma](sparse.md#1-inside-observations-of-an-erased-argument)
transfers the comparison before. Any realizing
term can only improve the two conclusions. Conversely
terms witnessing the test supply exact guesses.
Keep one fixed choice from each positive test.

One can additionally allow a different global
with the same active type for Y* if it meets
the two displayed conclusions for the original
data. Its own siblings are the ones to synthesize.
This still gives finitely many choices and one
outer promotion. Include the choice in the
record. At later uses the stored assignments are
all that matter.

## 8. Examples and checks

In the [earlier failing example](siblings.md#6-why-the-two-changes-differ)
take `P = o → o → o` and

```text
y c d = c (λl r.d l)      c : P → o       d : o → o .
```

Use d = I at the outer call. The saved slot now
takes the left projection even if the earlier
sibling was constantly b. At a later fresh L
it transmits, so the later `λf.f p b` succeeds.
When the earlier d is a miss and c is constant
p, retaining that miss at the fresh inner call
is safe.

For a larger active callback take the parameter
type from the introduction. A before pair can
supply

```text
y c d e u = c L (λz.d (K₂ z)) (λz.e (K₂ (u z)))
y c d e u = c R (λz.e (K₂ z)) (λz.d (K₂ (u z)))
```

where `K₂ z = λl r.z`. Use `d f = e f = f b b`,
u = I and supply c by

```text
c f s t = s (g (λx.t (f x b)))      on the first
c f s t = t (g (λx.s (f b x)))      on the second .
```

Both succeed. The directions at f are opposed
under g. In an inside test a sibling `d f = b`
can cut the first unary slot to a miss. Replacing
d at storage restores transmission through it.
Keeping the actual sibling at the fresh call
allows an earlier constant p to stop that row.

The one-slot hypothesis on the fixed dummy is
substantive. A sibling with **two ground slots**
can select either of two independent holes. No
fixed dark value can preserve both transmissions
at the same input. This only limits the simple
replacement. For example in section 7 one may
pick its direction to suit the particular probe.
The outstanding case includes incompatible
choices in the other arguments when an active
callback needs several slots.

Run `python3 -B outer_siblings.py` for typed
controls and finite comparisons. These include
an old-unary hit lost on deleting the guard,
the two-hole obstruction, and the use of different
outer and inner applications in the ordinary
group proof. The checks concern the construction,
without searching for a smallest answer.
