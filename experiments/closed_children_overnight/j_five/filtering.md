# Testing the first slot before saving a pair

**Ordinary decision theorem for review.** At
`J = λg.g (λx.x)` with order-five unknowns we can allow
arbitrarily many requests and a single callback with two
functional slots per higher parameter, subject to one
test. The slots can **both branch**, with different
positive arities. In either reading order, if a branching
slot can transmit a ground hole after the other slot,
require that it can transmit a hole on its own. The
two transmitted indices can be different.

With a binary and a unary slot the test admits **277
of the 285** [joint productive dark tables](catalogue.md)
in arbitrary combinations. This includes all 170 with
a forced change of branch. It permits both slots to be
needed when g comes first. The
[229-table argument](anchor.md) uses only a replacement
by operations with unary interfaces. Here we allow a
bounded number of steps retaining a pair at full
arity. There is no contradiction with the converse for
that more restricted form of replacement.

The first part separates requests using the **root and
the direction** of a callback. A direction contrary to
an available probe can force part of the work into a
different argument. With no such separation the same
test changes an off-path return into a hit at the first
slot. At this point it matters that the saved and fresh
calls use **different** expressions on a change of
direction. We give the exact expressions and the
proof of repeated use. [Checks](filtering.py) include
a loss on each of three simplifications.

This is a draft for [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).
The eight remaining tables fail the simple test. The
general computable bound on simultaneous local returns
is still open here. No Lean verification or independent
review of this argument is claimed.

## 1. Scope and probes

Work over one atom o of order one with arrow order
`max(1+domain order, range order)`. Use long forms, αβη
conversion and simultaneous substitution avoiding
capture. Write `Bₛ = oˢ → o` for s ground arguments,
`S = B₁`, `I = λx:o.x` and `g : S → o`. J has order four.
Use [finite preparation](rows.md#3-removing-nesting-from-the-input)
for repeated and nested occurrences. One list asks for
a common ground answer on the leading parameters
(globals) of one unknown and a spare b. It cannot write
g or p. Before, supply the globals over b,g and require
`g I`. Inside, supply them over b,p and require p.
Convert any **initial** inside test into a before one
by substituting g I for p. The old ground form was b
or p. Write q for the number of resulting before tests.
The erasures d of these inputs replace g by `λv.b`.
They are the only global tuples needed for later
inside rows. Use the [open and pure conventions](uniform.md#1-scope-and-the-spare).

Require that each global binding a branching local
(some slot of arity at least two) take a single
argument of the form

```text
y : C → o        C = Bₛ → Bₜ → o         s,t ≥ 1 .
```

A global with just one such slot can also add an
ignored unary slot [by padding](bare.md#1-the-test-at-an-application).
Other globals may have several callbacks with just
unary and ground slots. C has order three and y
order four. A supplied value Y of y on d is dark,
with only b free. If it is constantly b there is
no successful call using it as a dark head. Otherwise
its long body starts with its argument c and so it
sends a constant callback to its value.

A slot value is D (constant b), H (constant p inside,
g I before), or a projection Πⱼ. A pair with no H is
quiet. Shifting a before test inside erases g.
Use the [positive order](rows.md#1-terms-and-levels)
including this shift. D is least, H is greatest
inside. Specializations and improvements below are
on denotable values only.

**Test.** For either ordering write f,r for the first
and second slot in that order, with arities s,t after
renaming. Keep the actual arguments of c in their
declared positions throughout. Make these probes on
distinct fresh ground holes.

```text
Pᵣ(z)  = Y (λf r.r z₁ ... zₜ)
Qᵣ(z)  = Y (λf r.f (r z₁ ... zₜ) ... (r z₁ ... zₜ)).
```

A probe gives b or one hole. When t ≥ 2 and Qᵣ gives
a hole, require Pᵣ to give some hole. Do this at
**each** y and d. This finite test uses the actual
supplies. Equivalent tests use p on one hole at a time.
Use I in place of Pᵣ as the preferred selector when t = 1.
A unary slot always keeps its input in the constructions.

### A wider choice of selectors

Here is the property of the probes used in the proof.
For each slot r choose one ground expression Lᵣ on t
holes over the globals and b.

* On d where Pᵣ or Qᵣ selects a hole, Lᵣ selects some
  hole.
* If the argument supplied to r at the open head of
  Y is a **literal projection**, Lᵣ selects that index.
  One can test for this with
  `λf r.g (λx.r b ... x ... b)` at Y, varying the
  position of x.

For the literal test, the other possible heads of a
slot body are b or the callback. The latter becomes
g-headed in this test and cannot transmit x. A
literal projection at the head forces Pᵣ to choose that
index. So the simple test just uses Pᵣ itself for
Lᵣ at a branching slot, and I at a unary one.
The wider test is effective by the
[ground query calculation](cuts.md#1-a-fixed-finite-family-of-global-tests)
based on Padovani's cellularization. In particular the
same expression must work on all the indicated inputs.
Make the choices once before searching. We use them
as fixed terms in the construction.

## 2. Which directions matter?

At a call with before requests still present, follow
the [sparse moves](sparse.md#2-the-finite-menu) of
a successful written answer. At this cut a local
already in scope is quiet before and may also hit
inside. Keep old inside entries on descent. On each
before request tag the appearances of g from the head
and from its arguments separately. Exactly one tag
survives in g I, since identifying rigid heads
preserves the long form. Erase the others. If the
source lies at the head the arguments need only
inside tests by the [erased argument lemma](sparse.md#1-inside-observations-of-an-erased-argument).
This gives fewer before requests on each child of
a one-argument call if even one such source occurs.
We may retain the full pair then.

Otherwise use Y dark on all these requests.
The before argument c is the original written
abstraction specialized at the before inputs and old
local assignments. An inside c similarly uses the
current inside assignment. For each successful
before call take a sufficient move met by c.
It needs a quiet pair δ on which c succeeds before.
Without this requirement all of c could be erased.
The remaining requirements are positive shifted tests
of c. We may always take **all** its minimal shifted
positives, since they imply every positive by
monotonicity. For a fixed success the path on δ is
intrinsic by the [two endpoints argument](retry.md#2-the-projection-is-intrinsic-to-the-call).

Normalize c with both its slots free. On δ, follow
projections to g, then under g to the bound x.
A constant would prevent reaching x on this quiet path.
We can work with paths querying a slot just once, taking
the earlier selected arm on a repeated query. This
also covers an earlier query above g and a repeat under
it. Inside the same convention works, since a constant
would have stopped at its first query.

* With g at the root, each slot used must have a
  literal projection at the head of Y as in section 1.
  Take those projections and misses elsewhere for δ.
  This is sufficient even for another callback passing
  that quiet test, since the actual slot arguments
  supplied at the head improve these values. No
  shift is needed.
* With f at the root take j from its projection on
  δ. Then P_f has **some** direction. Replace g by
  `λv.p` in the successful conversion. Giving f only
  p children improves the resulting tree inside.
  Therefore Y accepts this last callback, so P_f must
  select a hole.
* If r is used at k on the quiet path after f,
  **Qᵣ selects k**, even if r is first needed under g.
  To prove this take an f-rooted callback with r at
  every arm. Give each r just b children except for
  g I in position k on arm j. It passes δ. Every
  positive of the old shifted tree has f hitting or
  f projecting and r hitting. The new callback
  passes all of these. By sufficiency Y returns g I.
  Replace this single ground leaf g I by p. The result
  is p, since the answer with the leaf left free was
  b or that leaf. Raise every f arm to the same
  r tree with its k-th entry p. This proves the claim.

In particular a used slot never lacks a selector on
the quiet path. A slot other than the root may need
a **different** direction from its selector. On a
quiet test unused projections may be kept for the
argument at Y. There is no need for the written
body to be promised them. See section 5.

## 3. A test which separates requests

Use `Kₛ u` for the s-ary constant at u.
The following definition for slot i, written f with
arity s, also applies with the roles reversed. Define

```text
e_f(u,z) = c (Kₛ u) (Kₜ z)
t_k(w,z) = L_f(w,...,w,z,w,...,w)                 z in position k
T_f(f,W) = λz₁ ... zₛ. f t′₁ ... t′ₛ
t′ₖ      = t_k(e_f(Wₖ,zₖ),zₖ).
```

Use a separate copy of c in e_f. At before applications
we only need its erasure. On any required evaluation
with f at the root of c, e_f selects u. With r at the
root it selects z. On erasing an initial g it is
constantly b. For a unary slot use just f. Constants
at f are always retained. On a projection k the effect
is as follows.

| Case | Resulting slot |
|---|---|
| L_f chooses k | Πₖ |
| L_f chooses a different index, c starts with f | constant at Wₖ |
| L_f chooses a different index, c starts with r | Πₖ |
| L_f misses | D |

An erased leading g and a different index can give D.
We never need this projection in that case. The displayed
calculation uses no branch on the syntax of c.

**Split.** Suppose some c starts with f, with its quiet
direction different from the choice of L_f. Use T at
this slot alone and set

```text
Wₖ = c Πₖ r
Y (λf r. c (T_f(f,W)) r).
```

Give each Wₖ its own copy of c. Call the final displayed
copy the main one. All copies are bound by the same
actual arguments as indicated, with fresh names.

Inside, if L_f projects, every positive test of c
is preserved. A hit on a projection of f is unchanged
or gives back the original answer as a constant
when f is first. For an r root, the change can
matter only if L_f misses. When the direct probe
of f misses the root cannot be f. When the probe
through r misses we need a little care. The following
statement, also used below, is sufficient.

> For an r-rooted inside success when the probe
> through r to f misses, there is a sufficient list
> of actual positive tests using **no projection**
> at f.

Indeed use the word proof of section 6 with r first.
Its endpoint is b. Use the prefix through the first
constant p. The same list proves the split preserves
the inside success. Thus the claim about *every*
positive applies when L_f has a direction. When
it misses, it suffices to preserve this list. On
shifting a **before** success, a positive involving
a projecting f must have a hit at r. Only these
two slots can supply p. If L_f
misses the shifted callback cannot start with f.
Its r hit therefore still suffices. For a constant
callback no choice of slots is needed.

On each before request carry g only in the following
one copy of c. Erase g in all the other copies,
including e_f.

* When c starts with f and its quiet direction k
  differs from the preferred one, keep g only in
  Wₖ. At δ the erased main copy still starts with
  f. The replacement at this slot is constant at
  the original quiet result g I.
* Otherwise keep g only in the main copy. For a
  leading g each needed f projection agrees with
  the selector. For an r root, a needed projection
  of f is retained by the choice of the selector
  and the action of e_f. For an f root the selected
  arm agrees. Thus the quiet hit survives.

The shifted tests above and this quiet comparison
prove all the before successes with their indicated
erasures. Consequently if at least two different
copies keep g across the before requests, **every
child has fewer before requests**. To see this as
syntax, take a fixed operation over y and L_f. Give
it a main argument of type C, one argument
abstracted over r for each Wₖ and a binary operation
e_f on ground arguments. It has order four. It uses
the displayed formula internally. The sparse moves
at this operation send each before requirement only
to its designated copy. All other copies are erased
and need just inside tests. They can be restored
at reconstruction. Any retained slots in these
children cost one promotion on that branch.

If all before requests would keep g in the
same Wₖ, use the **literal** Πₖ for L_f at this
step and go straight to storage. All before
callbacks then start with f, so no literal
test for a leading g has to be preserved at
this step. The new selector is available on
every inside input. This accounts for every
case in which a split would not reduce the
number of before requests.

After this reduction, for the storage case we have
the property

> Whenever a before callback starts with a slot,
> its quiet projection there agrees with the selector.

This is a statement about the first slot alone.

## 4. Saving a pair and using it again

Use the [two descriptions of a variable](ray.md#4-the-invariant-at-a-cut).
A written variable has a promised assignment on each
request of the original body. An implementation in
the new term dominates that assignment, including
on shifting. At a new record we use

```text
y (λF R. y (λf r. N))
```

and retain the actual pair F,R. On the same record
again we use only `y (λf r.N)`. Here is the wiring of
the slots passed to the written body in N. Write
A for an inside answer on the existing parent rows,
before either new application. Use b on empty lists.
Use the following two versions of T in **each** slot.

* For the **saved** first variable use
  `F* = T_f(F,W)` at placement, with every
  `Wₖ = R A ... A`. For R* use the symmetric formula
  with F and A. Keep these definitions at repeats.
* For the **fresh** first variable use
  `f* = T_f(f,W)`, with every `Wₖ = c f r`.
  Use this same ground backup for r*. We need
  only the positive inside tests of c on that
  fresh pair. Each use can have its own backup.

The root probes e in these definitions are for
the original callback, with the older written
entries, at placement or the present call
respectively. A hit is sufficient for a projection
inside. Use the following fresh unary names at
each slot.

```text
u z    = f* z ... z
vᵢ z   = f* A ... A z A ... A                 z at i
X      = λz₁ ... zₛ.u (F* (v₁ z₁) ... (vₛ zₛ)).
```

Use the analogous Z for the other slot. Here A
in the unary names is from the **current** parent.
The body in N receives X,Z in place of the original
f,r. Only unary names need cross from the fresh
block. Write α for a raw saved assignment and β
for a raw fresh one. The effect at one slot after
T is

1. A fresh constant gives that constant.
2. Otherwise a saved constant gives that constant.
3. Equal projections give that projection.
4. Different projections give the constant at A.

We use 4 for a hit only at an **existing** inside
row. At a shift directly from before the answer
A can be b. In particular on the diagonal of
identical quiet choices we keep every needed
projection. The first line is important even
when the saved value misses.

### Availability of the auxiliaries

These are terms in the positive language. They
require no access to a surviving g. Inside synthesis
provides A, the fresh backup and e at all the
current assignments. More explicitly, impose

* p on each current parent inside row for A,
* p on every positive test of the original c on
  an existing row or on the erasure of a before
  request, with its two fresh slots supplied,
* for e the two ground-hole tests giving its
  projections at the same parent assignments,
  also a constant hit when its value is p.

For the second and third bullets use the written
older assignments for determining the tests and
actual older variables in the implementation.
The original parent, callback and displayed probe
with the earlier implementations witness existence.
This uses monotonicity at higher types and the
shift. A projection forced on a dark input is the
actual projection, which persists on restoring g.
On an existing inside row the implementation may
improve it to a hit. We use only lower promises.
No new recursive copy of c is needed in a backup.

The [inside synthesis](cuts.md#2-a-finite-obstruction)
may use old raw variables and, for the new backup,
the raw pair, as well as older unary names. For
any bound on retained pairs these terms have a
[finite list of shapes up to words of older unary
names](colours.md#3-a-finite-list-of-operations-for-the-syntax).
All data other than those unary assignments have
boundedly many entries. A query or non-unary step
needed on an inside branch reduces the number
of different remaining such entries. Unanimous
projections can be substituted away. Unary steps
between them are words. At placement use expressions
for `F*` and `R*` of bounded shape over **physical**
older variables and the raw stored pair. At every
later use keep their captured arguments, with
renaming. They have no dependence on fresh raw
variables at that later use. Equivalently make the
promotion bind the already filtered pair by putting
T inside its fixed implementation. Include the
bounded choices for e and A, with places for the
older words. This explains why the storage price
does not grow on a repeat.

## 5. Before inputs and the rows shifted from them

While the before set stays fixed we keep the
[groups of the path proof](ray.md#4-the-invariant-at-a-cut).
In each group the inside globals are the same and
at any one older written variable there are no
opposed projections. Hits and misses are unrestricted.
For each before request reserve one group on its
erasure, initially empty, compatible with that
request's own written projections. A row first
shifted from that request enters this group.
Keep all older entries. Ordinary groups are treated
in section 6.

### A root at f

Permute the roles so that a given before c starts
with f. By section 3 its direction j is preferred.
Write k for r's projection if used on the quiet
path. If the path reaches r before g call it early.
With f fixed, only r can remain on that path.
Every minimal positive test of the erased c has
one of these forms.

```text
(H,D)          (Πᵢ,H) where arm i uses r before erasure ends.
```

Write S₀ for this list. Arm j contributes the second
kind exactly when r is early. For a sufficient list
V at this dark Y **inside**, use

```text
V = S₀ plus (Πⱼ,Πₖ) if r is early,
V = S₀ plus (Πⱼ,D)  otherwise.
```

Indeed erase all g applications other than the
one reached on the quiet path. The same before
move works, since this keeps that hit and every
shifted test. Replace the surviving g by `λv.p`
in the successful conversion. The resulting
callback has precisely these minimal positives.
Thus any inside callback passing V suffices.
Use δ for both raw quiet pairs at placement.
The physical saved values can be weakened to
misses on unused projections. On each needed
projection both T operations pass it. Thus X,Z
supply the needed choices on δ, including on
repeats. On the written quiet row drop unused
projections if necessary.

**Direct shifts.** We check that the two applications
at placement and the one at a repeat send only
compatible new written demands.

* With saved δ and fresh β in S₀, a fresh hit at
  f passes through X. At an arm different from j
  the new backup hits, since the erased c hits on
  β. So X again hits. At j the fresh r is H, so
  Z hits despite any saved entry. In the last case
  X takes j. These written promises pass the
  erased c and use no opposed projection.
* With saved α in S₀ take **all** fresh β in V.
  At a saved f hit, or a different projection with
  R hitting, F* hits. This is the use of `R A ... A`
  without needing A. Every fresh f is nonmissing
  after T. A different fresh arm in V has a hit
  at r, so its backup again hits. Thus in these
  cases X hits.
* The remaining saved shift is `(Πⱼ,H)` with r
  early. A fresh f hit or different projection
  works as above. Otherwise fresh r is H or Πₖ.
  This projection has an available selector by
  section 2, and is unchanged because c starts
  with f. The saved r hit now gives H at Z.
  With j at X this passes the erased callback.

In particular **no mismatch of projecting values**
has needed a hit at A on a new shift. A fresh inside
list sufficient for Y gives the required answer at
each saved shift. With saved δ the fresh before
requirements give g I. These are the requirements
for the saved application itself. At a repeat there
is just the saved δ case for a new shift.

**Existing rows in this reserved group.** At placement
again use V for the saved assignments. On a repeat a
row has its same saved promises from V, or those from
δ if it shifted later. The current inside callback c′
here agrees with the before computation until a
constant or a different choice of fresh slots.
To see this normalize with older locals and the two
slots free. Follow the common older projections.
There can be extra cuts at constants and erasure
cuts the g head to b. Thus c′ is constant p or
starts with f. A constant b could not succeed.
If r was not early, arm j is constant at b or p.

Take the actual minimal positives of c′ as fresh
tests. A constant p imposes no conditions on the
implemented variables. Otherwise a fresh f hit
or a different arm makes X hit, by the fresh
backup. At a fresh j the saved F* hits or takes
j. Indeed V gives a hit at R on every other arm,
and δ uses j. If X passes j, a constant on this
branch must be p. This suffices when r was not
early. When r was early the saved R* in the
remaining case is H or Πₖ. A fresh hit at r
passes, and a fresh projection l at a positive
test of this branch survives its filter. If l
differs from k the result at Z is a hit, using
A on the existing row when both project. Otherwise
Z can pass k. This preserves the positive test.

Only j at f and, if early, k at r need ever be
promised as projections in this group. Unneeded
slots can be promised D. Thus all written assignments
stay compatible on the required older rows and
the new shifts together. This also proves the
claim when a formerly unused raw projection has
been dropped on the written before row.

### A leading g

The erased callback is constantly b and no shift
is required. Each slot used on the quiet path has
the preferred projection. The preferred branch
of T does not call e, so even the absence of
any promise there causes no problem. On an
existing row of this group the callback is
constant p. Indeed older projections can only
agree or meet an earlier constant on the path
to g, and the erased g would miss. Use the
sufficient test `(D,D)` at placement and at
the fresh call. Promise written misses on
these rows. This also works with a δ saved
on a later shift.

## 6. Other inside inputs

Consider an ordinary group at a fixed occurrence.
After supplying its globals the callbacks are
prunings of one first-order tree. More precisely,
normalize leaving the older locals and the fresh
pair free. At an older applied local take the one
common projecting direction if any. Actual rows
can instead stop there with a constant hit or miss.
Thus all nonconstant callbacks have the same
first slot. Repeated slot choices can again be
reduced. The only successful constant is p.
Such a callback needs no written entries. With
only constants use the single test `(D,D)` for
both calls.

Call the common first slot f and the other r.
Every nonconstant reduced tree is

```text
f B₁ ... Bₛ        Bᵢ is b, p, or r on t leaves from b,p.
```

Use the [word calculation](twoslots.md#4-inside-groups-reading-f-first).
Normalize on fresh unary aᵢ and distinct ground holes xᵢₖ

```text
Y (λf r. f (a₁ (r x₁₁ ... x₁ₜ)) ... (aₛ (r xₛ₁ ... xₛₜ))).
```

This gives a word on the aᵢ ending in b or one xᵢₖ.
Set aᵢ to the appropriate constant at a leaf or
to I at an r node, supplying the original leaves.
This calculates the actual answer. Retain first
occurrences in order. With a named endpoint xᵢₖ
the letter aᵢ must occur. Otherwise setting it
constantly b would eliminate the only source of
that name without changing the result. Identifying
the holes of index k across the arms and making
all labels I computes Qᵣ. In particular when the
end is a name, the selector at r is available.
With a successful f root, L_f has a preferred
direction j by section 2. It may differ from
the first letter of the word.

We give a **single sufficient list** of saved
assignments for this group and a sufficient
fresh list for each current callback. The
fresh lists are actual positives, so the fresh
backup hits wherever needed. At any fresh f
hit or projection other than j, X therefore gives
H. Only a fresh j needs analysis. The following
two cases check this, and also specify what
promises to carry on the written pair.

### The word ends in a name xᵢₖ

For the saved list use

```text
(H,D),      (Πₗ,H) for every l,      (Πᵢ,Πₖ).
```

These are the minimal positives of the callback
with r at every arm and only the named leaf p.
It succeeds by the word calculation. For fresh
tests take the minimal positives of the current
callback. At any saved projection different from j,
R is nonmissing and `R A ... A` hits on this
existing row. Thus F* hits or passes j. At a
fresh j if X passes j then R* is H or Πₖ. A
constant at this branch giving a positive test
is p. Otherwise a fresh hit at r passes, and
a projection keeps k or gives a hit, as in
section 5. The only projecting promises needed
are j,k.

### The word ends in b

There must be a first constant p along the word,
with only r nodes before it. At any word position
i the following list is sufficient.

```text
(H,D),      (Πₗ,H) for earlier positions l,      (Πᵢ,D).
```

Use r on all b's at the earlier positions, p at i,
and b elsewhere. For the saved list take i = j
if j occurs, the last position otherwise. For
the fresh list take the position of the first
constant p in the actual callback.

If j is absent from the word then every fresh
test already gives H at X. This includes a fresh
projection despite a saved miss. Otherwise the
saved F* hits or takes j. At a fresh j the
immediate branch is either p, or r is a **fresh
hit** and therefore Z hits even against a saved
miss. No projecting promise is needed at r.
This proves compatibility also when Qᵣ misses.

## 7. Finite count and decision

Here are details about the induction behind reuse.
Start a new interval whenever the set of before
requests strictly decreases. During one interval,
keep the same numbering of the ordinary and reserved
groups of section 5. Keep each group's global input.
Inside descent preserves every older physical
assignment and all promises already used for
older written entries. Promotions within an
interval need only be made at the **first** use
of a record.

Include the following in a record.

1. The global y, the active before set and the
   chosen expressions for L, including the possible
   literal change of section 3.
2. For each before index, the root case, δ,
   directions used, early status and S₀,V of
   section 5. These data also specify which
   quiet projections of the saved pair are needed.
3. For each ordinary group, absence, constant
   case or the first slot, the case of section 6,
   j, any endpoint direction k used and the
   sufficient list chosen for the saved pair.

These data are finite. In an ordinary group a
constant p row at placement can take the same
saved list as the other rows. For later use it
is important that the **saved** tests needed
later really have been kept. The root probes
e in such a row give p outright. In particular
they dominate every promised choice of root.
On a reserved group use the same convention,
including at placements when the group is
currently empty. The before δ, with a projection
dropped only when unused, applies also to every
shift strictly after placement. The saved
supplies at repeats therefore meet the cases
of sections 5 and 6 for the **current** callback.
The argument has not substituted a new root
test into the old definitions. A formerly empty
ordinary group cannot acquire a row until a
decrease. If a group shrinks, a record is reused
only with the same choices.

At a node with only ground or unary slots use
ordinary moves. Promises at these slots cannot
give opposed projections. Local heads send
the projected rows to their selected arguments
and discharge hits. At the split of section 3,
or a call supplying g itself, start new groups
after the strict loss. A child with no before
tests has the [inside decision](cuts.md#2-a-finite-obstruction).
Every descent while the number of before tests
stays constant goes to a proper subterm of the
given written answer. At a split, even a copy
of an old expression is at a smaller before
count. These inductions are used for coverage,
not as a search through arbitrary candidate terms.

For the bound, let B be at least one and at
least the number of inside assignments to any
one fresh block at an ordinary or split step.
Use products of `s+2` for slot arities s. All
new operations in section 3 have fixed types,
so include their blocks too. At a strict loss
keep the old groups separate. Allow up to q
more groups for shifts and refine by the new
block assignment. Starting with no inside
rows, the number of ordinary groups is bounded
through q strict losses by

```text
c₀ = 0,        cᵢ₊₁ = B (cᵢ + 2q).
```

Keep also q reserved group numbers per interval.
Inside-only auxiliaries need no groups of their
own. Count all the records above on this many
group numbers, allowing arbitrary subsets of the
finite slot assignments as test lists. Call
this computable overestimate N. Thus the budget

```text
d = q + (q+1) N
```

suffices for promotions along any one syntax
path. Count one for a step with a strict loss
and one for placing each record in each interval.
The inside terms for e, A and the fresh backup
fit the finite library using this d, as explained
in section 4. They are not parameters of N.

Now use the [bounded promotion calculation](promote.md#6-termination-and-scope),
including its [word argument](colours.md#6-the-finite-calculation).
This calculation is on actual terms using the
bounded shapes. The construction above proves
coverage. Soundness uses the expanded operations
themselves, without asking the calculation to
recognize the groups of an unknown witness.
On rejection take return bound zero. On acceptance
print and expand a witness, or enumerate ordinary
solutions to recover one. For the pure convention
also check inhabitation of the original unknown
type, even with empty tests, and fill the spare
by the body of a pure inhabitant under fresh
binders. For open witnesses use the spare and
atom reduction of preparation.

Let h be the ground-head height of the resulting
long body. If M ≥ 1 bounds the total number of
child tests from one row of an
[original move](tokens.md), a sufficient bound is

```text
q Mʰ .
```

Use the original initial levels for this last
derivation. Converting an initial inside row
did not change the number of rows or the fact
that this witness works on them. Each step
descends a ground head and increases the
count by at most the stated factor. Local
returns are among these rows. Take the finite
preparation alternatives into account as
usual. This bounds what one successful
derivation needs, with no imposed limit on
occurrences of a parameter in the answer.

## 8. Worked example and limits

Use a binary f and unary h. Write L,R now for
the two literal projections of f, `K a = λx.a`,
`Z = K b` and `D₂ = K Z`. Take the following
six pairs. The entries give bodies.

| | y applied to c | e applied to f,h |
|---|---|---|
| 1 | `c L Z` | `g (λx.f x b)` |
| 2 | `c R Z` | `g (λx.f b x)` |
| 3 | `c D₂ I` | `g h` |
| 4 | `c L (K (c R I))` | `h (g (λx.f b x))` |
| 5 | `c L (λx.c R (K x))` | `f (g h) (h b)` |
| 6 | `c L (K (c R Z))` | `f (h b) (g I)` |

All give g I under `λy e.y e`. The first three
require both possible directions of f and also
h under a leading g. In row 4 the h at the root
leads to a second call needing R, though the
direct probe gives L. The root test for f
passes this R. In row 5 the outer left arm
gives g. Under it the supplied h at x calls
the right arm and obtains x from `K x`.
The quiet direction at f is L. This row
can require a different direction on the
shift despite agreeing with its direct probe.
It is the case for the storage rule.

In contrast row 6 must take R on the quiet
path, with a return via `(L,H)`. It can be
split off in section 3. The main copy, even
with g erased, starts with f. At the quiet
R the first-slot test selects the backup
`e R Z`, which supplies g I. Rows 2 and 4
also need R, but their selected branch passes
unchanged. This is why testing for a unique
reader of a direction alone would miss this
split. The example still works with one
unknown of order five repeated, using the
[product at J](../../../research/fixed_target/child.md#many-tests-one-equation)
on the six tests. A spare used in an implementation
can be supplied as a further formal ground argument.

**Eight exclusions.** Outside the simple family take

```text
Y c = c D₂ (K (c R I))       e f h = h (g (λx.f b x)).
```

The probes for f give b directly and the second
hole after h. Both formulas using the direct
probe miss on this example. The original
application succeeds. Even a family including
this example might use a different selector.
The test of section 1 is sufficient.

### Checks

From the repository root run

```sh
python3 -B experiments/closed_children_overnight/j_five/filtering.py
```

The [script](filtering.py) checks the two formulas
on all the positive applications of the
[285 tables](catalogue.md). For the 277 passing
the simple test all 4,136 before hits survive the
split formula, with g retained only in the chosen
copy. Of these, 544 use a restart and 3,592 remain.
Storage with inside-only helpers keeps the 3,592
and loses all 544 if applied without splitting.
Both formulas keep all 2,897 inside hits.
The other eight tables give 24 before losses
and 16 inside losses with each formula.

Here are further counts. The word checks range
over all preferred directions and all word
descriptions with a dark endpoint and a successful
rooted tree. The reserved checks also try the
specified local combinations without requiring
a realizing supply. The two columns on the right
are separate from the word calculations.

| Arity first, second | Words | Old and fresh comparisons | New shifts | Existing returns |
|---|---:|---:|---:|---:|
| 1,2 | 3 | 58 | 25 | 147 |
| 2,1 | 10 | 1,548 | 45 | 712 |
| 2,2 | 16 | 8,112 | 79 | 3,348 |
| 2,3 | 22 | 41,640 | 113 | 16,056 |
| 3,2 | 81 | 660,960 | 226 | 63,072 |

There are also 224 typed comparisons of
two successive calls, reading either slot
first and reusing the original saved pair.
A callback supplied for a slot calls back
under a fresh binder as in row 5. The script
tests both uses before g and first uses
under g. It checks the five and six rows
together on three terms, with actual
supplies restored. These are 18 rows and
six products. With g restored, even the
backup in the storage formula can give g I
on row 6. The loss count above concerns
the stated inside-only guarantee.

The 11 variant checks include the eight-table
exclusion example above and two controls inside.

* Use Y from row 6 with `c f h = f (h b) p`.
  Omitting the outer fresh unary u, or using
  `h A` in place of the new backup, loses
  the application.
* Use Y from row 4, saving on `f p b` with raw
  pair `(R,I)`. Reuse on `f (h b) p`. The old
  `I A` gives p. Using the first callback on
  the old pair instead loses the new application.

The typed checks compare long normalization,
the three-value observer and head reduction.
They test these equations and local invariants.
They do not run the general diagram calculation.
