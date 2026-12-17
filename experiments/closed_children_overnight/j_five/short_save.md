# Saving a prefix and using a different continuation

**Draft theorem at J.** Take a prepared list at order at
most five with the following two properties.

1. There are at most two different erased before inputs.
2. No two **initial inside** inputs after erasing p can
   return opposite holes on the same ground query.

Then there is a computable sufficient bound on simultaneous
local returns. There is no condition between a before input
and any of the inside inputs. The two before inputs can also
be separated. There can be many distinct inside inputs.
Each parameter can take any number of callbacks binding
any number of slots of arbitrary ground arities. The
supplies need not be linear or read just one path.

This is a companion to the [test on the before pair](union_probe.md).
It puts a test on a different set of pairs. Compared with
[testing after one deletion](pivot.md), we need no comparison
of the remaining before input with the inside ones, and
test even the latter after erasing p. Compare also
[three inputs in total](three_inputs.md).

The main change concerns a call where the other arguments
can change the direction of a projection. At the first
placement keep the actual older branching variables in
those arguments. Make enough observations for **that**
call, potentially following a long path. At a later call
only reuse the observations up to the **first** branching
slot. An early stop on the saved path can be used later
than the position that produced it.

This is ordinary mathematics for [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9),
with [local checks](short_save.py). It uses the earlier
draft lemmas linked below. It has no Lean verification or
independent review. The unrestricted bound remains open.

## 1. Terms and preliminary reductions

Use one atom o of order one and arrows of order
`max(1 + domain order, range order)`. Let `S = o → o`,
`g : S → o`, `I = λx:o.x` and `J = λg.g I`. J has order
four. Use long forms and αβη conversion. All substitutions
are simultaneous and avoid capture, including in copied
bodies. Apply the [finite preparation](rows.md#3-removing-nesting-from-the-input)
for repeated or nested occurrences and the [closing
and pure conventions](uniform.md#1-scope-and-the-spare).
Seek a common ground body using its parameters, called
globals, and a spare b. It has no direct access to g
or the pin p. A before request supplies globals over b,g
and asks for g I. An inside request supplies them over
b,p and asks for p. Leave inside requests inside.

Erase g to `λw.b` and p to b. Compare the erased before
tuples componentwise up to α after normalization. For the
second test, use two fresh ground holes and ask for one
expression in the globals, holes and b selecting one hole
on one erased tuple and the other on the other. This is
decidable by the [positive query test](cuts.md#1-a-fixed-finite-family-of-global-tests)
based on the repository's projection theorem using
Padovani's cellularization. Erased tuples have no source
of p. Hence success with p at the required hole and b at
the other forces that exact projection.

Use [denotable values and the positive order](rows.md#1-terms-and-levels),
including the shift inside in a before comparison. Group
before requests with the same erasure into a class.
Use [one source and quiet test per class](probes.md#1-erasure-and-common-before-tests).
With only one class use [restart](retry.md). With two
classes and no separator of their erasures use the
[union argument](union_probe.md). Write the other case
as A,B with erased tuples dₐ,dᵦ and a separating query.
Number the initial inside inputs t separately.

At a parameter y its arguments are called callbacks. The
slots bound by one callback have types `oᵏ → o`, varying
with the slot, k possibly zero. A slot branches if k ≥ 2.
A local entry can be a projection, a miss D (constant b)
or a hit H (constant p inside). A quiet tuple has only
projections and misses. Keep the [distinction between
written and implemented variables](ray.md#4-the-invariant-at-a-cut).
We work on promises to the written variables of a
successful expression. The implementations on the actual
variables must dominate these entries.

Maintain the following until one before class is lost.

* Every written branching variable has two opposed quiet
  projections on A,B. Within the ordinary inside rows,
  those descended from **any** initial t, each written
  variable has just one common direction wherever it
  projects. D and H can vary. In particular the agreement
  here is across different t.
* A reserved row originates on shifting a before class.
  In each of the two reserved groups, projections of a
  written variable agree when present, including with
  the corresponding before entry when it projects.

These statements hold initially with no locals. Each row
carries the older entries unchanged on inside descent.
A shift preserves the quiet entries. Agreement is about
written entries. Several physical projections can implement
the same promised hit.

### At a global step

Use [the class moves](union_probe.md#2-one-step-preserving-both-classes).
A loss of a class in each child costs one retention of the
fresh block at full arities per path, also called a promotion.
Otherwise all continue in the same argument M. Erase g at
the head and its other arguments (siblings) for before
comparisons. On each class keep the quiet tuple δ in M
trimmed to all uses up to g and down to the bound x under g
on any member. Keep sufficient inside tests too.

Use [single-slot restarts](retry.md#5-what-remains-on-an-arbitrary-list)
where possible. At a remaining disagreement every branching
slot is in M and first required **under g** with opposite
arms on the two classes. Otherwise a slot could still be
removed. Other arguments can still bind arbitrarily many
unaries and ground variables. Restart introduces only
ground or unary proxies for removed slots. New heads are
fixed expressions over the original globals and b, so they
cannot create a separation of any two erased t.

The path to g in M on each class is now a word Wₐ or Wᵦ of
unary slots. Keep first readings. On a reserved row of
that class, M is a prefix of the same word ending in p or b.
Indeed normalize with the old variables free. Each old
variable reached before g either transmits the same way
or cuts the word by a constant. On the shift of the
before assignment the word ends at b. Write Sₐ for all
stops on Wₐ, with I earlier, H at the stop and D elsewhere.
Write Vₐ for Sₐ plus the test with I throughout Wₐ and D
elsewhere, and similarly for B. The δ and S tests suffice
before and V suffices on the erasure with the quiet older
entries, by [the before comparison](siblings.md#4-before-and-the-rows-from-its-shifts).

We can assume every letter in
`L = letters(Wₐ) ∪ letters(Wᵦ)` projects on **both** quiet
tuples. Otherwise [move the class reading the letter
inside](union_probe.md#3-removing-one-class) in the child.
We can likewise assume **no older written branching variable
is read before reaching g in the parent**. Otherwise at the
parent itself use that move on its exclusive direction.
The extra-unary implementation of the move is valid in the
physical context since the written promises already suffice
there. In each of its two subproblems only one before
class remains. We need no order comparison between Wₐ
and Wᵦ.

## 2. One reading up to the first branching slot

At an ordinary row i of input t write `Yᵢ(cᵢ)` for the
successful application. Fix the actual written siblings in
Yᵢ, and let cᵢ be M with its slots still abstracted. Prune
a repeated slot on a path by following its previous arm.
Any constant would already have stopped at the first use.

For a list σ of distinct slots with chosen arms, write
`Tσ(z)` for the callback following σ to z, with p on all
other arms. Use the empty list for the constant callback.
Call a result **named** if it is the indicated free name
or one of the distinct free names in a probe.

### The path for one row

If `Yᵢ(λslots.b) = p`, take no fresh tests on this row.
Call it idle here. Otherwise `Yᵢ(λslots.z) = z`. Indeed,
putting p at z succeeds by monotonicity. Starting with
empty σ, maintain `Yᵢ(Tσ(z)) = z` while reading cᵢ.

* At an endpoint it must give p. At b it would be below
  `Tσ(b)`, contradicting success.
* At the next slot w probe
  `Yᵢ(Tσ(w z₁ ... zₖ))`. It gives p or a name, since
  putting p everywhere dominates cᵢ. On p finish **before**
  w. We have `Yᵢ(Tσ(w b ... b)) = p`. This also handles
  a ground w. On zⱼ, extend by w at j. Putting p on the
  other arms preserves the name.

Write ρᵢ for the resulting list. There is no bound on the
size of cᵢ assumed here. The list has at most one entry per
slot. Call the row participating if ρᵢ includes a branching
slot. On a nonparticipating row there is a sufficient list
without branching projections. Use the minimal positives
of `Tρᵢ(p)` at a p endpoint or of `Tρᵢ(w b ... b)` at a
last unextended w. Indeed ρᵢ then consists only of unaries.
Use the empty family for idle rows.

### Compatibility across inputs

On all ordinary rows the ρᵢ are prefixes of one list. Here
are details of both parts of this assertion.

* For c, supply the older variables with their common
  projections, taking arbitrary ones if none occur, and
  b for ground. On each t leave the slots free. Actual
  assignments cut this tree at old constants. If two
  readings have followed the same fresh directions and
  reach different next fresh heads, give those heads
  constants at opposite holes. Give the earlier slots
  their projections. This separates the two erased t by
  a ground query over the globals. The holes survive
  replacing p by b. The disagreement is impossible,
  including when the two t coincide.
* The named answers at any fixed probe agree. Supply the
  same older projections in the siblings. On each old
  variable put a fresh unary tag around the result of its
  chosen projection, or around b for a ground variable.
  The normalized probe with tags free is a word of tags
  on b, p or a name. A constant old entry makes the tag
  constant. A named answer therefore requires every
  visited tag to pass, and is the same on deleting the
  tags. At two inputs, different names would again
  separate their erasures. In forming the query put b
  for p, including the off-path p's. Moreover, **exactly
  the same set of old tags is read** wherever that probe
  gives a name. A tag present on only one of the readings
  could be made constant at a second hole while all the
  final names stand for the first.

The queries here and below use only fixed projections,
constant functions, b and ground holes for the older
variables. No local from the current cut is left free.
The argument applies also to the heads introduced by
restart. Induction on the common prefix proves the claim.

When there is a participating row write U for the initial
unary word, f for the first branching slot and j for its
arm. All participating rows use the same U,f,j. Write
σₜ for the longest path at input t **clipped immediately
after this first branching slot**, or the longest unary
path if none there reaches it. We will only use σₜ when
there is a nonidle row at t. All σₜ are prefixes of
`U (f,j)`.

### The first use of an older choice

On a participating row consider the test

```text
Yᵢ(λslots. U (f z₁ ... zₖ)).
```

If it reads a tag of an older branching x in its siblings,
every participating row projects at that x. Use x as the
selector between A and B in [the direct replacement](common_need.md#4-realization-and-bound).
It suffices where a branching projection is required.
Map the A and B arms to their corresponding holes and
all extra arms to the first. The choice inside is common
wherever needed. If there are no participants at all,
use the global separator of dₐ and dᵦ in that replacement.
For precision, at a fresh slot h let iₐ,iᵦ be its required
arms before. Use its diagonal unary `z ↦ h z ... z` and
unaries `vᵢ(z) = h E ... z ... E` with z at i, where E
solves the child's inside tests, including the shifts.
Under the diagonal put the selector applied to
`vᵢₐ(zᵢₐ)` and `vᵢᵦ(zᵢᵦ)`. A hit wins. On a projection
the selected v transmits the correct argument or gives
a hit. At D promise D. Thus new written projections
agree across the ordinary rows. No new branching name
is needed by the recursive body.

Henceforth there are participants and **no** old branching
tag at the first test. No such tag occurs on any named
unary prefix of it either, including an empty probe at
a nonidle row. To prove this first take a participating
row. On its nominal data (the common projections) each
prefix ν of U has `Y(Tν(z)) = z`. If an extra tag were
read there, set it to constant b. This would give b even
at `Tν(p)`. Yet the first test still hits with every hole
p and is below `Tν(p)`, a contradiction. Transfer the
absence to all other named readings of that prefix by
the preceding tag argument. At `T_{U(f,j)}(z)` the same
absence follows by putting p at the other names of the
first test.

## 3. The first placement

Fix a step in the last case of section 2. First suppose
every still present ordinary input has at least one
nonidle row. Make **outer** siblings from the actual
written ones as follows.

* Keep the older branching variables, with their actual
  written entries at the row in question.
* Replace old unaries by I and old ground variables by b.

Call the resulting partial application Y⁺. At this placement
use

```text
Y⁺(λF. Y(λh. M with the block h implemented using F,h)).
```

Here Y in the inner call always has the original siblings,
and F and h denote **whole** blocks. Only F is retained
at its original arities. The new arguments passed from h
to the recursive body are unary. Ground slots can be
passed by constant unaries applied to b.

For each slot of positive arity use the [fresh-first
operation](siblings.md#2-the-fresh-test-goes-first). In
the preceding display its action at a single slot is

```text
u z = h z ... z
vᵢ z = h E ... E z E ... E                 (z at i)
X(z₁,...,zₖ) = u (F (v₁ z₁) ... (vₖ zₖ)).
```

E here solves the existing inside rows of the **parent**.
On these rows, for the saved test α and fresh test β, the
written entry can be the following n(α,β), or any weaker
entry.

```text
β constant                        β
β projects and α constant          α
both project in agreement          that projection
both project differently           H
```

Use just h at ground. On the two identical quiet tuples
this gives the required entry, including on shift.
No clash of directions is needed on new shifts.

### Before and reserved rows

On either quiet before assignment Y⁺ has the same or better
siblings. Thus the same δ and stops work. There is one
further fact needed for earlier reserved rows. On any of
them for class a,

```text
Y⁺(λslots. Wₐ p) = p .                                     (1)
```

To check it start with the successful parent on that class,
dark at the head and siblings. Replace the surviving g
and all g's of M by `λv.p`. The result is p. Now give
**every older branching variable D**, in all arguments.
This preserves p by the absence of any such early reading
in the parent. In M alone this change gives at worst a
cut to b in Wₐ applied to p. Its uncropped body `Wₐ p`
therefore suffices with these diminished siblings. With
the old unaries raised to I we may now put **any**
entries at those older branching variables in the siblings.
Old ground variables already had b. This proves (1).
The same argument applies to class B.

Consequently for any earlier reserved row use Vₐ on the
outside. The actual inner c is a prefix of Wₐ ending at
b or p. Take the minimal positives of this very prefix
and endpoint inside. They are sufficient at the actual
Y and n preserves them up to an earlier hit. This follows
by reading along the common unary prefix. A fresh stop
wins, a saved stop wins against a fresh pass, and both
may pass throughout only at a p endpoint. For the quiet
before case use δ in both calls. On a shift of the inner
call with saved δ take Sₐ. On an outer stop in Sₐ take
Vₐ inside. There is always a stop in the last two cases,
as required on the erased M. No branching projection
is needed on any of these inside tests.

### Ordinary rows

At t, for each nonidle row i put

```text
πᵢ = longer of σₜ and ρᵢ .
```

For an idle row use just σₜ. These paths are comparable
by section 2. Use as outer tests the minimal positives
of `Tπᵢ(p)`. They suffice at Y⁺ on this row.

* For ρᵢ the actual named probe is preserved when putting
  I at old unaries and b at old ground variables in the
  siblings. No ground tag can have been read in reaching
  a name. All reached old branching variables still give
  their actual projections.
* For σₜ use a row of t witnessing this named prefix.
  There are **no** older branching tags at that probe.
  Thus the replacement works on **every** row of t,
  regardless of which old branching variables miss there.
  This need not hold for a longer path.

The tests for a path have a projection at every successive
slot up to an H or an off-path projection, with D elsewhere,
or all path projections and D elsewhere. In particular
every saved α, restricted to the needed readings, dominates
one of the minimal positives of `Tσₜ(p)`. This last
statement is the entire information needed later.

For each α take no fresh tests on an idle row. On a nonidle
one follow ρᵢ, using the following version of the
[fresh comparison](siblings.md#3-a-path-in-a-family-of-partial-applications).

* If α follows all of ρᵢ take the minimal positives of
  `Tρᵢ(p)` at a p endpoint or of `Tρᵢ(w b ... b)` at the
  last unextended slot. In the latter case fresh H wins
  even if the saved entry misses. Any earlier departure
  gives H by n.
* If α leaves ρᵢ at w after ν, take the minimal positives
  of `Tν(w p ... p)`, but put b at arm k if α took this
  off-path arm. This callback succeeds by the named test
  at w on the actual row. Earlier departures give H, and
  if w is reached, β either hits or projects, avoiding k
  in the off-path case. Thus n gives H at w.

Give the written variables only the projections followed
on ρᵢ, the required hit if any, and D elsewhere. These
vectors suffice in the written child and preserve agreement
across **all** ordinary inputs. In particular the later
part of πᵢ may depend on this very row's siblings.

### A wholly idle input

If some remaining ordinary input has only idle rows,
charge a separate placement and save **no record** for
reuse. Use the actual siblings at both calls. At an idle
row both succeed without tests of M. At other ordinary
rows take πᵢ equal to ρᵢ alone. Its own named probe
suffices for that row, and the comparison above works
without using σₜ. On an older reserved row take the
positives of its actual unary prefix and endpoint in
**both** calls. The same unary comparison works. The
before and immediate shift tests are unchanged. This
retains agreement and removes at least one ordinary
input in the continuing child. New shifts never add
ordinary rows.

## 4. Reuse with just the short observations

Record the head, active position, quiet tuples and early
words on the two classes, U,f,j, and σₜ or absence per
ordinary input. At a repetition the paths ρᵢ **after** f
and the siblings can be different. Every surviving ordinary
row of input t has a saved α from the first placement at t.
It dominates a minimal positive of `Tσₜ(p)`. It is harmless
to reason at this lower bound by monotonicity. The quiet
tuples are still δ. Use only the inner application now.

### Delaying a stop

For a unary slot a of U let Dₐ be the subword of U
**strictly before a** retaining just letters of L. Let D*
be all of U restricted to L. For clarity `F[V] z` means
applying the saved unary slots in the word V to z, first
letter outermost. Use these unary implementations.

```text
a in U but outside L     Xₐ z = hₐ (F[Dₐ] (Fₐ z))
all other unaries        Xₐ z = hₐ z .
```

For the first branching slot f use

```text
X_f(z₁,...,zₖ) = u_f (F[D*] (F_f (v₁ z₁) ... (vₖ zₖ))) .
```

Here u and v use fresh f as in section 3. For any other
branching slot w use its own fresh diagonal u and its
own v's with the **same saved f**. Route the two opposed
arms of the latter to w's corresponding arms, sending
any extra arms to the first.

```text
O(l,r) = F_f (... l at the A arm ... r at the B arm ...)
X_w(z₁,...,zₘ) = u_w (O (v_{iₐ} z_{iₐ}) (v_{iᵦ} z_{iᵦ})) .
```

Use the fresh ground slot unchanged. The saved slot F_f
and unary words F[V] are available through the retained
block. E again solves the current parent inside rows.
A hit due to a clash uses E only there.

**Before.** On each quiet tuple the delayed tests in L
all pass. Any other saved unary required to transmit is
queried only at the corresponding required fresh unary.
The two copies of f take the same arm. At every w the
chosen v transmits. On an immediate shift, or a reserved
row, use the unary stops or prefix with its endpoint as
before. These use only letters in L, which use the fresh
entries alone. In particular there is **no outer shift
to meet afresh** on reuse.

### Ordinary comparison

Fix a nonidle row i. If ρᵢ is unary only, take the
nonbranching tests of section 2. Otherwise its prefix
is `U (f,j)`. In that case the following are sufficient
fresh tests according to α.

* If α stops on U or hits at f, use the minimal positives
  of `U (f p ... p)`.
* If α takes arm k different from j there, take the same
  list with b on arm k.
* If α projects at j use the original positives of cᵢ.

The first two choices suffice by the named test at f.
The last suffices by the original success. For every such
β the following verifies the comparison with cᵢ.

Read the initial unaries of ρᵢ through U, stopping before
f if the row has a shorter path. The saved entries here
come from σₜ, which includes this unary prefix. Fresh
H always works, including at a last unextended slot.
Earlier letters in L use fresh values alone. If the
first saved H is at a letter outside L, it acts at that
letter against a fresh pass. If it is in L, it acts
instead at the **next** letter outside L or at f,
whichever comes first on this prefix. Until then
only fresh unaries are needed. At that next position
the saved H precedes any later saved D. In particular
a shorter path ending at p or requiring one last fresh
hit need not encounter the delayed H at all. This
proves the claim for every nonparticipating row.

If f is reached in the first two cases, the fresh f is
nonmissing. A fresh H, a delayed H, a saved f hit or
disagreement of the projections supplies H there.
In the third case all saved letters of U pass. At f a
fresh H or disagreement again suffices. Otherwise the
written f transmits at j. From then on all unary slots
are fresh or have already passed, the ground slots are
fresh, and each other branching slot w has a usable O.
Fresh H still wins. At a projection either O's chosen
v transmits the correct argument or that v hits. Thus
these entries preserve the original success also on
the whole remaining subtree. They are pointwise
comparisons on arbitrary ground arguments.

In the last case O's choice is common to all participating
rows that can need w, since F_f has arm j. Only j need be
promised as a projection of f. On an earlier hit, suppress
unused projections to D, retaining passes up to the hit.
This gives the required agreement across ordinary rows.
No implementation tests whether α or β is a projection,
nor whether the row participates.

## 5. The count

For the first and later applications synthesize each
indicated sibling independently on the actual physical
context. Require all its positive tests on each existing
inside row and on each dark quiet assignment. At placement
the outer target is the sibling with old unary and ground
variables changed as in section 3. The corresponding written
term with the remaining implementations inserted proves
existence. The [erased argument comparison](sparse.md#1-inside-observations-of-an-erased-argument)
transfers the dark guarantees before. There is no need to
probe an improved sibling again. Do all preceding arguments
on the promised entries and then improve by substitution.

The direct choice from an old variable uses [one fixed
query and a unary guard](outer_siblings.md#2-a-projection-with-a-unary-guard).
This keeps unbounded dependence on older unary parameters
out of the fixed query. Siblings, inside answers and guards
use [bounded shapes apart from words](colours.md#3-a-finite-list-of-operations-for-the-syntax).
The outer call is a promotion with ordinary arguments in
its other positions. It pays for the one retained block.
In every inner call only unary names from the fresh block
are passed into the recursion. All remaining choices are
fixed first-order operations over retained blocks and
the finite global library.

Let N count all possible records in section 4, allowing
inconsistent ones. Enumerate the finite restart library,
positions, choices of quiet projections or misses,
words without repetitions and paths without repetitions,
one prefix or absence per t. Include all choices of which
two classes persist. This is computable before the search.
For r initial inside inputs a sufficient promotion budget
per path is

```text
N + r + 2 .
```

Each first recorded placement costs one, each wholly
idle loss consumes at least one of the r, and strictly
decreasing the before count costs at most two in all.
With one remaining class use restart. The descent at
a given before count is on original global depth, then
the finite one-slot editing measure at a head and syntax
size at locals. A first-order substitution can copy
arguments but cannot increase global depth on a path.
A written local head either selects children or discharges
hits. No fresh comparison at such a head is required.
The original written witnesses prove existence throughout
the descent, apart from the smaller problems of a class
move, for which use the induction on the before count.

Apply the [bounded promotion calculation](promote.md#6-termination-and-scope).
This is the step giving a decision from the budget. On
rejection use zero. Otherwise print a witness or find
one by fair enumeration after this positive decision.
Expand it, perform any pure replacement and long-normalize.
For q original before requests and r inside requests,
ground-head height h and K ≥ 1 bounding the [original
number of tests per child per row](tokens.md#2-a-smaller-kind-of-move),
use `(q+r) K^h`. This includes all simultaneous local
returns. It bounds the needs of **some** solution. Take
finite maxima over the covered alternatives of preparation.


## 6. A later call needs a longer path

Use `P = o → o → o`, `C = P → S → S → S → o`, a parameter
`y : C → P → o`, and e taking two successive lists of
arguments `P,S,S,S` to o. Their orders are respectively
2, 3, 4 and 3. Use the body

```text
y (λf a u v. y (λh q s t. e f a u v h q s t) Left) D .
```

Here Left and Right are binary projections, K makes a
unary constant and D always misses at the indicated
arity. The spare is b. Take the following supplies.

```text
       y c d
A      c Left I D I
B      c D (K (c Right I D I)) D D
T      c Left I I (λz.d z b)
T′     c Left I I D

       e f a u v h q s t
A      g (λz.f (a (v (h (q (t z)) b))) b)
B      a (v (q (t (g (λz.f b (h b z))))))
T      a (u (f (q (s (h (t p) b))) b))
T′     a (u (f (q (s (h p b))) b))
```

The before results are g I, the inside results p. In
particular on B the outer a can call the callback again,
and the second call uses the same parameter y. The two
erased inside tuples are different. The erasure of T′
is obtained from T's by cutting subexpressions to b.
By monotonicity on positive tests no query separates
them. In contrast `y (λf a u v.a (f l r)) D` separates
the two before erasures. Both t's can also be separated
from the B erasure by this query.

At both uses Wₐ is empty and Wᵦ reads positions two
and four. The quiet tuples are `(Left,I,D,I)` and
`(Right,I,D,I)`. At T the named reading at the first
use goes through a,u,f at Left. The fourth slot misses
there. At the second use it goes through q,s,h at Left
**and t**. On T′ it ends at the branching slot. Both
uses therefore have the same clipped paths. In
particular the named result at the first branching slot
does not guarantee the same longer probe through the
fourth slot. Trying to require it at the first storage
by [the longer test](common_need.md#1-finite-conditions)
fails.

Write Q for the saved second slot, V for the saved
fourth. On the repeated call section 4 keeps q and t
fresh. It consults Q after s and under the diagonal
of h. Forcing `λz.t (V z)` instead of t on that call
loses T because V misses there. This is a failure of
one choice of implementation. As inside auxiliary one
can use `e Left I I I Left I I I` on both inside inputs.

### A delayed stop in isolation

At a prefix a,u with just a in L take saved a at H
and saved u and f at D. Give both fresh unaries I
and fresh f a projection. Fresh a alone transmits.
Testing saved u directly at u now loses the hit.
The new u implementation consults saved a first and
returns H. If both letters are in L the same hit
is delayed until f. A fresh hit at the second unary
would already have settled the row there.

Run `python3 -B short_save.py` here with Python 3.9+.
The [checks](short_save.py) use long normalization,
a finite observer and direct head reduction on the
two calls, including the failed longer implementation.
They also check four open probes. On the binary and
unary tables the script checks 1,152 successful pairs,
13,904 saved and fresh comparisons at placement and
33,328 at reuse. It tests the fresh requirements
against all 24 callback replies in this type.
With five unaries it checks 46,656 prefix comparisons,
3,168 stops, 3,360 comparisons at a later slot and
486 quiet cases. These exercise the local arguments.
They do not run the diagram decision or bound the
height of its printed answer.

The proof uses nonseparation to obtain one first
branching slot, one unary word to reach it, and the
same earlier tags on every participating row. With
separable inside inputs all three can vary. Reusing a
single F_f where another input only exposes a different
slot or needs a different older tag needs further work.
