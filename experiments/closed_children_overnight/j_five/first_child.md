# Reading a specified branch in a callback

**Order five at the identity child J. Draft for [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).**
Here is a sufficient condition for a computable bound on
simultaneous local returns. The number of requests and
the number and arities of slots are arbitrary.

> Each parameter that binds branching slots takes one
> callback. For each such parameter, distinguish just
> the inputs on which its dark supply can visit two
> children of the same position. Require a query on
> the globals that can tell all those inputs apart.
> Section 1 gives the exact test, including before uses.

For example, for each parameter **one** dark input can
have a completely arbitrary supply and all the other
inputs can give a single reading. The exceptional input
can differ with the parameter. More generally the query
may fail on any other input. The test applies even when
one call needs to change direction in order to transmit
the variable bound by g. It allows the first direction
at a slot to depend on where we are in the tree.

This is an ordinary proof for review. No Lean result or
unconditional bound is claimed. It uses the earlier
[one-path construction](ray.md), [visits through a binder](first_exit.md),
[marked positions](arm_tags.md), [common tree](common_arm.md)
and [bounded storage calculation](promote.md).

### What is new in this argument

Two visits to the same **slot** can require different
projections in different branches. To ask what happens
at one **position**, follow the saved path up to it.
On leaving that path use the whole unmodified callback.
A query with named arms now changes just the intended
position. This works with several branching slots.

At a fixed dark input we can go further. We can build
a term on the earlier retained variables which recovers
the needed direction of a previous slot, even when the
actual saved test on a different row ended too soon.
It uses the tree **with those variables still free**.
At the leaf formerly occupied by g one extra query
recovers a direction needed only under the binder.
The term serves as a witness for an inside synthesis
step. We never have to print a copy of the whole
solution to answer one of its own recursive questions.

## 1. Exact test and theorem

Use [the prepared lists](rows.md#3-removing-nesting-from-the-input),
αβη, long normal forms and simultaneous capture-free
substitution. One atom o has order one, and arrows
have order the maximum of one plus domain order
and result order. Write

```text
S = o → o         I = λx:o.x       g : S → o
J = λg.g I        Bₙ = oⁿ → o
C = Bₙ₁ → … → Bₙₘ → o            y : C → o .
```

A power denotes ground arguments. In the branching
case C has order three. Then J and y have order four,
and abstraction over y gives order five. A parameter
is also called a global. A slot branches when n ≥ 2.
Use one callback at every global binding a branching
slot. Other globals can have several callbacks.
Make any ground slots of y unary by giving constants
and reading them at b, as in the
[two-slot construction](diagonal.md#1-conventions-and-the-two-tests).
Apply the tests below on the resulting representation.
One may also apply them after [packing](uniform.md).

For one list seek a ground expression over the globals
and the spare b. It cannot write g or p. Convert any
initial inside requests to before by replacing the pin
p by `g I` in their data. The old result was b or p,
so this is exact. Before we require `g I`. Erase g to
`λv.b` in the supplied globals, normalizing to obtain
an input t. Group componentwise identical erasures
into one class, retaining every before requirement.
Use [the common source and quiet moves](probes.md#1-erasure-and-common-before-tests)
within a class. A shift to an inside requirement gives
this same dark input and asks for p. Keep t fixed on
inside descent. Use [the positive order](rows.md#1-terms-and-levels)
with shift, and [the spare and pure inhabitation rules](uniform.md#1-scope-and-the-spare).

Use D for constant b, H for constant p inside and j
for a projection. A quiet vector has just D and
projections. A callback with its slots free is a
tree with these slots as heads. Inside the leaves
are b and p. Reduce a repeated slot on a path by
taking the already chosen child. A constant would
have ended the path the first time. Do this also
across g before. We use the reduced trees and count
a node by its address, the sequence of child indices
from the root, not just by its head.

Fix a branching global y. At each t use its dark
supply Y. Only a supply starting with its formal
callback can succeed. A constant miss needs no tests.
We define a set Eᵧ of inputs.

* **Inside.** On every reduced tree c with b,p leaves,
  tag every node, even a leaf, by putting a separate
  fresh unary variable around it. The result of applying
  Y is a word of tags on b or p. A visit means the tag
  occurs. Include t if, for some c, two children of
  one position are visited. Count even words ending
  at b in this test.
* **Before.** For each before success `Y c = g I`
  get its quiet path, first ρ to g then τ to x
  bound there. Include t if any such success is
  not Path. In the terminology of the
  [path test](first_exit.md#2-the-path-test), Path
  means that keeping just ρ to `g (λx.…)` and τ
  to x there, with b on other arms, still gives
  `g I`. Call the success Exit when `Y(Bρ(p)) = b`.
  Here B follows the path with b off it. Call it
  Late otherwise when it is not Path.

The tests are finite. For the second use the
[finite path enumeration](first_exit.md#2-the-path-test).
A g below another g may be cut to b in testing
whether we get the first bound x. The slots have
finite arities and no path repeats one. A larger
set Eᵧ can be used.

**Hypothesis.** For each such y, on Eᵧ there is
a single query over the globals, b and a separate
ground hole per input selecting each input's hole
there. No test is imposed outside Eᵧ. For an empty
or singleton set this is automatic. For other sets
give p to the intended hole and b to the others.
On a dark input this forces the indicated selection.
Use [inside synthesis](cuts.md#1-a-fixed-finite-family-of-global-tests)
based on Padovani's projection decision. Combinations
of such queries below can equivalently be made using
a finite list of terms with the indicated behavior.

**Theorem.** Under the hypothesis the prepared list
has a computable sufficient bound on simultaneous
local returns. There is no restriction on what a
solution may do with the globals. In particular
the tests concern the supplied terms and all reduced
trees, with no proposed solution needed.


## 2. Visits and the first child at each position

### What a list of visits gives

With a unary tag at every address, the result is
a word since the only free heads are unary tags
and ground leaves. A first visit to a child must
have been preceded by a visit to its parent. Indeed
cutting at the parent by a constant removes that
child. A cut gives the original word up to its first
occurrence and the assigned constant there. Several
cuts have the effect of the first one encountered.
In particular an unvisited subtree can be put to b.

An inside tree which succeeds has the following
sufficient list of tests.

* At every visited slot node put the projections
  along its address and H on that slot.
* For the visited terminal p put the projections
  along its address.

Use D at all unspecified slots. Cut unvisited
parts to b. The retained tree still succeeds
and the tests generate all its positives by
monotonicity. Thus any callback passing these
tests suffices under Y. The tests are themselves
positive on the given tree. One can also cut a
visited position to p, keeping only the visits up
to it. Take the corresponding stops on slots and
the projected path to that new endpoint.

Before, use the quiet vector δ along ρτ and
inside tests at visited slot nodes above g in
the callback, including visits made **under**
g in the result. The argument with g tagged as
a whole gives the [visited tests](first_exit.md#3-tests-at-visited-slots).
For a before class use a common quiet vector,
retaining all the projections needed in any
member, and take the union of the needed shifts.
The path ρ is common. The paths after g can be
different but have compatible projections by
the common quiet test. These facts follow from
the [common move](probes.md#1-erasure-and-common-before-tests)
and [path uniqueness](retry.md#2-the-projection-is-intrinsic-to-the-call).
For a Path member we can use just its quiet
test and the stops of ρ. If one member has
Exit status so do they all, as the definition
uses only Y and ρ.

### A path through the first children

Take an inside tree C₀, even one giving b under
Y. Assume Y starts at its argument. Start at
the root. At each position go to the **first
child visited in the entire word** at that
position. End when no child is visited. Call
this path γ and its last position e. The root
is visited and the path has at most m edges.
The last position may itself be a slot.

Use for the saved list V the visits up to and
including the **first** visit to e, cutting there
to p. This list suffices for Y. Its tests are
stops on the path, stops reached by departing
from it, and one vector projecting through γ
with D elsewhere. A departure in a stop test
must be to a visited child. At the departing
position another child, the one on γ, was visited
earlier. Thus such a test needs `t ∈ Eᵧ`.

Let c be a successful pruning of C₀. This allows
cutting any subtree to b or p. The visits on c
are a prefix of the old word, using the tag at
a cut also for its new leaf. A first cut used
must give p. At each position on γ still a slot
in c the first child visited is the same if
any child is visited there. This does **not**
require that every stop in V be positive on c.

### Marking one position, with the callback still free

Suppose a vector F projects along an address to
a slot s in c. To test the first child there we
want the value under Y on replacing the children
of **that one position** by distinct names z.
The result is the first child's name or, if no
child is visited there on c, the original answer.
This follows by making the corresponding tags
constant at the names.

Here is an expression for that test, without any
access to the tree of c. It uses the callback as
a function. With u a new block in a call to y,
use

```text
Pₛ(F,c,z) = y (λu. c (a₁(u)) … (aₘ(u)))

aₛ(u)         = constant at uₛ z₁ … zₙ
aᵣ(u) v₁…vₖ   = Fᵣ (uᵣ v₁ B … B) … (uᵣ B … B vₖ)
                  with vⱼ in arm j of argument j
B              = c u₁ … uₘ                              (r ≠ s).
```

At an earlier slot a fresh constant is respected
on the chosen path. An earlier projection agreeing
with F continues. At a disagreement the **whole**
original result on u is used. It is exactly what
was needed for that entire assignment, even when
the original callback reads s in a different
subtree. On reaching s the marked test is taken.
This proves the formula on every projection or
constant assignment to u. Repeated earlier queries
can be reduced on both sides. Equality on all
those inside arguments suffices under Y, by
[the substitution comparison](rows.md#1-terms-and-levels).
One can test the names by giving p to one at
a time and b to the rest, also testing all b.

In particular with c a successful pruning, at
a branching position in γ with preferred child
h, the probe selects h or gives p. It suffices
that the address exists in c and F projects
along it. The probe can give p without visiting
that child at all.

There is also a before version. Suppose
`Y(Bρ(p)) = p`, and use the erased argument c⁻.
At a slot of ρ use F projecting along the address
to that slot. Now P selects its specified child
on ρ. Indeed on giving just that child p, the
marked callback dominates Bρ(p), with the same
earlier projections. All other data are dark.
This works also when a return below g needed a
different child at the very same position.


## 3. Separating classes when the head path fails

At the current head use the ordinary rules if a
source of g is at the head. Every child then loses
a before class. Also allow a full new block whenever
classes go to different children with strict loss
in each. With only one class left the
[one-erasure result](common.md) applies, or use
[restart](retry.md#3-restarting-on-a-mismatch)
since all late directions in its active argument
are compatible.

The following is a useful way of implementing
the one-class case within the same induction.
At a continuing y success with just one class
use the fixed restart operation setting the
preferred direction at each slot to its one
required late direction if present. It has
only unary interfaces. Its children are copies
of the proper written argument, given fixed
directions or unary proxies. They use the same
projections in each child wherever present.
This needs no new storage. Thus we do not
need any extension of the initial one-erasure
theorem to a cut with changed local assignments.

Suppose at least two classes remain, all continue
in the same callback, and some class has an Exit.
In the following comparisons use the dark global
supplies, restoring them after proving success.
Form one operation with a main argument c and a
separate argument dₜ for each `t ∈ Eᵧ`. Each has
the type of the original callback. Give them all
the original written callback.

```text
y (λF. y (λf. c X))

Xₛ(z₁,…,zₙ) = Fₛ (fₛ v₁₁ … v₁ₙ) … (fₛ vₙ₁ … vₙₙ)
vᵢᵢ          = zᵢ
vᵢₗ          = Qᵧ (Gₜ : t ∈ Eᵧ)                       (i ≠ l).
```

Qᵧ is the query of section 1. Choose the following
entries separately for each s,i,l.

* At an Exit class t use `dₜ F`.
* At any other continuing class t in Eᵧ, if s
  is on ρ and i is its direction there, use
  `c f`. Otherwise use `c F`.
* At a t in Eᵧ without a continuing class use
  `c F`.

These are choices for a fixed term, with no
inspection of a test at run time. Full vectors
are passed wherever F or f is written.

**Existing inside rows.** Use the actual
visited tests of section 2 for both vectors.
The two readings in the same callback agree
up to a hit or a first disagreement. At a hit,
either the outer slot answers or its chosen
inner slot does. At a disagreement both children
were visited, so Qᵧ selects. All the proposed
answers are positive because both tests pass
on the original callback. Agreement through a
terminal p also suffices.

**Exit class t.** Keep g only in dₜ, using the
erasure in all other holes. At the outer quiet
test δ every disagreement returns `g I`.
So the inner callback takes ρ with `g I` off it
and b at the end, by the erased main. This gives
a hit. Indeed put names on all exits of ρ and
at its end. With all names p it passes by
monotonicity from the actual before success
after replacing g by `λv.p`. With p at just
the end it fails. Thus it selects an exit.
For an outer shift the disagreement answer is
p since the original callback hits at that
shift. With the outer vector projecting to
the stopped slot then giving H, it wins even
against a fresh miss there. This gives precisely
the [outer reply on a visited test](first_exit.md#4-a-double-call-with-an-outer-reply).
The argument includes positions visited under g.

**Other classes.** Keep g only in c. At the outer
quiet test use the original sufficient inner list.
Two quiet copies transmit exactly the desired path.
For an inner shift a departure from ρ gets the
fresh positive `c⁻ f`. Such a departure is needed
only in a non-Path input. At Path take just
the stops on ρ. In the other direction, at an
outer shift use the fresh stops and endpoint of
Bρ(p). These suffice because the class is not
Exit. On a departure of the outer vector from ρ,
the answer is the saved positive `c⁻ F`. Otherwise
a stop on ρ answers. Thus every use here of the
query has its input in Eᵧ.

This proves the required successes with a specified
sole source hole of g for each class, including
when every class has an Exit. With the globals
supplied, the operation on the holes has order
at most four. The [sparse rule](sparse.md#3-one-test-for-a-surviving-application)
can give the quiet requirement to the specified
hole in each case, since all others were erased.
Restoring those others preserves the shift tests.
Common moves apply within a class. The designated
holes are not all the same. Thus every child has
strictly fewer classes, and can keep the full block.
The finite operations used for these splits can be
expanded in the final term.


## 4. Recovering the earlier choices at one input

Next consider intervals with the same continuing
before classes. We give the invariant first. It is
the [compatible-group invariant](ray.md#4-the-invariant-at-a-cut)
with additional terms at a **fixed** dark input.

* The earlier **written** variables are those of
  the original expression. On a row each is
  promised a projection, D or (inside) H. The
  implementation in the new syntax must dominate
  what is promised, including at a shift. We use
  the promises in descending to the next original
  argument. The actual parameters kept by the
  construction can have different entries.
* At a strict loss keep the new block in its
  actual arities. Call variables from such blocks
  raw. They are available for all later terms.
  Other blocks that we save without losing a class
  are **not** raw in this definition.
* Each ordinary group of inside rows has one
  dark input t and a common assignment of the
  raw variables. At a written variable all the
  projections in one group agree. Constants may
  differ. Keep a separate reserved group per
  current class, on its t, with the same conditions
  including the class's quiet older assignment.
  Put new shifts there. An ordinary group takes
  only descendants of its own rows. Different
  groups can have the same t.
* For each written variable x and each t have a
  term Dₓᵗ of its type on the raw variables and b.
  It must give **the exact projection** wherever
  some row of the group promises a projection,
  including the before assignment. This is required
  with that group's raw values. No condition when
  none projects. These terms are just for the proof.
  They need not work at other inputs, need not be
  small and need not agree with the implementation
  on hits or misses.

For a raw variable use itself. For a unary use I,
for a ground variable use b. A restart with a fixed
direction uses that projection. At a loss refine
the old groups and new shifts by the new raw
assignment, keeping the old terms. Before entries
of a raw variable are quiet and shift unchanged.
These rules preserve the assertions, also on
later shifts at a previously continuing class.

### One tree with the raw variables still free

At the current call write M for the original
written callback. For a fixed t supply **that
input's dark globals** in M and replace each
older written variable x by Dₓᵗ. Leave the
raw variables and the new formal slots free.
Normalize. This gives a finite first-order tree
A on those variables and b. Since we used a
fixed input the substitution was syntactic.
There is no test for t within this tree.

Reduce repeated formal slots, even through raw
nodes. On supplying the raw assignment of a
group at t we get a common tree C₀. Indeed each
actual written callback there with its slots
free is a pruning of C₀. First normalize with
the older written variables free. Wherever an
older variable projects, its term in A gives
that projection. A constant just cuts at the
corresponding point. A raw variable gives the
same value on the group. A cut is allowed to
replace a leaf too. Following repeated formal
slots by the earlier arm preserves this pruning
description. For a reserved group include the
before erasure. Up to g on its path ρ there
is no cut from an older constant. In particular
the b replacing g at its end is still there,
on the same path in C₀.

### The direction lemma

At a nonsplitting use of section 5, we will only
promise the following projections at new slots.

* In an ordinary group, use directions along
  the path γ of its C₀ from section 2.
* On the before request, use δ. In its reserved
  group use just directions of ρ. The success
  is not Exit.

**Lemma.** There are terms Dₛᵗ as above for all
these new written slots s. The same fixed t can
occur in any number of groups.

Here is a direct construction for a slot s of
arity n. Give it arguments z₁,…,zₙ. Traverse
the finite syntax of A from its root. Define
an expression at each node by recursion on
proper subtrees. During the traversal the
following marked calls always use a **fresh
copy of the whole A**, abstracted over its
formal slots, with that **one syntactic node**
edited. Its free raw variables are shared.

1. At a raw head apply it to the expressions
   of its children. A constant can end the
   reading there. For a ground head just use
   that head.
2. At a formal slot r give its children fresh
   names in the marked copy. Apply the fixed
   dark Y to this copy. If r is s, supply the
   arguments z to those names. Otherwise supply
   the children's expressions to the names.
3. At a literal b leaf put `s z₁ … zₙ` instead
   at that position in the marked copy, inside
   its slot abstraction. Apply the fixed Y to it.

All binders are fresh. The z's and the returned
child expressions remain outside the abstraction
of that copy's slots, except that step 3 uses
the local formal s itself there. The construction
therefore gives a term on just the raw variables,
b and z. The recursive calls in step 2 are not
inside their own marked copies.

To verify step 2, assign the raw variables.
Every raw projection just takes its chosen arm
in the tree. Until the desired position the
raw tests along its path all project. Editing
that syntactic node therefore edits that very
position after specialization. At an ordinary
group a requested s lies along γ. At every
preceding formal position and at s itself a
child is visited. The marked call selects
exactly the first such child. Thus the traversal
reaches s and returns the right z. This argument
uses the first visit **at that address**, even
if another branch used the same slot earlier.

On the quiet before assignment the raw variables
are dark. For every formal position of ρ the
marked call selects the indicated child by
`Y(Bρ(p)) = p`. Indeed, on giving that one child
p and the others b the callback dominates Bρ(p).
This proves the assertion for directions on ρ,
also on its shifts. If s is first used only
under g the traversal reaches the literal b
of step 3. There is no test of a raw constant
on the way to this leaf. Choose a member using
s at index j under g. In its original callback
replace that g application at the end of ρ by

```text
g (λx.s b … x … b)                           (x in arm j).
```

The erased positives are unchanged and the
quiet test still hits. So Y on this argument
gives g I. Replace g by `λv.v p`, having erased
other g's in the callback first. The marked
copy with zⱼ = p, other z's b, dominates this
inside test. Indeed C₀ only enlarged the other
branches of the erased tree at b. All the
remaining data were dark. Thus the marked
call with free names selects zⱼ. This proves
the lemma, without identifying a source of g
in unspecialized syntax.

The argument can be used anew on a repeat of
a saved block. The original argument then being
processed may be different. The lemma concerns
that use's **written** projections. The old
terms remain in scope through later steps.
There is no recursion on the size of a marked
copy in the decision algorithm.


## 5. Placement and reuse when there is no Exit

Use the same placement policy as in the
[one-path proof](ray.md#4-the-invariant-at-a-cut).
The first time a finite record occurs place
a full outer block F. At another occurrence
of the same record use that block in scope.
Fresh slots f are passed on as unary tests only.

```text
first       y (λF. y (λf. main X))
repeat               y (λf. main X)

Xₛ(z₁,…,zₙ) = fₛ (Fₛ (v₁ z₁) … (vₙ zₙ)) … (Fₛ (v₁ z₁) … (vₙ zₙ))
vᵢ z        = fₛ (Gᵢ₁ … z … Gᵢₙ)                    (z in arm i).
```

The first line for X uses the diagonal unary
`λz.fₛ z … z`. Thus first a **fresh constant**
wins, then a saved constant. Equal projections
transmit. At different projections, saved i and
fresh l, use Gᵢₗ, indexed also by s. The recursive
body uses only F and unary parameters from f.

For clarity we first specify witnesses to the
inside requirements on G. Use the position
query Pₛ of section 2, on the original written
callback M, with the following arguments.

```text
Gᵢₗ = Pₛ(F,M,z)          zᵢ = M f
                         zⱼ = L           for j ≠ i .
```

At placement L is the section 1 query on Eᵧ,
with argument for each t given by **A of
section 4 at the vector F**, using the raw
variables. If Eᵧ is empty put b. At a repeat
let L be any term hitting on all existing
inside rows of the parent. The parent body
itself witnesses existence for that specification.
No old record needs to keep its actual M.

At the inside checks we use first the promised
older values in M. At an actual implementation
these are only improved. In particular the fresh
unaries can be formed using **inside synthesis**
for each Gᵢₗ on its required positive tests with
both F and f available. The display is a witness
to existence, not a recursive call to the original
body. No obligation is imposed where this term
is not used. See section 6 for the syntax.

### Before, including immediate shifts

Keep the saved quiet δ, using the ordinary
visited shifts for the outer call at placement.
On the inner quiet test use δ. Where needed,
both projections agree. All required slots,
also those used only under g, are therefore
provided on this vector and on its shift.

With saved δ use the actual fresh shifts.
A fresh stop on ρ works directly. At a fresh
departure from ρ the position probe selects
the saved direction. It uses `M f`, a hit on
the actual fresh shift. We may promise the
stop at the departing slot instead of following
the different projection. Every earlier slot
retains its projection.

At a saved shift during placement, use the
fresh stops and endpoint of Bρ(p). They suffice.
An earlier fresh stop answers. A stop on ρ
from F is seen against a fresh hit or projection
there. At a first departure of F from ρ against
its fresh direction, the position probe selects
the fresh one. We need L. This can happen only
when using a non-Path member's shifts. Its t
is in Eᵧ. The necessary path in the erased
callback to the saved stop is present also in
A with the raw assignments, so L hits. Again
promise just the projections down to a stop,
and H there. This proves every immediate test.

### Existing rows in a reserved group

The written callback c follows ρ to a p cut
or stops earlier with p. In fact the before
erasure agrees up to older constants, and no
miss on ρ can yield an inside success. To see
this put b at the endpoint and p off ρ. Even
this fails, since `Y(Bρ(z)) = z` forces the
same selection with the side leaves replaced
by fresh names. The erased g itself is b.

Use the stops and endpoint of Bρ(p) both at
placement and fresh. The saved vectors at
a repeat are from this same list, the actual
outer shifts at placement, or δ on a later
shift from the corresponding before class.
Use the same record of ρ, δ and shift lists.
Where the two readings agree, the first stop
wins or the p cut is reached. For a saved
departure with the fresh reading still on ρ,
Pₛ selects the fresh direction if needed, as
in the before version, or gives p. Indeed on
the path to that slot there is then no p cut,
and putting p on the prescribed arm dominates
Bρ(p). A saved departure here can only have
come from a shift at placement. At a repeat
L hits on this existing row. Promise only
directions on ρ and stops, keeping agreement
with the quiet directions.

### Existing rows in an ordinary group

Take the common C₀ and its γ, e and V. Save
**the same V for every member**. At a repeat
use the same data, now for the current C₀.
Some old members may have disappeared. Write
α for a saved vector and c for the member's
actual written callback, a successful pruning.
We specify a sufficient fresh list β separately
for each α and member.

**No saved departure.** If α stops on γ or
is the projected endpoint, take the actual
visited tests for c. Common projections pass.
A fresh constant hit wins. At a saved H with
the fresh reading reaching that position,
the fresh test has H or a projection there,
unless c has already supplied p. A saved
endpoint has D after γ. No positive test we
took can project further on that same path.
Indeed that would visit a child of e. A fresh
H at e still wins. If the fresh reading instead
departs at an earlier slot from the projected
part of α, Pₛ selects the saved projection
or hits. It therefore supplies a hit using
`M f` at this actual positive.

**Saved departure.** Suppose α first departs
from γ at position w on slot s, selecting i
instead of h. Take the visits of c only up
to the first visit to the child h of w and
cut there to p. If this child is not visited
use the actual full list of c. These are
sufficient tests by section 2. At w no such
fresh test can project to a child other than h.
This follows from the first-child property
before the cut, also if c stopped earlier at
another position. The only possibly **added**
test is the projected endpoint reaching h.

A fresh departure still earlier comes from
a genuine positive, not the added endpoint.
Thus the fresh reply works there as above.
On reaching w a fresh H wins. Against fresh h
the probe gives p or selects h. It can use L.
At placement the two children at w were
visited in C₀, so the input is in Eᵧ. The
saved α projects to a slot in C₀ and has H
there. The query supplies `C₀ α = p`, even
if `c α = b`. At a repeat the current parent
inside term supplies p.

In every case we retain just the common
directions along γ, through to the supplied
p or up to a slot giving H. Give D elsewhere.
The original written argument passes these
tests. To check this last point, before the
first disagreement a fresh test following
a path never forces the argument through a
cut at b. For an actual positive this follows
by definition. For the added endpoint it
follows because that child was visited in c,
so all its ancestors were present. The
disagreement is **at** w, before the changed
child. The earlier cases with a fresh or
saved hit only shorten such paths.

This proves all the projection promises of
section 4 and verifies the two calls. At no
point do we assume that a list adequate for
Y was already passed by all prunings.


## 6. Finite count, decision and bound

Start without raw variables and with all requests
before. Use the original [sparse descent](sparse.md).
A projecting local sends a request to the selected
child. An inside hit needs no child. The fixed
operations of section 3 for a split let every child
lose a class. Unary or ground bindings can be kept
as unaries, giving a ground entry by application
at b. For a restart state, a proxy has only its
fixed direction or a constant. The ordinary
directions and the raw invariants therefore hold
until the next loss. All auxiliary calls in the
constructions are in fixed operations or inside
witnesses. The recursive calls are to original
proper argument bodies. In particular the old
expressions in the direction lemma are used only
to prove the existence of terms for inside tests.

With q initial requests take B ≥ 1 bounding
the number of possible assignments inside to
one full new block, for instance the maximum
product of n+2 over its slot arities n, including
at splits. Use

```text
c₀ = 0                    cᵢ₊₁ = B (cᵢ + 2q) .
```

This bounds the ordinary groups after i losses.
At a loss keep earlier ordinary and reserved
groups, include the new shifts and refine by
the new raw assignment. Start new reserved
groups. No ordinary group receives extra rows
within its interval except descendants of its
own members. All saved actual entries are
retained on inside descent, including through
other uses of the same global.

For section 5 record the global, surviving
classes, before paths, quiet and shift lists,
and for each numbered ordinary group its
input, common reduced tree and list data or
absence. Use c_q ordinary group numbers and
at most q reserved numbers. One can enumerate
a finite overestimate N for the number of
records. The terms representing the earlier
directions are **not** part of a record. There
is no circular bound on the number of raw
variables or older saved blocks. With the same
record, the saved values on current rows are
exactly of the kinds covered in section 5.
The maximum number of full bindings on a path
can be taken as

```text
d = q + (q+1) N .
```

Indeed there is one at most per loss and one
per record in each interval. Off the continuing
body, use [inside synthesis](cuts.md#2-a-finite-obstruction)
when only inside obligations remain. For the
auxiliary replies at any one step we need the
globals, the bounded full blocks, the current
fresh slots and old unary parameters. The
[inside syntax bound](colours.md#3-a-finite-list-of-operations-for-the-syntax)
therefore applies with d fixed. It allows
arbitrary words of the old unary variables.
The diagonal and each separate v in section 5
are unary uses of such fixed operations, with
fresh binders. The projection decision used
for the finite global tests is the repository's
[application of Padovani's theorem](../../../research/observations.md#projection-targets-at-every-order).

Apply [bounded promotion](promote.md#6-termination-and-scope),
using the [unary decision](colours.md#6-the-finite-calculation).
The count justifies coverage. The finite procedure
checks actual expressions in this syntax, so a
positive answer gives a term after expanding
all definitions. Normalize, undo any padding
and use the spare convention. If the resulting
long body has ground-head height a, take M ≥ 1
bounding the total number of successor tests
across all children from one original row at
a move of the [single-source rules](tokens.md).
Use the computable bound

```text
q M^a .
```

It bounds all rows at a cut and thus also the
simultaneous local returns for this witness.
Use zero after rejection, take maxima across
preparation choices and sum over lists when
needed. This is a sufficient bound obtained
through a decision, with no claim of minimality.


## 7. Two positions using the same binary slot

Use `P = o → o → o`, `C = P → P → S → o`.
Let L,R be binary left and right. Let K make
a constant unary and use D at the required arity.
Consider these two dark supplies of `y : C → o`.

```text
N c = c L D (K (c R R (K (c L L I))))
T c = c L (λx z.c R R (K x)) D .
```

### Why the address matters

On N use the common tree and the shorter pruning

```text
C₀ f r u = f (u (r p b)) (r b (u b))
c  f r u = f p b .
```

The trace through C₀, writing 1 for left, 2 for
right and ε for the root, is

```text
ε, 1, ε, 2, 22, ε, 1, 11, 111 .
```

The first child path is 111. Its r is at 11
and takes L, although the earlier r visit
at 2 takes R. Replacing **all** uses of r
by a probe on two names selects the second.
The position test with F = (L,L,I) selects
the first. This is an example where leaving
the other occurrence unmodified is essential
to the query.

The outer stop at address 2 is `(R,H,D)`.
It misses on c. It hits on C₀. Against the
fresh endpoint at child 1 of the root,
the direction comparison needs exactly that
reply. Replacing the common tree by c loses
this particular test. The original call on c
already hits, so the example does not claim
that every possible list must use this test.

### Recovering a direction under g

On T take

```text
m f r u = f (g (λx.r x b)) (r b (u b)) .
```

Then T m gives g I. At g, r sends its x into
the right branch of a second call, where r
takes R and u gives back x. Cutting off that
right branch gives `g (λx.b)`. The path before
g is just f at L, so this is Late. The marked
leaf test in section 4 changes its erased b
to `r z₁ z₂`. Applying T selects z₁, not z₂.

A single earlier raw binary X can put two cases
in the same syntax. At this same fixed T take

```text
A f r u = X (f b (r b (u b))) (r (u b) b) .
```

With X left the late query needs r at L as
above. With X right the first visited child
of the root r is its second. The expression
of section 4 gives these two directions using
X. No one constant projection would do both.

### Combining a switch and a late use

Give the formal parameters `y : C → o`, `m : C`
and `q : P` the following four assignments.
As usual allow the spare b.

| y c | m f r u | q |
|---|---|---|
| `N c` | `f (u b) (g (λx.r b x))` | L |
| `T c` | `f (g (λx.r x b)) (r b (u b))` | R |
| `c L R I` | `g (λx.f (r b x) b)` | D |
| `c R L I` | `g (λx.f b (r x b))` | D |

The term `y m` works. This tests a transformation
of a known solution. The orders of y,m,q are
4,3,2 and abstraction gives order five. At N
the first slot uses L and the second call gets
to g on R. The other two slots in that call
can use R and the last constant, respectively.
This is Exit. The T case is Late. The two
literal rows are Path and give opposite late
requirements on both f and r. The query q
works on the first two inputs. The others
can never visit two children at one position,
and their successes are all Path. In the
section 3 operation keeping g just in the
N side works on exactly the first row, and
keeping it just in main works on the last
three. There is no single selector required
to tell **all four** inputs apart.

Omit the first row and q if desired. T is
then the only possible exceptional input
and the double application of section 5
applies even with the two opposed late uses.

## 8. Checks and scope

Run `python3 -B first_child.py`. The
[checker](first_child.py) uses local typed
terms, including the two position tests, the
three-row placement and the four-row split
with the sources erased separately. It checks
the pair of directions on the raw X and 270
further marked answers on a fixed sample.

On the types of section 7 there are 1,228
reduced inside trees. It compares an independent
trace computation to long normalization on
all of them for five supplies, giving 6,140
traces. The fifth supply, in addition to the
four in the table, is

```text
c L L (K (c R D (K (c L R (K (c L L I)))))) .
```

For the placement test take each single cut
to b or p at every address, allowing unchanged
copies, and two specified prunings. There are
36,814 successful cases including repetitions.
For each different clipped test tree used,
check its generated list against all 48 slot
assignments. The comparison checks 347,073
pairs of saved and fresh tests. It uses the
fresh reply 12,364 times and the saved reply
3,620 times. In four of the latter comparisons
the current callback misses on the saved test.
In 177 cases more than one branching position
uses a saved reply. These finite tests do not
implement the general decision.

The remaining restriction is real. Remove q
from the four-row table. On the first two
erasures, relate ground results when they
agree or at least one is b. At arrows require
preservation on related arguments. N and T
are related. At the outer call both give L
at f. At r one gives D and at u the other
gives D. The erased m's are also related.
Both cut subtrees to b in the common term
`f (u b) (r b (u b))`. For related arguments
the cuts can only change a ground result
to b, by the flat order with bottom b. Thus
no query can separate these two erasures.
The original answer still works.

The proof as given needs a way of answering
a saved departure **on all
the relevant inputs at once**. Each input can
have its own recovered directions in section 4.
They need not be realized by one term on all
the inputs. Also section 3 used a selection on
the inputs needing alternative replies. An
arbitrary list at J is still open in this work.
