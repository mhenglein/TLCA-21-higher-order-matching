# An inside return when another callback changes

**Ordinary theorem for review.** At `J = λg.g (λx.x)`,
a call keeping all the before requests can have several
callbacks. The inactive callbacks, called siblings here,
can still determine what happens when it returns inside.
We give a finite test under which this causes no problem
for [the construction with a saved block](ray.md).
It yields a computable bound on simultaneous local
returns at order five. There can be any number of
requests, callbacks and slots.

In particular, allow any number of parameters with one
callback of arbitrary arities and **any number of further
ground arguments**. The inside test on the siblings is
then automatic. The before test still concerns how a
call which needs opposed directions can use its slots
before reaching g. With **two before requests and just one
branching slot per such callback** the before test is
automatic too, with any further unary and ground slots.
Other parameters binding only unary and ground slots
are unrestricted.

The new point is a simultaneous choice across rows whose
other arguments have changed. A saved slot can miss on
a short path. If another row needs a fresh constant hit
there, take that hit **before** consulting the saved slot.
Section 6 gives a case where this change is necessary for
the stated construction, and a different one where it
does not suffice. The latter involves a projection.
[Changing arguments at storage](outer_siblings.md)
handles that example and gives a further theorem.

This is a mathematical draft with [bounded checks](siblings.py).
It has no independent review or Lean verification.
For two before inputs compare the [union argument](union_probe.md).
Here a global query distinguishing the inputs may exist
and may miss on other inside rows.

## 1. A test on the given inputs

Use the [finite preparation](rows.md#3-removing-nesting-from-the-input)
for repeated and nested uses and the [pure and open
conventions](uniform.md#1-scope-and-the-spare). Use αβη
equality on long normal forms, capture-free simultaneous
substitution and fresh binders. Order is one on the
atom o and `max(1+domain order, range order)` at arrows.
Write `S = o → o`, `I = λx.x` and `g : S → o`. The
target J has order four. For one unknown of order at
most five, seek a ground body over its leading parameters
(globals) and a spare b. It cannot name g or the pin p.
Use q before requests over b,g asking for g I, and r
inside requests over b,p asking for p. Leave inside
requests inside. Add the erased before inputs d to the
pool of possible inside inputs. Erasure sets g to `λu.b`.

A global y has type `C₁ → ... → Cₖ → o`. Each
`Cᵢ = B₁ → ... → Bₘ → o` has its own list of slots
`Bⱼ = oˢʲ → o`. The list may be empty. A branching
slot has at least two ground arguments. A quiet entry
is D (constant b) or a projection. Inside we can also
use H (constant p). Use the [positive order](rows.md#1-terms-and-levels),
including the shift on before comparisons.

Choose a callback i. Fixing values s for all siblings,
let `Y_s(c)` mean y with those siblings and c at i.
For a list σ of distinct slots of i with one specified
direction each, `Bσ(z)` follows these directions to z,
returning b off the path. Similarly `Tσ(z)` returns p
off the path. Abstract over all the slots. At the
empty list both callbacks are constantly z. Use a fresh
ground variable for z in the probes.

### Before

Check each y and each possible subset of before
requests. Independently on each request take its
erased y, dark siblings s and a successful before
callback c in the **same** position i, so `Y_s(c)`
gives g I. Here and below the siblings at one
request need not be those at another. Check at least
one of the following two alternatives.

1. On each branching slot of i all directions first
   required **under g** agree wherever specified.
2. On each request the successful application of Y_s
   has a met [sparse move](sparse.md#2-the-finite-menu)
   whose quiet continuation δ agrees with each of its
   shifted tests wherever both project. Also require
   the inside test below for this y,i.

For 1 use the [late-direction test](retry.md#1-the-finite-test).
For a quiet hit, a slot is used if replacing its
projection with D loses the hit. Among these it is
first needed under g if replacing the projection by
constant g I also loses the hit. All met moves for the
application choose the [same endpoints](retry.md#2-the-projection-is-intrinsic-to-the-call).
In 2 the tests concern the **one-argument partial
application** Y_s. Take separately all positive
inside tests of the siblings.

### Inside

For each input in the pool use the actual inside y
and vary the siblings. For each σ and for L equal
to B or T require the following implication for all
pairs s,s′ of compatible sibling tuples.

```text
Y_s(Lσ(z)) = z    implies    Y_s′(Lσ(p)) = p .              (1)
```

Compatibility means that corresponding trees agree on
heads wherever both have slot nodes at a common address.
First prune a repeated use of a slot on a path by taking
the arm selected earlier. At a constant the path would
already have stopped, so this preserves all tests.
Arbitrary cuts at b or p are allowed. Ground siblings
have no slots, hence are compatible in all combinations.

These tests are finite. Use the [lists of denotable
values](rows.md#2-computing-the-finite-data) for moves
and late directions. Inside, list the finite pruned
trees themselves. Each slot can occur at most once
along a path. The open test for z can also be done
by trying b,p at that position and requiring the
two different results. In the free result only b,p,z
are possible. For ground siblings alone leave a separate
ground name free at each. A result z after supplying
b or p must already be z. Thus (1) is automatic in
that case. It also holds when all uses of a sibling
are on fixed arguments independent of the distinguished
callback and any enclosing binders, since those uses
can be treated as ground names.

When there are two before requests and one branching
slot, failure of 1 requires that slot first under g on
both. The paths up to g then use only unary slots.
Any hit of the erased callback on either request
must stop with H at such a unary. Use these prefix
stops, with D elsewhere, as shifted tests. They
imply all the old positives and agree with δ.
This proves the assertion in the introduction.
## 2. The fresh test goes first

Write F for a saved block and f for a new block of
the same types. Let A be a term giving p on every
existing inside row of the parent. It needs no fresh
slots and it need not hit on a new shift. At arity
s > 0 use

```text
u z    = f z ... z
vⱼ z   = f A ... A z A ... A          (z on arm j)
X z₁ ... zₛ = u (F (v₁ z₁) ... (vₛ zₛ)).
```

At arity zero use f, which can be supplied as a
constant unary applied to b. X implements the
corresponding written slot. At identical quiet
entries it reproduces that entry, also on shifting.
For existing inside rows let α supply F and β supply f.
The table n is

```text
β a constant             β
β projects, α constant   α
same projection          that projection
different projections    H .
```

Only the last line uses A. In particular n(D,H) is
H and n(H,D) is D. For a partial direction list
ρ let nρ weaken every projection outside that list
or in the wrong direction to D. Such weakening
is only a promised lower bound. Never assume the
operation can see ρ.

## 3. A path in a family of partial applications

Fix one inside y. Consider any finite group of
successful pairs `Y_s(c)`. In each position the
argument trees are prunings of a common tree with
cuts to b or p. Take out repeated reads as above.
The inside test (1) is in force.

**Lemma.** There is a common path ρ such that
the minimal positives V of `Tρ(p)` suffice as tests
of the distinguished argument of **every** Y_s.
Moreover, for each α in V and each actual pair
`Y_s(c)`, the following fresh tests suffice for Y_s.

```text
{ β | c(nρ(α,β)) = p } .                                   (2)
```

Sufficiency means every callback passing those
tests gives p under the indicated partial application.
There is no demand that c itself pass V.

**Agreement of holes.** Plug the same open callback
into every Y_s, using b,p and any distinct fresh
ground names. Whenever two answers are among the
fresh names, they are the same. Indeed each tuple
of siblings is a common tuple with subtrees cut
to b or p. Replace every constant leaf and every
possible cut by a separate optional unary guard
(identity or a constant) on the common tree, using
b below a leaf. This works even for a ground sibling.
With the guards free the normalized result is a
word of guards on b, p or one fresh name. To end
at a fresh name every guard reached must transmit
it. The claim follows. This argument is valid with
repeated calls, also inside another callback.

**Choose ρ.** Start with σ empty. At every step
`Y_s(Tσ(p)) = p` for every member. This holds at
the start by monotonicity from the original success.
For any proper prefix τ built so far it holds too.

If, in c, following σ reaches b at a prefix τ
(including at its end), then `Y_s(Tτ(b)) = p`.
Indeed c is below that callback. If it reaches p
there, `Y_s(Tτ(p)) = p` by the invariant. Otherwise
it needs the next slot u at the end of σ. All
such members have the same u by the common tree.
If there are none, finish at ρ = σ.

Probe on each member with fresh ground names.

```text
Y_s(Tσ(u z₁ ... zₐ))
```

Here u has arity a. The notation places the node
in the callback body. If the result is zⱼ anywhere,
extend σ by u at j. There can be only one such j.
That member returns z on the longer T path by
putting z at j and p on the other arms. By (1)
all members satisfy the invariant at the new path.
In fact on the displayed probe all members return
p or zⱼ, since all holes p must give p.

If there is no named answer, finish at ρ = σ.
Each member needing u answers p on this last probe.
Putting all the holes to p improves its own tree,
so it cannot answer b. Thus on such a member

```text
Y_s(Tρ(u b ... b)) = p .
```

This includes a ground slot. Other members may
well answer b on this probe. The distinction is
why the saved tests stop **before** u. The procedure
terminates since a path uses each slot at most once.

**Fresh tests.** The saved list V comprises

* each initial segment of ρ ending just before
  a slot with H or a different direction there,
* all projections on ρ with D elsewhere.

Use D outside the named coordinates in every test.
These are exactly the minimal positives of `Tρ(p)`.
Fix a member. Its own c follows ρ until one of
the following endings, at a prefix τ.

| Ending | Callback known to give p under Y_s |
|---|---|
| b | `Tτ(b)` |
| p | `Tτ(p)` |
| Final u, with τ = ρ | `Tρ(u b ... b)` |

First suppose α follows all of τ. Take β from
the minimal positives of the indicated callback.
On earlier departures of β, n gives H at the
departure, since α is the prescribed projection
there. Otherwise either c ends at p or the final
slot must receive a fresh H. The latter gives H
**even against the saved D**. In the b case there
is no test following all of τ. The retained
projections are all in ρ.

If α departs strictly before finishing τ, let ν
be the preceding prefix and w the departing slot.
For α giving H use the positives of `Tν(w p ... p)`.
For α choosing k off the path use the same callback
but put b on its k-th arm. Both suffice at Y_s by
the probe which extended ν. It returned p or the
name in the chosen **path** arm. At a prior departure
of β we again get H. When w is reached, β must hit
or project, avoiding k in the second case. Thus n
hits there as well. This proves (2).

The use of fresh priority is consistent at the
earlier H of α because the fresh tests in that
case specifically require w to be nonmissing.
Using merely `Tν(p)` would not give this fact.
## 4. Before and the rows from its shifts

Fix one of the successes of alternative 2 in section 1.
Use its dark partially applied Y_s and quiet δ. Read
the reduced c at δ up to g. Let ρ be this path and
let τ give its indicated projections, D elsewhere.
For each position of ρ take the preceding path
projections and H at the position, D elsewhere.
Write S for this list of stops. Each shifted hit
in the chosen move must follow the indicated path
to one of these stops. Indeed there is no opposing
projection and erasing g ends the path at b.
Each stop works on the erased callback. Use δ
and S as the new sufficient move.

We have `Y_s(Bρ(z)) = z`, since at z = g I the
callback passes δ and S, and y and its siblings are
dark. This holds also for each prefix ν by putting
p at the end and using monotonicity. At the given
dark input there is no p in the result with z free.
The list `V = S ∪ {τ}` of minimal positives of
`Bρ(p)` thus suffices inside.

Now take a group of inside rows on the same dark
global tuple. On each earlier written local require
agreement on projections with one another and with
the before request. D and H can vary. Assume the
same written application succeeds on each row.
With the actual earlier entries, call the siblings
s′ and the distinguished callback c′. On erasing
g at the before request the sibling trees are
compatible with s′. Normalize with older variables
free and take the common projection at every one
that can project. An assigned constant only cuts a
subtree there. The same argument shows that c′
follows ρ up to a possible cut at p or b and ends
at p or b. If no earlier cut occurred the erased g
itself supplies b.

By (1), `Y_s′(Bν(p)) = p` for every prefix ν.
So V still suffices for Y_s′. If c′ hits p on
the path, it passes all of V. If c′ stops at b
after ν, we claim that `Y_s′(Bν(b)) = p`.
If this failed, the open `Y_s′(Bν(z))` would
have to select z. Give all off-path leaves their
own fresh names in this computation. They were
b. The answer z forces the same z with the names
free. Thus `Y_s′(Tν(b)) = b` as well, contrary
to success on c′, which is below `Tν(b)`. So at
this row use only the stops in ν as fresh tests.
They are sufficient and c′ passes them all.

Combining any two tests of V by n retains the
earlier stop, or τ when neither stops, up to
irrelevant later entries. Combining δ with any
test of V in either order dominates the latter.
No disagreement is involved. Therefore with a
saved test from V or δ the fresh tests just given
always suffice, using only written entries agreeing
with δ. For a new shift with saved δ use S. At
a first placement, on an outer shift in S the
inner call can take all of V. Every combination
then has a stop, as required on the erased c.

## 5. Descent and bound

Here are the details connecting the argument to
the [bounded promotion calculation](promote.md).
Follow a successful written body down its syntax.
Keep promised entries of its written locals and
their implementations, which dominate those entries
on each row. Use the written entries when examining
the next step. In each interval where the before
set is unchanged, keep ordinary inside groups
with one global input each, agreeing on projections
of earlier written locals. Initially give each
inside row its own group. Reserve also a group for
each before request, initially empty, for the rows
first shifted from it in this interval. Maintain
the additional agreement in section 4 in each
reserved group. Ordinary groups gain no new rows
except descendants of their own members.

At a local follow the actual written projections
or discharge a hit. At a global head on each
before request distinguish the site supplying the
surviving g as in the [sparse rule](sparse.md).
If the head supplies any, or different children
supply different requests, use an ordinary step
retaining the new block at each child. This costs
one promotion and strictly decreases the before
count on every child. With no remaining before
requests use [inside synthesis](cuts.md#2-a-finite-obstruction).

Otherwise use the common position i. Erase g
in the head and the siblings at this step.
In alternative 1 [restart on mismatch](retry.md#3-restarting-on-a-mismatch)
in **all** branching slots of every argument,
taking the common late directions in i. This
preserves every inside test and each quiet hit,
so preserves success. All new children have
unary or ground parameters. Use ordinary moves
at this implemented operation, observing that its
children are copies with literal projections or
unary proxies substituted for the original slots.
No new conflicting projections arise. All shifts
retain the previous quiet entries. This also
handles several inactive arguments at once.

For alternative 2, first treat the siblings as
fixed. Use the operation in section 2 in i.
On the first instance of a record use

```text
y[ i := λF. y[ i := λf. N ] ] .
```

The brackets indicate calls with the same siblings
at both levels. On a repeat use just the inner
call with the saved F. The continuing body in N
is abstracted over the new **unary** parameters.
It implements the written block as X, using those
parameters and F.

* Before supply δ twice on first use, with the
  two lists of shift obligations in section 4,
  and once on a repeat. The saved quiet assignment
  is still δ. Use section 4 on the reserved groups.
* In each ordinary group use section 3, with the
  actual siblings on each row. The common-tree
  hypothesis follows by normalizing with the
  earlier written variables free and following
  their common projections. At placement, for
  every α in V take the indicated sufficient fresh
  tests. At a repeat every earlier α is still in V,
  so use just the fresh tests for that α. Use nρ
  for the written entries. The written continuation
  still succeeds and projections in the group agree.

The record includes the y and i, before indices,
δ and paths for the before requests, and the path
or absence for each numbered ordinary group.
The **same V** serves all sibling assignments of
a group. No previous choice of the fresh tests
is required again. A row first shifted later
inherits δ at an older saved block. This accounts
for the extra possibility in section 4.

To implement the siblings, impose all their original
positive inside tests on all current inside rows
and on the erasures with the quiet before assignments.
The original argument is a witness to these tests.
Choose an inside solution for each independently.
A sibling can now only improve on its fixed value,
including before by the [erased argument lemma](sparse.md#1-inside-observations-of-an-erased-argument).
Use these implementations in both calls, independent
of F and f. Likewise obtain A on the parent inside
rows alone. These are [bounded shapes apart from
words of older unary names](colours.md#3-a-finite-list-of-operations-for-the-syntax).
A saved block at full arity belongs to the finite
extended global vocabulary. The comparison for
fixed siblings is legitimate before inserting
these implementations. In particular no application
of (1) to improved siblings is needed.

Each step of this existence argument descends in
written global depth, with a secondary induction on
syntax size at locals. An implementation of a new
operation does not count towards this depth. At
a restart the copied subterms substitute only
projections and unary proxies. A record costs one
promotion at first use and none subsequently.

Use [the group count](ray.md#5-count-and-decision).
Let B ≥ 1 bound the number of assignments to any
fresh written block including at a restart. From
`c₀ = r` take `cᵢ₊₁ = B(cᵢ + 2q)`. At a strict loss
retain each group, allow one extra group per new
shift origin, refine by the new block, and reset the
reserved groups. This uses at most c_q ordinary
groups. Count a finite overestimate N of records
with those group numbers. There are at most

```text
q + (q+1) N
```

promotions on any syntax path. This gives the
required finite library and budget for the
[termination lemma](promote.md#6-termination-and-scope).
Every represented answer expands to a real term.
The proof above ensures coverage. After a negative
decision take zero. Otherwise print an answer or
enumerate after the decision. Expand, perform the
pure substitution if needed and normalize. If h is
its long ground head depth, and M ≥ 1 bounds the
[original tests per row per child](tokens.md#2-a-smaller-kind-of-move),
`(q+r) M^h` suffices for simultaneous local returns.
This follows by the original menu completeness and
multiplying row counts. Take the finite alternatives
of the input reduction as usual.

## 6. Why the two changes differ

Let `P = o → o → o`, `C = P → o`, L,R the two projections,
K t unary constant at t and K₂ t binary constant at t.
Use `y : C → o → o`, `e : P → P → o` and `v,b : o`.
The body, abstracted over these parameters, has order five.

```text
y (λF.y (λf.e F f) v) b
```

Use the following three rows.

| Row | y c d | e F f | v |
|---|---|---|---|
| First before | `c L` | `g (λx.F (f x b) b)` | b |
| Second before | `c R` | `g (λx.F b (f b x))` | b |
| Inside | `c (K₂ d)` | `f b b` | p |

The body hits everywhere. In the inside row the first
callback is constant p. The second starts with f.
Both scans stop at the empty path. The first placement
gives the saved slot D. At the repeat the fresh slot
is H. Using the older [saved-first operation](ray.md#1-terms-and-the-operation-on-slots)
here gives D and loses the hit. Taking the fresh
diagonal first gives H. It preserves both opposed
projections under g. The new operation is needed
for this **particular reuse**, not for existence of
an answer on this list.

**Limit of common storage.** Change the sibling type
to S and take

```text
y c d = c (λl r.d l) .
```

At one inside input suppose the sibling is `K b` on
one row and I on another, for example from an older
unary parameter. These are compatible. The active
callback is constant p on the first and `λf.f p b`
on the second, also compatible. Both applications hit.
On the first partial application the probe `λf.f z b`
gives b. On the second it gives z. This fails (1).

Every sufficient saved list for the first partial
application must contain D. Otherwise `λf.f p p`
passes it but fails that application. With saved D
and fresh L the new table still gives D, so the second
callback loses. Equivalently (2) cannot be sufficient
since its tests omit L and `λf.f b p` passes its
possible hit test but fails at L. This rules out
taking **one common V with the stated table** on all
such families. It does not rule out changing a sibling,
using a different representation or bounding the
original search.

**Checks.** Run `python3 -B siblings.py`. The typed
terms include the placement and repeat above, both
orientations of the before requirement and the
binary table on both pins. The obstruction also
checks all 16 lists without repetitions. For one
binary and one unary slot, the program takes the
96 productive inside tables from [the one-callback
checks](ray.py) and the constant-hit table. It
keeps 1,355 unordered pairs with repetition passing
(1) and the probe agreement test. For each pair and
both possible root slots it takes all successful
prunings in the group and tests (2) on all 24 callback
tables. There are 116,470 saved-test and successful
callback comparisons. The pairs overestimate what
one supplied y with varying siblings can do. These
finite checks do not prove the general statement.
