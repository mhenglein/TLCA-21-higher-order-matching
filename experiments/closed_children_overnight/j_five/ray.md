# One path in a callback and an extra outer call

**Ordinary proof for review.** At `J = λg.g (λx.x)` consider
order-five matching where every leading parameter of order
four takes a **single** callback. Its slots can have arbitrary
ground arities, including zero. The initial inside inputs
are unrestricted. The following finite test concerns only
the before inputs. It gives a computable sufficient bound on
simultaneous local returns.

* At each such parameter y on each before input erase g
  in its supply. At every successful application of this
  dark y to a before callback c, require a sufficient
  [sparse move](sparse.md) met by c. Its continuing test
  δ and **each** of its shifted tests must agree wherever
  both entries at a slot are projections.

No agreement **between requests** is needed. This includes
any number of the [chains](merge.md#3-chains-of-calls)
on the before inputs, even if the same parameters have
entirely different behaviour inside. It does not cover
[a forced change of branch](#7-boundary-and-checks).

The new part is [the inside lemma](#2-one-path-for-many-inside-rows).
It works for every supply of the indicated type. Apply y
twice the first time a record occurs. The outer application
saves selectors for later use. Its callback can meet tests
that the **original** callback failed. At later occurrences
use only the inner application. Though some actual selectors
may disagree, at each new slot the original body now needs
at most one projection per group of inside rows. This is
the invariant that lets the construction repeat.

The decision step uses the earlier [bounded promotion lemma](promote.md)
and its [interval calculation](common.md), as well as
[inside synthesis](cuts.md) based on Padovani's cellularization.
This is a mathematical draft. It has no Lean check or
independent review.

## 1. Terms and the operation on slots

Use the [two levels](rows.md#1-terms-and-levels). There is one
atom o of order one, arrow order is the maximum of one plus
domain order and range order. Use long forms, αβη equality
and simultaneous substitutions avoiding capture. Take
`S = o → o`, `g : S → o`, `I = λx.x`. The target J has order
four. A prepared list for one unknown asks for a common ground
body over its leading parameters (globals), its current local
variables and the spare b. The body cannot write g or p.
Before inputs are over b,g and require `g I`. Inside inputs
are over b,p and require p. Erasing g to `λv.b` shifts the
before globals to their dark inputs. Use the [open or pure
conventions](rows.md#1-terms-and-levels) including the pure
inhabitation check. The finite preparation allows repeated
and nested occurrences.

A global y of order four here has type `C → o` where
`C = B₁ → ... → Bₙ → o` and `Bᵢ = oˢⁱ → o`. Lower orders
are unrestricted. The condition above is effective by the
[denotable lists](rows.md#2-computing-the-finite-data).
Every before success of a dark y needs a continuation since
y has no g. A slot inside takes a miss D, a constant hit H
or a projection. For a ground slot D and H mean b and p.
Before continuations use projections and misses only.

For a saved block F and fresh block f implement one
original block by the [combination](merge.md#1-the-two-path-comparisons)

```text
vᵢⱼ = λz.fᵢ A ... A z A ... A              (z at j)
xᵢ  = λz₁ ... zₛ.Fᵢ (vᵢ₁ z₁) ... (vᵢₛ zₛ).
```

At arity zero use just Fᵢ. Only the unary v's need be
passed from a fresh binding. A is an inside solution at
the **parent**, before taking the step, independent of
the new slots. On its existing inside rows A gives p.
At the new tests shifted from before we will never need
A to hit. For inside entries a,b′ of Fᵢ,fᵢ the table m
on existing inside rows is

```text
m(D,b′) = D                     m(H,b′) = H
m(Πⱼ,D) = D                     m(Πⱼ,H) = H
m(Πⱼ,Πⱼ) = Πⱼ                   m(Πⱼ,Πₖ) = H  if j ≠ k.
```

Use it componentwise. On any two identical before vectors
δ it implements δ, also on shifting. Only the last case in
the display ever needs A. For a partial assignment d of
one projection per slot write m_d for m with every resulting
projection **other than the one specified** weakened to D.
If d gives no choice at a slot, weaken all projections there.
This is a lower bound, not another implementation.

## 2. One path for many inside rows

Fix an inside y. Consider any nonempty collection of inside
callbacks c on which it succeeds. Suppose their trees are
obtained from one tree by cutting off subtrees at b or p.
Leaves may also change to b or p. Internal nodes are slots,
with one child per argument. A ground slot has no children.
We may reduce a repeated visit to a slot on a path to the
projection already taken. This preserves the table, since a
constant would already have stopped the path. Use this
reduction on the common tree and on the prunings. At a
retained node they still agree. The height is now bounded
by the number of slots.

**Lemma.** There are a partial assignment d and a finite
list V of tests sufficient for y such that, for every α in
V and **every** c in the collection, the following list of
tests β is also sufficient for y.

```text
{ β | c(m_d(α,β)) hits }.
```

Sufficiency of a list means that any inside callback meeting
all of it makes y hit. There is no requirement that c itself
meet V or the β list. We can use the list without assuming
that weakening m to m_d is definable.

**Paths.** For a list ρ of distinct slots with a specified
projection at each one, write Tρ(z) for the callback which
follows those choices to z and returns p on every other
branch. The end z can be replaced by a subtree. Its tests
are ordinary positive tests on all slots. In particular
Tρ(p) hits at the following vectors and their extensions.

* On a strict prefix give just the indicated projections,
  then H at the next slot or a different projection there.
* Give just the projections on all of ρ.

Unspecified entries are D. This list suffices to imply all
positive tests of Tρ(p), by monotonicity. A list implying
the positives of any callback on which y hits is sufficient
for y. We will also stop with a particular final slot, with
b in all its branches. Then the second bullet is replaced by
the path projections followed by H at that slot.

**Choose the path.** Start at the empty path. At a running
prefix ρ we have `y(Tρ(z)) = z` for a fresh ground name z,
and every actual callback follows the prefix or stops earlier
with p. Initially the result on a constant z is p or z or b.
At p take V empty, since y already succeeds with bottom.
At b there could be no successful callback. These assertions
follow by substituting b or p for z and using monotonicity.
At a running prefix no callback reaching its end can have
b there. It would be below Tρ(b), which fails.

If all callbacks already stop with p at or before the end,
finish with Tρ(p). Otherwise the common tree specifies
the next slot u of arity s. Evaluate

```text
y(Tρ(u z₁ ... zₛ))
```

on distinct fresh ground names. Here u is the formal
slot, with its usual binding in the callback. The result
cannot be b, since setting every zⱼ to p would then
contradict success of a callback reaching u. A p result
lets us finish with `Tρ(u b ... b)`. This covers a ground
slot too. At a result zⱼ extend ρ by u with choice j.
Setting all the other holes to p gives the required open
identity for this longer path. The procedure must end.
This use of holes is related to the [scan of partial
trees](focus.md#2-a-scan-that-preserves-all-inside-hits).

Let V be the listed tests of the finishing callback and d
the projections in the final path. By construction V is
sufficient for y.

**Check a saved test α.** Let σ be the prefix on which α
gives the specified projections up to its first exit.

* At a hit of α immediately after σ, use all positives of
  Tσ(p) for β. A β leaving the path sooner gives a hit by
  m, and one following σ finds the hit of α. An earlier
  cut of c on this path gives p as well.
* At a different projection k of α on u immediately after
  σ, use the positives of `Tσ(u p ... p b p ... p)` for β,
  with b only at k. This callback succeeds since the probe
  at σ chose another index j. On reaching u, β must give
  H or project away from k, so m again hits.
* At the terminal projection list of Tρ(p) use its own
  positives for β. On following ρ the callback itself
  supplies p, possibly sooner.

These β lists are sufficient by the open identities. The
only projections followed in the comparisons belong to d,
so they survive weakening. This proves the lemma. The
branches of the common tree away from the path need
no agreement beyond the stated pruning hypothesis.

## 3. A before path and its shifted rows

Take a successful before application with y dark and use
the hypothesis to choose δ and the shifted tests. Supply
the actual before globals and older locals in the callback
leaving just the slots free. Read its reduced tree at δ up
to the first g, recording the projected slots in order as
ρ. Write τ for just these projections with misses elsewhere.
For each position i in ρ let Sᵢ have the preceding path
projections, then H at i and misses elsewhere.

The original shifted tests can be replaced by the Sᵢ.
Indeed on erasure of g a successful shifted test must reach
a hit before g. Until then it follows the path since there
are no conflicting projections and it cannot miss. It
therefore dominates one of the Sᵢ. Each Sᵢ itself hits on
the erased callback. We now have a sufficient before move
with δ and all Sᵢ, where the latter can be empty.

Let Bρ(z) be the path callback with **b** off the path.
It follows that

```text
y(Bρ(z)) = z.
```

In fact Bρ(g I) passes that before move. Since y is dark the
open result must be z. For any prefix σ, Bσ(p) dominates
Bρ(p) inside, so `y(Bσ(z)) = z` too. Replacing the off-path
misses in Bσ by p preserves this open answer. To see this
give these leaves different fresh names first. If setting
them to b selects z, the unreplaced result had to be z.
Thus `y(Tσ(z)) = z` also. This argument uses the **before**
move including all demands under g. An open identity on the
erasure alone need not justify a before move.

Use as inside list

```text
V = {τ} ∪ {Sᵢ | i in ρ}.
```

It is the set of minimal positive tests of Bρ(p). In
particular it is sufficient inside. A callback passing V
hits at every extension of a listed vector.

**An older assignment from this origin.** Let an inside
input use this before request's erased globals. Suppose
its older entries have no conflicting projections with
those of the before request. If y hits there on the same
written argument, that inside callback passes V. Normalize
the before argument leaving older locals and slots free.
Along the path taken before, the inside reading either
takes the same choices of older locals or meets an earlier
constant. If it finds an old miss or reaches the erased g,
the callback is below Tσ(b) for the prefix σ read so far,
contradicting the open identity. Thus an old hit is found.
This proves all the claimed tests, also if a slot or an
older variable occurred several times. See the [prefix
comparison](aligned.md#1-a-prefix-lemma).

**Use twice.** On V the combination m of any two tests is
the earlier stopping test, with τ last. Combining δ in
either order with a test of V gives an extension of that
test. The blank coordinates do not require any value.
In particular no comparison involves a mismatch of
projections. An inside callback passing V therefore still
passes on the combined vectors for any saved test in V
or δ and any fresh test in V.

For a **new shift** use an outer Sᵢ and all fresh tests V.
The result always dominates some Sⱼ, even at fresh τ.
This works on the erased original callback, without any
old hit. With outer δ and a fresh Sᵢ the result dominates
Sᵢ too. With two before δ's the implementation gives δ.
These are all the tests needed at a first placement. They
explain why the auxiliary can come from the parent.

## 4. The invariant at a cut

We construct a representation of a successful original
body by descent on that body. Keep two descriptions of
its bound locals.

* A **written** local is a parameter of the original
  body. Each row has an entry to be given to that body
  as a lower bound.
* Its implementation in the constructed syntax can use
  a saved block and unary parameters as in section 1.
  Keep the actual test data for these parameters too.
  On each row the implementation must dominate the
  written entry, including on shifting a before entry.

There may be unboundedly many written locals. Only
boundedly many saved blocks will be needed. Implementations
are applied to the ground children at an original local
head. Their lower bounds justify the usual local move.
In particular all tests on a written child can be made
with the promised entries rather than with stronger ones.
The extra physical variables used to implement a written
local are **not** independent heads in the original body.

Use the [sparse descent](sparse.md) on the original body
as follows. With before set Q nonempty, an interval
continues down a syntax path as long as Q is unchanged.
At its start group the current inside rows by their global
input and compatible written projections, as counted in
section 5. Within a group require that no written variable
is given two different projections. Hits and misses can be
arbitrary. In addition reserve a separate group for each
a in Q, initially empty. Put rows first shifted from a
during this interval into its reserved group. In that
group require compatibility also with **a itself**.
Always keep the older entries on an inside descent.
Keep labels even if two inputs happen to have the same
tuple. Groups may shrink or disappear.

At a local or first-order head take ordinary moves. At
orders through three only new ground variables can be
bound in a child. Use a constant unary for each and apply
it to b, as in the [unary construction](colours.md#the-replacement).
The ordinary moves preserve compatibility, with any new
shifts going to the specified groups. A before row gives
its shifted older entries on its first shift. No comparison
is required with rows in other groups.

Now consider `y (λx.M)` of order-four head y, with x a
whole block. On each before row first try the dark value
of y with the actual before argument. If it fails, the
surviving g at that row came from y itself. Indeed erasing
the g's of y would preserve a surviving tag from elsewhere.
The [sparse argument](sparse.md#2-the-finite-menu) then
allows stopping this before row with inside demands only.
If any row stops, use an ordinary step keeping the new
block at its original arities and start a new interval
in the child. This is a strict decrease of Q. Otherwise
use the dark supply at this site for all before comparisons,
restoring it by monotonicity at the end.

For each before row choose δ,ρ as in section 3. Use its
V for the corresponding reserved group. For each other
nonempty group use section 2 on the actual argument
values. Its tree assumption holds. Supply its fixed
globals, leaving all older written locals and x free,
and normalize. Each older node that can project has
one common choice of child wherever it does project.
Follow it in forming a common tree. At a node with no
projection put a leaf. Actual older assignments only cut
this tree at constants, including at such a leaf. Reduce
repeated slots as in section 2. The possibly conflicting
**physical** saved entries do not enter this argument.

Record Q, y, the before choices, and one path with its
kind of termination for each of the other groups. Include
an absence sign when empty. V and d are determined by
these data. At a first record use the following shape
with all binders fresh.

```text
y (λF. y (λf. N))
```

Keep F at its actual arities. At a repeat use just
`y (λf. N)` with the saved F. In both cases abstract the
recursive body only over the new unary parameters vᵢⱼ
in addition to previously available data. In this notation
N includes application of that abstraction to the vᵢⱼ.
In its scope implement the original x by section 1.

**Tests in the first placement.** Before, take δ for
both blocks, together with the outer and inner shifts of
section 3. For an existing inside row take all α in V
for its group. For each α take the sufficient fresh tests
of section 2, or V in a reserved group. These choices
are sufficient, first for the inner y and then for the
outer y. For a new shift or a reserved group use the written
entries m as in section 3. They are compatible with δ.
For the other groups use m_d. These are compatible within
each group. In every case **the original M succeeds on
the written demands**. This follows from the two lemmas,
including the tests on the erased argument at a new shift.

**Tests at a repeat.** Every existing inside row has kept
its F entries. They were already from V at placement,
or are a shifted δ from its own before request, including
a shift strictly after placement. No other group can
acquire a row after it becomes empty. For the current
argument take exactly the fresh tests above for that
saved α. The lemmas apply because the record agrees,
even if the current argument is different. At an
immediate new shift the saved F is δ. Before it is
also δ. Use the same before move on the one new call.
Compatibility is maintained for the written entries.
This proves the recursive invariant.

**Implementation and termination of the descent.** At
the parent take an auxiliary A solving just its existing
inside obligations with the physical parameters. Such a
solution exists by using the original body with the older
implementations substituted. This is an existence argument
for [inside synthesis](cuts.md#2-a-finite-obstruction).
The auxiliary chosen by that method does not refer to the
body being constructed. It can use the bounded shapes with
words of older unary parameters in [the syntax proof](colours.md#3-a-finite-list-of-operations-for-the-syntax).
Indeed the rest of its data are the inside input and the
entries of the boundedly many kept blocks. At before tests
the selected v's pass irrespective of A, and unused v's
can be given misses. At an immediate shift the assigned
older data are dark, hence A gives b. There is no use of a
mismatch on such a row. At all previously inside rows A
hits before either new binding. This justifies exactly the
physical implementations used above.

Recursion at a higher step goes to M, a proper subterm,
even at the double application. No recursion into A or
into a second copy of the original head is needed. With
no before rows use the inside solution directly. At an
empty list the spare suffices. Conversely these shapes
are ordinary terms. Only success on the original inputs
is accepted by the final calculation. There is no need
to check that its guessed terms arose from this descent.


## 5. Count and decision

Let q,r be the initial before and inside counts. Let B
bound the number of inside assignments to any single
fresh block, for instance the maximum of 1 and the products
of `s+2` over the slot arities in each such block. Compute

```text
c₀ = r
cᵢ₊₁ = B (cᵢ + 2q).
```

After i strict decreases use at most cᵢ ordinary groups.
Initially take one per inside request. At a decrease keep
the earlier ordinary and reserved groups separate. Add at
most q new groups for immediate shifts, then refine by the
full new written block assignment. There are at most B
assignments, with the empty block counted once. This gives
the recurrence. The older variables in each new group
are still compatible. Start new empty reserved groups for
the remaining before requests, and forget the record
status of the previous interval. Variables in scope keep
their meanings.

With up to c_q numbered ordinary groups and q reserved
ones the alphabet of records in section 4 is effectively
finite. For example one can list all y, subsets Q,
choices of projections and misses, ordered paths on
distinct projecting slots and the terminal choices of
section 2 (including no test or absence). Ordinary group
numbers keep their fixed meanings during an interval.
Let N count this finite overestimate. A path has at most
q strict decreases. It uses at most

```text
d = q + (q+1) N
```

promotions, one at any higher step of strict decrease and
at most one per record per interval. The extra inner call
at a first placement is an operation with a unary
interface under the outer promotion. The A used there
is independent even of F. All implementations have a
finite list of shapes up to unary words, by the bound d
and the inside argument of section 4. In particular they
do not require a library indexed by an unbounded set of
written variables. A use of x expands to a first-order
application of F with a unary name on each argument.

Apply the [bounded promotion calculation](promote.md) with
this d. Its test is on ordinary expanded terms. The forward
construction gave a representation within the budget and
every accepting output gives a solution. This gives the
decision. On failure use bound zero. On success print a
witness or enumerate until one is found, imposing the
pure convention when required. If its expanded long body
has ground head depth h and L ≥ 1 bounds the original
[number of tests per row per child](tokens.md), then

```text
(q+r) L^h
```

bounds the number of simultaneous local returns needed
in a successful derivation. Take the appropriate finite
alternatives in the [preparation](rows.md#3-removing-nesting-from-the-input).
This computes a sufficient bound. It does not bound
all successful derivations.

## 6. A double call in the smallest mixed type

Take one binary f and one unary h in the callback.
Write L,R for left and right, Z for unary miss and K
for a fresh constant abstraction. Inside consider

```text
y c = c R (λz.c L (K z)).
```

Two successful callbacks have bodies `f b p` and
`f (h b) (h p)`. Include also `h (f b p)`, which has
another first slot. Storing the original tests of the
first callback forces `(R,Z)` in any sufficient list met
by it. The callback `f b (h p)` passes all its other
positive tests and fails at y. Combining that stored
test by m with fresh tests at the third callback always
misses at h. Thus the single storage rule using m
everywhere cannot handle the two readings by itself.

For the **first two** callbacks the empty probe selects
its argument. At f it chooses R. At the right branch
the first callback has p and the second has h. The probe
on `f p (h z)` gives p regardless of z, so stop with
`f p (h b)`. The minimal outer tests, with the hit H
at the indicated arity, are

```text
(H,Z),   (L,Z),   (R,H).
```

At `(L,Z)` the fresh direct test `(R,Z)` now suffices
for both. It is sufficient for y since R is its outer
projection and Z is least. The two different projections
produce H. At `(R,H)` that same direct test reads R and
gives H on h. At `(H,Z)` the f slot always hits. Every
projecting written f can therefore use R. The first
callback did not meet `(L,Z)` on its own.

The third callback can occur in another group. At h
choose identity, then at f choose R, and finish at p.
Here `y (λf h.h (f z₁ z₂)) = z₂`. There is no need to
reconcile its first slot with the other group's tree.
In fact all three can use the first group's saved tests
only if the comparison works on all three. At `(L,Z)`
it fails for the third. The groups describe different
readings of **one** written implementation. They do
not supply a runtime branch on a group number.


## 7. Boundary and checks

An obstruction already uses these same types. Take

```text
y c   = c L (K (c R Z))
c f h = f (h b) (g I).
```

It succeeds. A continuing test must use R, since it can
only give projections and misses, and y is dark. The
shifted test `(L,H)` is necessary. Replacing the body
by `f b (g I)` preserves every continuing success and
all other shifted successes, yet makes the call fail.
Thus this application has no move meeting our before
hypothesis. See also the [different example with a
forced projection in another slot](aligned.md#1-a-prefix-lemma).
Neither example disproves a bound for unrestricted inputs.

Run `python3 -B ray.py` here. The [program](ray.py) has
the following controls.

* It checks 44 dark and 96 possibly pinned productive
  supplies in the binary and unary case, counting dark
  supplies again in the second calculation. It checks
  their 3,360 typed applications against the [24 callback
  values](rows.py) by normalization and direct evaluation.
  In each group it chooses the path from the actual
  prunings, then checks sufficiency against **all** 24
  callback values. This gives 4,799 reuse tests and
  57,588 comparisons of pairs. Nine larger examples with
  arities 3,1,0 check against all 249 reduced callback
  tables there, with 2,685 reuse tests and 80,550 pairs.
* Six before supplies give 270 typed applications. At
  50 successes the chosen test can avoid a projection
  disagreement. All 50 also pass with the double call
  and the explicit unary interface. Eight other successful
  applications fail the hypothesis. The last example
  above is among them.
* With `W = λy c a.y (λF H.y (λf h.c x v))`, where x
  is the binary combination with auxiliary a and
  `v = λz.H (h z)`, the seven rows below use one W.
  It has order five. Supply b for a before and p inside.
  The first four rows and the last three inside tests
  also pass together after the [J product](../../../research/fixed_target/child.md).
  They check actual binding, duplication and the repeated
  callback in the last supply. Using this supply **before**
  would require a separate check of the hypothesis.

| Level | y on w | c on f,h |
|---|---|---|
| before | `w L Z` | `g (λx.f x b)` |
| before | `w D (K (w R I))` | `h (g (λx.f b x))` |
| before | `w R Z` | `g (λx.f b x)` |
| before | `w D I` | `g h` |
| inside | `w R (λz.w L (K z))` | `f b p` |
| inside | same | `f (h b) (h p)` |
| inside | same | `h (f b p)` |

**Scope of the 44 and 96.** These counts are for inside
behaviour with the one callback. A productive supply has
open head c. Its values at the constant callbacks b and p
are fixed. At the other 22 callbacks group them by the
first slot. The f group has 16 choices of two branches
from `b,p,h b,h p`. The h group has six choices of its
child, namely b,p or f with two constant arguments.

In an expression over c, b, optionally p and extra ground
names, at most one such name can be returned across each
group. Indeed erase p to b everywhere. This preserves
a returned name. The erased callbacks in the f group
are all below `λf h.f (h b) (h b)` and in the h group
below `λf h.h (f b b)`. On the common upper callback the
erased expression would have to return each of the names,
by assigning the pin to just that one at a time and using
monotonicity. Only b and the names are possible there.

Thus for each group close the constant tables and one
free name X under `c (λu v.E) (λw.F)`. The two subterms
can each use their one label free or bind it to one of
the corresponding slot arguments. If two distinct labels
are free, identify them with X for this step. Only one
can be returned, and capture-free identification at
ground type preserves the other outcomes. Conversely
the operations print terms using fresh binders. This
gives exactly the projections of ground expressions on
each group. The closed lists have sizes 11 and 4 over
b, and 16 and 6 with p allowed. For any two closed choices
E,F the application `c (λu v.E) (λw.F)` implements the
pair. The code checks the closure against explicit
representatives. Constant supplies with head b or p are
outside these counts and are immediate in the inside lemma.

These checks exercise local parts of the argument.
They do not implement the full interval calculation.
The two remaining issues for this route are changes of
projection on the before path and several callbacks with
interacting tests.
