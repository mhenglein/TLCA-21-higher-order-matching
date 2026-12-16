# Two before requests and any number of inside requests

**Draft ordinary theorem at order five.** Fix
`J = λg.g (λx.x)`. Allow at most two before requests on
a common body. There is a computable sufficient bound
on simultaneous local returns under this type condition.

* If an order-four parameter binds any branching local
  in its arguments, it has **one** argument, with **one**
  branching slot. Its arity is unrestricted. There may
  be any number of unary and ground slots in any order.
* All other parameters through order four are unrestricted.
  In particular several arguments with unary and ground
  slots are allowed.

There is **no condition on the supplies at either level**,
and no bound on how many different inside inputs can occur.
A branching slot is one of arity at least two. In particular
this covers every list with two before requests at the
[285 productive dark tables](catalogue.md), with completely
arbitrary inside requests of the same type. The theorem
concerns prepared requests. The unknown may use its
parameters many times.

The proof chooses locally between [restarting](retry.md)
and [storing a block](ray.md). Neither of their original
whole-input tests is needed. Whenever a restart with one
fixed direction cannot work, **both** before requests
first need the slot under g. Their paths to g then contain
only unary slots. This gives exactly the agreement needed
for storage. The [general test](#5-a-test-for-larger-lists)
can also use the [moving rule](sites.md) and applies to
other types and longer lists. Section 6 gives a small
limit to this argument.

## 1. Data

Use the [finite preparation](rows.md#3-removing-nesting-from-the-input)
and [spare conventions](uniform.md#1-scope-and-the-spare).
There is one atom o of order one. Arrow order is the maximum
of one plus domain order and the range order. Use long forms
modulo αβη and simultaneous capture-free substitution.
Write `I = λx:o.x`, `S = o → o` and `g : S → o`. J has
order four. In one prepared list an unknown of order at most
five has a ground body using its leading parameters, called
globals, and a ground spare b. It cannot use g or the pin p.

* The q before requests give global inputs over b,g and
  ask for g I. Their dark inputs dₐ set g to `λv.b`.
* The r inside requests give global inputs over b,p and
  ask for p. Leave these inside. Later inside inputs come
  from this list or from dₐ.

All higher heads of interest are of the form

```text
y : C → o             C = B₁ → ... → Bₘ → o
Bᵢ = oˢⁱ → o           just one sᵢ ≥ 2 .
```

C has order three and y order four. A slot value is a
projection, a miss D at b or a hit H at g I before and p
inside. A quiet tuple has no hits. The [two-level order](rows.md#1-terms-and-levels)
preserves positive tests, including the shift inside for
before comparisons, and respects application and substitution.
We use [sparse moves](sparse.md) with at most one before
continuation and any number of shifted tests. Old locals
on a continuing before request are quiet. Inside movements
retain old entries.

## 2. The local alternative

Start from any successful long body. At a call y c,
if any before row loses the hit on darkening just y,
the surviving g for that row must have come from this
head. Indeed erasing that head's g's would preserve a
surviving g tagged elsewhere. Hence on that row just
shifted tests of c suffice by [the erased-argument
lemma](sparse.md#1-inside-observations-of-an-erased-argument).
Retain the whole block of slots here, at the cost of
one decrease in the before count. In the remaining case
use y dark on every continuing before request and restore
its actual value at the end. Inside inputs retain their
actual supplies.

For each such request choose a met sufficient sparse
move. The one quiet before test δ is compulsory since y
is dark. After supplying older variables leave the slots
of c free. Normalization and then following δ give one
path to g and one path in its argument to x. At the
branching slot f record its direction exactly if it
is **first used under g**. Equivalently δ assigns f
a projection and `c(δ[f:=H])` fails before. Earlier
uses would already give g I at this replacement.
An unused slot changes nothing. This distinction uses
H before as a probe, never as an improvement over a
projection.

### No two recorded directions differ

Choose a direction j meeting all recorded choices, using
any j if there is no record. Apply [the restart operation](retry.md#3-restarting-on-a-mismatch)
at f. Briefly, replace f by a proxy that on projection
j selects its j-th input. On another projection k
restart c at the literal projection k, with all other
slots unchanged. Constants at f still give the same
constant. The initial proxy can be passed as one unary
function `v`, used as `λz₁ ... zₛ.v zⱼ`. Each restart
has f fixed, so the modified higher head needs only
unary and ground slots in its several arguments.

Every inside value is preserved. At a mismatch the
restarted argument on a literal projection gives exactly
the answer on that projection. A quiet before hit with
f used before g also survives since the restart reaches
the same g with the correct direction already fixed.
First use under g is the case where returning to the
start would lose x, and the chosen j prevents it.
Thus all the original before moves still give success.

Treat the implemented head as one more global while
constructing the answer. The available new symbols form
a finite list, one per y and direction. Take ordinary
sparse moves at the new head on the successful transformed
arguments. Its children after normalization are copies
of the original body of c with f replaced by either a
projection or a unary on a projection. The greatest
depth of original global heads has decreased in **every**
child, even if calls in the original argument are copied.
No recursive search inside an implementation is needed.

### Two directions differ

There are only two before requests. Both must have made
a record. In particular neither uses f on the way to g.
The path of each to g uses **only unary slots**. A ground
slot has no quiet projection and would give a miss.
For each request separately, let ρ list the first visits
to the unaries on this path, in order. Let Sᵢ have I at
the earlier positions, H at position i and misses on
everything else. Every shifted hit of c must encounter
such a first H. It cannot branch away from the path
before reaching the erased g, where it would fail.
Thus every shifted test in the move dominates one of
the Sᵢ. Replace all of them by the Sᵢ. These hit on
c and suffice together with δ. In particular the
continuation and all shifts now agree where they both
project. This is true even if the original sufficient
menu listed other projections at f.

Use the storage construction only at **these** calls.
It is essential that a record concerns the actual before
application. At the very same y some other successful
argument may admit no such agreeing move.

## 3. Why storage and restarting can alternate

We spell out the invariant since the inside tests at
different calls need not be the same. Follow the given
body, distinguishing the written locals in it from
their implementations by stored blocks and unary names.
At every row the implementations must dominate the
assigned written entries. Construct the next child
problem on these written entries. In particular changing
the representation does not change the successful
before path being tested at the next call.

While the before set stays fixed, use ordinary groups
of inside rows with identical global inputs and **no
conflicting projections on any written local**. Different
constants are allowed. Initially use one per inside
request. Also reserve one group per continuing before
request a for new shifts from a. Require compatibility
in that group with the quiet entries of a too. An
ordinary group may shrink or empty, but never receives
new rows during that interval.

At a local application just follow its written entries.
At any unary and ground interface use ordinary sparse
moves, passing a unary as it stands and a ground value
as a constant unary applied to b. A new variable here
cannot create conflicting projections. This includes
the **several** children of the added restart symbols.
A shift on a before row keeps the quiet older entries.
Thus the group invariant survives, even if one child
gets many inside tests. Use a new interval on any
strict decrease.

Here is the [storage step](ray.md#4-the-invariant-at-a-cut)
for the second case of section 2. Use the same function
on two slot entries α,β.

```text
m(D,β) = D                  m(H,β) = H
m(πⱼ,D) = D                 m(πⱼ,H) = H
m(πⱼ,πⱼ) = πⱼ               m(πⱼ,πₖ) = H     (k ≠ j).
```

Use the last case only on rows already inside. A saved
block F and a fresh block f implement this at positive
arity s by

```text
vⱼ = λz. f A ... A z A ... A                   (z at j)
x  = λz₁ ... zₛ. F (v₁ z₁) ... (vₛ zₛ).
```

Here the formula is for a single slot. At ground arity
take F. The common A answers the current **parent**
inside list, so it hits whenever we need the last case.
It exists by the original successful body and the
implementations of older variables. Use [inside
synthesis](cuts.md#2-a-finite-obstruction) to find it.
Do not use A as an inside hit on a newly shifted test.

* For a reserved group use its ρ of section 2. Add to
  the Sᵢ the tuple τ giving the path projections only.
  This list V suffices inside on dₐ. Indeed the callback
  following ρ to a fresh z and failing off it returns
  z when applied as the argument of the dark y. Setting
  z to g I meets the before move. The open answer can
  only be z or b. At z = p its minimal positives are V.
  By [the comparison with older entries](ray.md#3-a-before-path-and-its-shifted-rows)
  the original inside callbacks in this group pass V.
  An older constant may stop the common path, but a
  miss along it would contradict the same identity
  already for a prefix. Combining two V tests keeps
  the earlier stop, with τ last. Combining δ with a
  V test in either order dominates that test. There
  is no mismatch needed in this calculation. At an
  immediate shift from either call use the Sᵢ, so
  the combined test still has a stop. With δ twice
  the whole quiet assignment survives.
* For each ordinary group the actual successful callback
  trees are prunings of one tree, since older locals in
  the group never select different projections. Apply
  [the general inside lemma](ray.md#2-one-path-for-many-inside-rows).
  It gives a common path d and sufficient saved tests V.
  For **every** α in V and every callback in the group
  there is a sufficient list of fresh tests β on which
  that callback hits at `m(α,β)` even after weakening
  projections outside d to D. These weakened values are
  the written entries. The groups therefore stay compatible.
  In particular the stored tests need not themselves have
  hit on the original callback. This is the reason for
  the extra application at the first use.

Record y, the before indices, their δ and paths, and the
path and terminal data or absence for every ordinary
group. These data determine the listed tests V.
On **first use** of a record write
`y (λF.y (λf.N))`, keeping F raw and passing on only
the unary parameters vⱼ of f, with the indicated
implementations of the written slots. At a **repeat**
use just `y (λf.N)` with the earlier F. Apply the
before tests on both blocks at storage and the same
quiet test on the fresh block at a repeat. At a repeat
every old inside assignment to F is one of its recorded
tests or the δ kept on a later shift. The fresh tests
above therefore suffice. The proof at first use takes
the outer tests on F and then the corresponding inner
tests for each. It descends to the original c only once.
This is the [two-application proof](ray.md#4-the-invariant-at-a-cut)
with no change to the meaning of a saved block.

## 4. The count

For two before requests **no new storage is needed after
the first loss**. With at most one before request all
remaining calls can restart, unless the head itself
supplies g. At a loss allow one raw block and finish
an inside-only child by inside synthesis. Let N count
the records in section 3, using the original r ordinary
group indices and two reserved indices. Use all possible
quiet assignments, paths on distinct slots and terminal
choices, including absent groups. This is computable
from the original finite types and lists. Thus

```text
q + N
```

promotions on any path suffice. The bound permits one
promotion for every loss and one for each storage.
Allow all operation shapes just described, including
the finite list of new symbols. All inside auxiliaries
have [bounded shape except for words of older unary
variables](colours.md#3-a-finite-list-of-operations-for-the-syntax),
since at most this many raw blocks remain in scope.

The representation proof descends in the depth of
original global calls and then the size of the current
term. Restarts use the transformed children described
in section 2, and a storage step descends on the written
body with the original variables. No expanded auxiliary
participates in this descent. Conversely the
[bounded promotion calculation](promote.md) decides
existence in the resulting syntax and prints a
solution, checking the actual input promises. Expand
all operations and normalize. For closed pure solutions
check pure inhabitation of the original type even on
an empty list and fill b with the body of a pure
inhabitant under fresh binders. Open witnesses can
use b after closing extra names and collapsing extra
atoms. Use the [single-source moves](tokens.md) on
the expanded answer. If its ground-head height is h
and M ≥ 1 bounds the total number of child tests in
one original move per row, then `(q+r) Mʰ` bounds
all rows across a cut and hence the simultaneous
local returns. Use zero on rejection and a finite
maximum over the relevant preparations.

## 5. A test for larger lists

Here is a finite sufficient condition for **any** number
of before requests and arbitrary globals of order through
four. For each nonempty subset Q of them, each head y
and argument index i, use each request's dark y. For
each request independently take any successful before
tuple with g allowed only in argument i. Require at
least one of the following.

1. In argument i, for each branching slot all recorded
   directions of section 2 agree, ignoring absent
   records.
2. The head has just this one argument. For each
   request there is a met sufficient sparse move whose
   shifted tests agree with its continuing test wherever
   both project.
3. At some slot one direction is used on the quiet
   success of just one request, and its first use
   there is before g.

These are finite tests on [denotable tables](rows.md#2-computing-the-finite-data).
Use the quiet moves of section 2. A slot is used just
when setting it to D kills the quiet hit. At a used
slot constant H preserving the hit detects an early
first use. All met moves agree on the path by
[uniqueness of its endpoints](retry.md#2-the-projection-is-intrinsic-to-the-call).
One may skip heads without any branching slots.

To apply the test, track the actual supplying site of
g separately on each before request at the current
call. If any is the head or if different arguments
supply it, the ordinary moves can give a strict decrease
on every child. Otherwise keep g only in the indicated
argument on that request, so the hypotheses of the
test hold. These erasures are for this move only.
Restoring any erased supplies preserves success.

* For 1 restart on all branching slots in all callbacks.
  In the other arguments use arbitrary preferred directions.
  They are dark before and keep their shifted values.
  Section 2 applies with the [finite restarts on a set
  of slots](retry.md#3-restarting-on-a-mismatch), each
  restart fixing one more literal projection.
* For 2 use the very same storage proof with [the
  general before path](ray.md#3-a-before-path-and-its-shifted-rows).
  That proof allows arbitrary slot arities on ρ. It needs
  agreement only on the actual successful calls.
* For 3, unless 1 already applies, there are at least
  two before requests. Retain the block at the ordinary
  step. In the continuing argument the early use on that
  request comes from an early written application of
  the slot. Place tags at all its applications and
  normalize with the slot free to see this. Its chosen
  **argument** site is read early by this request and
  by no other request at either phase. A reader would
  have to use precisely this projection on the same
  quiet assignment for that reader. Apply [the moving
  rule](sites.md#2-marking-and-moving-a-set-of-requests-inside)
  there. Both subproblems lose before requests. Other
  children of the ordinary step have only inside tests.
  The extra parameter is unary. This operation is
  charged to the loss.

Upon a loss, start the groups afresh as in [the general
count](ray.md#5-count-and-decision). If B bounds the
number of possible inside assignments of any one raw
block, including those of the new heads, first
refine ordinary and reserved
groups by the new block where needed, including new
shifts at a loss, and allow a separate group for each
moved row. In case 3 every before row enters the same
child before moving. Thus if there are both shifts
from the head step and newly moved rows, use the
recurrence

```text
c₀ = r,             cₖ₊₁ = B(cₖ + 3q)
```

throughout. Now count records with c_q ordinary indices
and q reserved indices. With that N use `q + (q+1) N`
promotions per path. For the descent compare |Q| first.
All other operations in sections 3 and 4 work unchanged.

In particular with two before requests, failure at a
single-argument head requires a branching slot first
used under g in opposite directions and **another**
branching slot used early on at least one request.
That second slot must be used in the same direction
by the other request, or 3 applies. To see why an
early branching slot is needed, repeat section 2 with
all slots on the path to g unary. An agreeing move
would then exist. Thus the obstruction needs both
kinds of use on the same application.

## 6. Examples and checks

For `P = o → o → o` take `C = P → S → o` and
`Y = C → o`. The following joint example uses the
projections L,R, `K z = λu.z` and `D = K(K b)`.

```text
y (λF H.y (λf h.e F H f h))
```

On before request i = 1,2 put `π₁=L` and `π₂=R` and use

```text
y c = c D (K (c πᵢ I))
e F H f h = H (h (g (λx.Bᵢ(x))))
B₁(x) = F (f x b) b                 B₂(x) = F b (f b x) .
```

The binary slots first matter under g with opposite
directions. The unary slot before g can force a shifted
test at `(D,H)` with H a constant at p. The program
also uses three inside inputs, including one with
`y c = c L (K (c R (K b)))`. It checks an expansion
using one saved block and two fresh calls, with a spare
parameter missed before and hitting inside. This checks
the term, independently of which records a search takes.

**Two binary slots.** Put `C′ = P → P → o`. Use
`y : C′ → o` and `e : C′`. The order-five body
`λy e.y (λf r.e f r)` has these two successes.

```text
yᵢ c = c L (K (K (c R πᵢ)))
eᵢ f r = f (r b b) (g (λx.Uᵢ))
U₁ = r x b                          U₂ = r b x .
```

The only quiet successes use R at f and πᵢ at r.
Changing just `r b b` to b destroys both applications.
Every shifted hit lost by this change uses L at f and
a hit at r, so a sufficient move needs that disagreement.
Thus condition 2 fails. The early use is shared, so 3
fails. The different late choices at r exclude 1.
The example only defeats the local alternatives above.
It has the displayed common solution.

Run at the repository root with Python 3.9.6.

```sh
python3 -B experiments/closed_children_overnight/j_five/duo.py
```

The [program](duo.py) groups the 4,180 successful
applications in the [joint catalogue](catalogue.md)
by the binary slot's direction and first use. The
ordered product count uses multiplication of group
sizes, with repetitions allowed. These are pairs of
possible application data, without requiring that
one common term give each pair.

| Case | Ordered pairs |
|---|---:|
| At most one direction used | 11,149,832 |
| Different directions, at least one early | 6,195,560 |
| Opposite first uses under g | 127,008 |

Only the last group needs the storage proof. The
program checks the normalized shifted list and the
two-call term on all 606 met move choices with first
binary use under g. It checks ten typed applications
in the joint example and eight on the two-slot limit.
The typed checks compare long normalization, a
three-value observer and direct head reduction.
These are bounded tests. There is no Lean verification
or independent review of the general proof.
