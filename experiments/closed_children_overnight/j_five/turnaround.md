# Answering a return to the first arm

**Draft theorem for [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).**
At `J = λg.g (λx.x)` and order five, the
[visible-variable family](visible.md#6-a-family-with-a-cycle)
now allows **arbitrarily many requests at T as well as A′**.
It needs no condition on where the other globals
with only unary or ground slots can occur.
The proof also covers a reflected family at the
same time, and a finite test for other supplies
with one branching slot.

For a binary slot f and unary slots r,t the two
main examples are

```text
A′ c = c L (K (c R D (λx.c L I (K x)))) (K (c D D I))
T  c = c L (λx.c R D (K x)) D .
```

Here L,R select left and right, I is identity,
K forms a unary constant and D is constant b.
At T a call from L can go to R **under** g and
return x to L. At A′ the call can already go
to R **before** g and return to a longer part of
L under g. In both cases t on R can make the
return. We use this t even on an input where
the original R arm ends at g without using t
until **inside** that g. Erasing g hides this t
from a replay of the written arm.

The change affects a split of the before requests.
It costs no raw placements between strict losses.
As in the earlier proofs one still saves boundedly
many blocks for calls where all use the main
argument. [Section 6](#6-a-limit-of-the-reply)
gives an obstruction to making the same reply on
two other supplies. There is no claim here about
the unrestricted problem or Lean verification.

## 1. Data

Use one atom o of order one and arrow order
`max(1+domain order, range order)`. Use long
forms up to αβη and simultaneous substitution
avoiding capture. Take fresh names in all copies.
Write

```text
S = o → o        I = λx.x       g : S → o       J = λg.g I
P = oⁿ → o       C = P → Sᵏ → o                y : C → o .
```

Powers stand for lists, n ≥ 2, k ≥ 0.
The orders of P,C,y,J are 2,3,4,4. Abstracting
over y gives order five. Each global binding
a branching slot has the indicated form with
its own n and k. Additional ground slots can
be made unary by constant supply and reading
at b. Other globals through order four may take
several callbacks binding only ground and unary
slots.

Use the [finite preparation](rows.md#3-removing-nesting-from-the-input)
with repeated and nested occurrences, and the
[open and pure conventions](uniform.md#1-scope-and-the-spare).
A list asks for one ground body over leading
parameters, called globals, and b. It cannot
name g or p. Turn initial inside requests into
before ones by putting `g I` for p. Write q for
the resulting number. Before we require `g I`
over b,g. Inside we require p on dark globals
obtained by replacing g by `λv.b`. A slot has
a projection or D at b. Inside also allow a
constant hit H at p. Use [positive comparisons](rows.md#1-terms-and-levels)
including the shift from before to inside.

At a step with all before requests continuing
to the callback, take the head dark, denoted Y.
Restoring the real supply preserves hits. Write
c for the written callback specialized on one
row and c⁻ for its erasure. On success use a
[sparse move](sparse.md), namely a quiet vector
δ of projections and misses before together
with inside positives of c⁻. Inside use sufficient
positive tests. Reduce repeats of a slot along
a path, including across g. A constant would
already have stopped and a projection must
take the same arm again.

### Reading an arm

Use the [marked-position calculation](arm_tags.md#2-an-arm-and-its-word-of-positions).
Write f for the branching slot and r for the
unary list. When f occurs on the quiet path
before g, call it early. Up to g the shape is

```text
U (f (V₁ z₁) ... (Vₙ zₙ)) .
```

Each U Vᵢ is a word of distinct unary indices.
On the path chosen by δ the direction j leads
to `zⱼ = g (λx.T₀ x)` with U Vⱼ T₀ repetition
free. Trim δ to this path. Put b at all other
ends. This preserves the erasure and quiet
test. For an inside callback the ends can
be b or p.

Put fresh ground names at the ends and a
different free unary tag at each position of
each Vᵢ. Position (i,d) is just after d letters,
including d=0 and the end. Applying Y yields
a word W of tags ending at one name or b.
Replacing a tag by a constant cuts the reading
at its first occurrence. A visit at depth d on
an arm requires earlier visits at every smaller
depth. For a nonempty word with first arm h,

```text
Y (λf r. U (f a₁ ... aₙ)) = aₕ .
```

Indeed cut at the start of each arm. An actual
success still reaching f has such a first arm.

Before, append T₀ to Vⱼ and call the resulting
word of visits W⁺. It ends at the j-th name.
Up to the first (j,|Vⱼ|) it records the visits
up to g. The subsequent part records those
under g. This follows by putting `λv.v zⱼ`
for g in the [tagged success](arm_tags.md#3-extending-a-reading-through-g).
It includes visits to arms other than j after
the original use of g. The first arm is
unchanged.

Use the following outer tests on an actual
callback, from [the visited-slot lemma](first_exit.md#3-tests-at-visited-slots).

* At each visited slot above g or p **in the
  written callback**, project on the path to
  it and put H there. Miss elsewhere. This
  includes visits below g in the result.
* Before include δ. Inside also project to
  the surviving p leaf.

They suffice since cutting unvisited nodes to
b preserves success. The remaining positive
tests follow from the stops and inside endpoint.
Before use the quiet test as well. For any
inside test here including a shift, Y hits
on the callback following the projection path
to p, with p also on every other arm. This
[path fact](first_exit.md#3-tests-at-visited-slots)
uses `g := λv.v p` before cutting to retain
visits below g in the result.

### A list ending on h

In any nonempty W let d be the largest depth
visited on h. At the **first** visit to (h,d)
cut the h branch to p. On every other arm
retain just the letters visited before that
cut, with b at the end. This produces the
[inside list B](arm_tags.md#an-inside-list-that-works-for-longer-readings).
Y hits by the tag substitution. Take all the
stops on the retained letters, including the
U stops and the stop at f, and the endpoint
on h after d identities. A visit to (i,e)
before the cut needs letter e+1 when present.
This list is sufficient. It works also for
W⁺ with the appended T₀ letters included.

## 2. One additional test

For each y and ordered pair l,h of distinct
directions ask for one ground expression

```text
Dₗₕ(Y, test, r, b) .
```

Here test is a callback and r a block of
unary slots. Require p on the following
inside data, uniformly over the dark inputs.

1. For each before success with j=h give it
   c⁻ and the unaries of each visited stop
   on l. Include visits below g in the result.
2. For each inside shape with nonempty W form
   B as above. Give it each successful pruning
   still starting U then f and the unaries of
   each stop on l in B. The pruning need not
   hit that stop. A pruning may cut subtrees
   to b or p.
3. **For j different from h** form B from W⁺
   with the extension of Vⱼ. Give it the
   **unextended** c⁻ and the unaries of each
   stop on l in this B.

The first two bullets are the [all-main condition](previous_arm.md#2-hypotheses)
on the common reply. The third one only has
to consider visits up to the last required
depth on h. In particular it can ask for an
answer where l=j and its visited letter comes
from T₀. No word-growth restriction is imposed.

All data are finite by the path reductions of
section 1, using fixed representatives for Y
from the [finite tables](rows.md#2-computing-the-finite-data).
Use [inside synthesis](cuts.md#1-a-fixed-finite-family-of-global-tests)
based on Padovani's cellularization to decide
the conjunction of demands for each expression.
A supplied expression meeting the tests is
enough. No syntax of a solution to the original
list needs to be inspected by this test.

## 3. A split

Use the following term only when there is a
switch j ≠ h and the labels below differ.
The saved slots are F,R and fresh slots f,r.
The holes main, test and sideᵢ take a full
block. Use Πᵢ for projection and Kₙ for n-ary
constant formation.

```text
y (λF R. y (λf r. main X s))

sₐ z          = Rₐ (rₐ z)
X z₁ ... zₙ   = F (v₁ z₁) ... (vₙ zₙ)
vᵢ z          = f Gᵢ₁ ... Gᵢ,ᵢ₋₁ z Gᵢ,ᵢ₊₁ ... Gᵢₙ
P(a₁,...,aₙ) = y (λu w. test (Kₙ (u a₁ ... aₙ)) w)
Sᵢ           = sideᵢ Πᵢ R
Gᵢₗ          = P (Sᵢ,..., Dₗᵢ(y,test,r,b) at i,..., Sᵢ)    l ≠ i .
```

On a before request label a switch sideⱼ and
every other case main. Keep g just in the
labelled callback using c there and c⁻ in
the other holes. Supply y dark. Inside put c
in all holes. We prove success on the outer
tests of section 1.

**Disagreements.** Where the callback starts
U then f, P is the probe for h. Thus when
F selects i and f a different l, take Sᵢ for
i ≠ h. For i=h take Dₗₕ at the **fresh**
unaries. The implementation evaluates a saved
constant before any fresh value at that slot.

### Outer quiet test

If g occurs before f in the callback, repeat
the original move fresh. Its shifts are unary
stops on U. On δ twice every required slot
agrees, including the first use of f under g.
An inside application ending on a unary prefix
is handled by that word as well.

If j ≠ h, at the outer δ the first departure
at h goes to Sⱼ, which gives `c δ = g I`.
Indeed P picks h, different from the saved j.
The original U then f with all other arms at
`g I` and b at j already suffices, by the
probe equation. This works with main erased.

If j=h, use the actual before tests again
fresh. On δ twice the chosen arm and all
needed unaries pass, including the path to x.
At U stops and the f stop the fresh hit passes.
On h the saved unaries pass up to each fresh
stop. On every other arm l the fresh stop
now gives p by bullet 1. Hence the inner
application succeeds.

### Outer inside test, including a shift

For a U stop or the f stop follow the path
to that stop fresh. There is no disagreement
before it. For a saved arm i other than h,
every disagreement gives Sᵢ, a hit at the
actual saved test. This makes the inner
callback follow the projected path to p and
give p on the other branches. The path fact
proves the hit. The same reasoning applies
to an actual inside endpoint on i.

It remains to check **a saved test on h**.
It ends either at an actual p endpoint inside
or at a saved H at a letter of Vₕ. Let e
count the preceding letters of that arm.

Give the fresh call the inside list B,
as follows.

| Origin of saved test | Word for the fresh B | Justification on other arms |
|---|---|---|
| Current inside c | W of that very shape | Bullet 2 with the uncut member |
| Before, j=h | W⁺ | Bullet 1 |
| Before, switch | W⁺ | Bullet 3 |

For an inside endpoint use its actual branch
length as e. In every row of the table there
was a visit to (h,e), so d ≥ e. At a fresh
U stop or f stop the saved projection passes
the hit. At a fresh off-arm stop the table
gives p from Dₗₕ. In the middle row every
off-arm letter in B belongs to an original
Vₗ and was visited, since only h was extended.

On h the fresh list gives either a stop
before d or the endpoint at d. The earlier
of the fresh and saved stops wins, with
the saved stop first in a tie. The fresh
endpoint passes at least e letters. Thus
even if it would go farther, the saved
constant already answers or the actual
p leaf has been reached. In particular
this uses no saved identity beyond e.
The inner call succeeds, as required.

**Why this is a split.** With y supplied
and each Dₗₕ expanded the whole operation
has order at most four on the callback
holes. By the sparse rule each before request
can send its one continuing test only to its
labelled copy. It cannot use test even if Dₗₕ
calls that argument repeatedly. Restoring g
elsewhere preserves the comparisons. Different
labels therefore strictly decrease the before
count in every child. Keep a full block in
each child and recurse on the proper original
body. Existing inside rows imposed no hypothesis
on the positions of older variables in this
calculation.

## 4. Termination and the return bound

Follow a successful written expression. At
local applications use the promised projections
and hits. At a loss at the head or a separation
between different callbacks keep the full new
block. At a continuing head with only unary
and ground slots use the [unary rule](colours.md).
At a branching head use section 3 when labels
differ. The two uniform cases have the earlier
solutions.

* All sideⱼ means the same f direction j
  before g for everyone. [Restart at j](retry.md#3-restarting-on-a-mismatch)
  with only unary proxies. The alternatives
  need only inside answers.
* All main means j=h wherever early. Use
  [the saved block construction](previous_arm.md#5-when-the-labels-agree)
  with bullets 1 and 2 of section 2. In
  particular this uses the **fresh first**
  placement of [marked positions](arm_tags.md#5-the-two-calls).
  It passes only unary variables to the
  original argument besides the retained
  outer block. The switch hypothesis in
  that construction is vacuous. The split
  operation of section 3 here is used only
  at a strict loss and puts the saved slots
  first.

Use [the previous count](first_exit.md#5-the-bound).
Between losses, group the inside rows by
dark input and compatible written projections.
Keep the ordinary groups and one reserved
group per surviving request compatible with
its quiet assignments. On a strict loss
refine by the new block, allowing up to q
new sets of shifts too. For B₀ ≥ 1 bounding
assignments to a full block, take

```text
c₀ = 0                  cᵢ₊₁ = B₀ (cᵢ + 2q)
d  = q + (q+1) N .
```

Use products of (arity plus two) in B₀.
Take N counting the [records for all main](arm_tags.md#6-reuse-and-termination)
on c_q ordinary numbers and q reserved
numbers, with absence permitted. These
record before choices and the common shapes
and tests per group. Only the first placement
of each record between losses needs a full
block. The order on written and implemented
variables is preserved throughout.

This gives completeness by descent on the
before count and original body size. Use
[bounded promotion](promote.md#6-termination-and-scope)
with d and the [finite unary calculation](colours.md#6-the-finite-calculation)
including bounded inside witnesses. For soundness
expand the printed witness, undo padding and
normalize. In the pure case check inhabitation
at every original unknown type even on empty
lists and use a long inhabitant body in place
of b, preserving hits.

On rejection take zero. Otherwise let e be
the final long ground-head height and M₀ ≥ 1
bound all children per row of the [original
moves](tokens.md). Then `q M₀ᵉ` is a computable
sufficient bound on simultaneous local returns.
Take maxima on alternatives and sums on
independent lists handled simultaneously.

## 5. A sufficient family and an example

Use any mixtures and repetitions of the
following 26 dark supplies, with binary f
and unaries r,t. In the last four lines
allow either orientation of L and R, exchanging
all occurrences in the line together.

```text
12   c v                          any quiet triple v
 6   c D (K (c i I a)) D          i = D,L,R     a = D,I
 2   c L (K (c R D (λx.c L I (K x)))) D
 2   c L (K (c R D (λx.c L I (K x)))) (K (c D D I))
 2   c L (λx.c R D (K x)) D
 2   c L (K (c R I D)) D .
```

For every off arm use `Dₗₕ = t b` with t
from the supplied unary block of the reply.
The first two lines have at most one direction
available, so no off-arm visit. In the last
line with empty prefix only a change from L
to R is possible, with no return. With r in
the prefix the first arm can already be R
but is then the only arm visited.

For the middle three lines an arm can be
reached only with empty U. A first r invokes
the callback with r at D. A first t either
misses or forces f=D. In an arm reading
h=L with the displayed orientation. Whenever
R is entered and L is visited again, only
the t of that R invocation can cause the
return. Its r is D, and an end without any
unary would finish the reading on R. With
repeated letters removed, every R stop
needed before that return is therefore at
its first letter t. This applies to the full
W⁺ too. In bullet 1 the word ends back
on L, so the same reasoning covers every
R visit. Reflection merely exchanges the
directions. All three bullets follow.

Take in particular

```text
A′     c₁ f r t = f (r (t b)) (g t)
T      c₂ f r t = f (g r) (t b) .
```

For A′ the outer stop at t on L has
`(F,Rᵣ,Rₜ) = (L,I,H)`. Erasing g makes the
right arm of c₁ just b. But in W⁺ it now
calls t. The new reply uses that letter.
Indeed in the inner call r on L invokes
the fresh R arm. The fresh t there invokes
the L arm again with r identity. The saved
t hit now answers. At T with the quiet L
vector the fresh t on R is constant at the
bound x. Thus the very same term returns x.
The first request keeps g in side_R and
the second in main.

The family includes both controls that defeat
the [unary prefix test](visible.md#6-a-family-with-a-cycle)
and both directions of the [earlier cycle](visible.md#7-three-calls).
The preceding visibility proof needed T
never to be Exit on an unchanged before set
with a continuing conflict. With only one T
this followed from the need for a simultaneous
Late. The new argument puts no limit on that
multiplicity.

## 6. A limit of the reply

Keep T and add

```text
X c = c L (K (c R (λx.c L I (K x)) D)) D
d f r t = f (r (t b)) (g r) .
```

X d succeeds. In W⁺ the R letter is now
r. L is visited again, this time reaching
t. Thus bullet 3 requires an answer at
`(r,t) = (H,D)` on `d⁻ = f (r (t b)) b`.
On T with c₂ from section 5, bullet 1
requires it at `(D,H)` on `c₂⁻ = f b (t b)`.

No one expression in section 2 can give p
on both these assignments. Use the [logical
relation](previous_arm.md#why-one-more-reflection-blocks-the-reply)
which excludes just the pair (p,p) at ground
and maps related arguments to related answers
at arrows. The two unary columns are related.
The callbacks are related as well. In their
f applications the first arguments are
related since one is b, and the second for
the same reason. Finally X and T are related.
Start with the common term

```text
λc.c L (λx.c R (λz.c L I (K z)) (K x)) D .
```

It preserves the relation by induction on
terms. Replacing `K x` by D in the first
copy gives X. Replacing `λz.c L I (K z)` by
D in the second gives T. The replacements
only decrease values on the inside tests.
The relation is downward closed at ground,
so this preserves the claimed implication
on related callbacks. A simultaneous p
answer would contradict preservation by
the reply term itself.

Even adding the saved unaries (I,H) on
X and (I,D) on T for these particular
assignments leaves their columns related.
This is an obstruction to the indicated
tests. The [previous arm argument](previous_arm.md)
and [common tree](common_arm.md) can handle
other mixtures involving X. No impossibility
of a different operation follows.

## 7. Reproduction

From the repository root run

```sh
python3 -B experiments/closed_children_overnight/j_five/turnaround.py
```

The [program](turnaround.py) tests the two-unary
family on the [earlier finite tables](asymmetric.md#8-reproduction-and-limits)
and checks two orientations of the X control.

* Before reflection it counts 2,312 successful
  inside prunings and 294 early before shapes
  including 21 switches, with X included. It
  checks the required letters in the marked
  readings. X uses the other fresh unary.
* Over 28 supplies it checks 13,832 original
  typed applications. All 1,672 successful
  applications in the 26-supply family pass
  the designated double call. On the two X
  controls the t reply fails on 18 Exit and
  12 inside applications. Using r instead
  passes all 148 successful control applications.
* It checks nine individual terms for A′, X
  and T, and eight rows replacing the third
  call of [the earlier example](visible.md#7-three-calls).
  The eight rows and their product at J pass
  without consulting a previous choice.

These are bounded checks by long normalization,
the three-value observer and head reduction on
rows, with products checked by normalization.
They do not implement the general search or
constitute a proof of its termination.
