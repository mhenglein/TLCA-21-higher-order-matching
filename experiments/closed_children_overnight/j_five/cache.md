# Saving an earlier selector at J

**Ordinary theorem for review.** A finite test on an order-five
prepared list gives a computable sufficient bound on simultaneous
local returns. On the first use of a set of projection choices
we may keep the slots of the callback at their actual arities.
On later uses we can try **a selector made from those older
slots**. The newer slots need only supply unary tests. There
can be arbitrarily many later uses.

For example, this covers [a family with several choices of
re-entry](#4-direct-calls-and-restarts) in which a binary slot
can require left, right and miss at once. It includes the
[three requests](silent.md) with no possible global selector.
The new argument also treats arbitrary inside lists under its
stated supply conditions. No test here is claimed necessary.
In particular a failed guard gives no negative answer to
matching.

## 1. The finite test

Use [the prepared lists](rows.md) at `J = λg.g (λx.x)`.
There is one atom o of order one. Arrow order is the maximum
of one plus domain order and range order. Write `S = o → o`,
`g : S → o`, `I = λx.x`. Equality is αβη conversion with long
forms and simultaneous substitution avoiding capture. The
globals are all leading parameters of one unknown of order
at most five. There are q before requests for `g I` and r
inside requests for p. Answers use just the parameters and
the spare b. Use the [closing and pure conventions](rows.md#1-terms-and-levels)
for the two witness questions.

Write dₐ for the before input a with g erased and T for
the finite pool of all dₐ and original inside tuples t.
An old local of type `oˢ → o` can have a projection or a
miss (constant b) before. Inside it can additionally
have a hit (constant p). There may be many rows with
different old entries and the same t. A [sparse move](sparse.md#2-the-finite-menu)
at a higher global y retains older entries, shifting them
if the move changes level. It sends each before request
to at most one child, with just one continuing before
test and possibly many inside tests. The new slots in
the continuing before test receive only projections and
misses. A move inside uses only inside tests.

At each higher global y, take any nonempty subset Q of
the original before requests. For each a in Q independently
choose a denotable tuple of argument values at which the
supplied y hits. Require choices of sufficient sparse
moves met by these tuples as follows.

* If each child gets strictly fewer than `|Q|` before
  requests, no further test is needed.
* Otherwise all of Q enter the same child i. At each
  a in Q record the whole vector δₐ of projections
  and misses prescribed for the new slots there.
  Call `(Q,y,i,(δₐ)ₐ)` a record.
* For each t in T and every successful inside tuple
  at y choose a sufficient inside move met by that tuple.
  Together with the chosen shifted tests from Q collect
  all the resulting inside tests **in child i**. Write
  `U(t)` for the set of new slot vectors there at input t.
  Include this finite family U in the record, so that
  only equal sets U count as the same record. The move
  choices themselves need not be equal.

The last clause is used only in the common child case.
It is harmless to enlarge the sets U in the test below.
We can make the choices by finite enumeration using
[the two-level value lists](rows.md#2-computing-the-finite-data).
In particular the recorded data do not include old variables,
old row identifiers or any expression being sought.

### What an older occurrence might supply

Use two copies of the block in child i. Call them old and
fresh. In addition to the before assignments `δₐ,δₐ`,
use these inside tests of the blocks.

```text
input t in T
old    α in U(t) ∪ {δₐ | a in Q and dₐ = t}
fresh  β in U(t)
```

These are independent choices. A δ in this display is
shifted, which does not change projections or misses.
The extra δ's on the old side matter even when no return
was required on the corresponding input at the first call.

### Choosing a selector and a guard

For each fresh slot F with at least one projection among
the δₐ, use these two requirements. Say its arity is s.

1. Find a term P on s ground holes over the globals, b
   and the **old block**. If `δₐ(F)` selects j then on
   `dₐ,δₐ` require P to select j. At inside pairs `t,α`
   we can mark P usable if we have a positive promise
   of a hole or a hit. Make no promise elsewhere.
2. Use also the fresh slots and one ground auxiliary h,
   a miss before and a hit inside. Find a term G(z)
   in this enlarged context with a ground hole z.
   On `dₐ,δₐ,δₐ` where F projects require `G(p) = p`
   with h = b. On an inside test above where F does
   not miss, with h = p require `G(p) = p` if P is
   usable, and `G(b) = p` otherwise.

No condition is placed on G at an inside miss of F.
The first condition on G forces transmission at the
required before entries. The last one forces a hit
independently of z. All the questions are effective
[positive tests](cuts.md#1-a-fixed-finite-family-of-global-tests).
The two blocks are finite extra parameters. Use, for
example, the project's [projection-target decision](../../../research/observations.md#projection-targets-at-every-order)
based on Padovani's cellularization. Keep one actual
implementation for each set of promises used. Thus
we may choose arbitrarily complicated implementations
in the proof without any a priori size limit for them.

If all the projections agree take the fixed projection
and the identity guard. The [earlier test](colours.md#selector-and-guard)
also works unchanged by ignoring the old block. In
these cases one need not save any block.

## 2. Why saving once suffices

Follow any one branch of the simultaneous construction.
While Q is unchanged, on the **first occurrence** of
a record keep the fresh slots of that child at their
actual arities. On a repeated occurrence use the first
block as old. The entries of the first block at the
new child are covered by the table in section 1.

Indeed the same before rows survive this part of the
branch. At a birth as an inside row the old entries
are either in U, if the row went inside already at
the first block, or the shifted δ's if it went
inside later. An inside row at that first block also
gets a member of U. Descents keep such entries, even
if many new rows of that very input occur. Use the
[ordinary inside masks](sparse.md#2-the-finite-menu),
which keep the old entries on **all** later inside
tests. A rule erasing an older inside hit on a further
return would not justify this table. In particular
one should not substitute the more restrictive
[single-source moves](tokens.md#2-a-smaller-kind-of-move)
in this argument. We go back to those rules only for
a printed witness.

The older saved variables remain available as actual
parameters. Intervening unary replacements affect
only new variables. If a step reduces the before set,
start again on the smaller set. One can still use
any previous variables already in the body.

### Repeated occurrence

Let R be the actual list of inside requirements in this
child. Take a solution A of R alone, which exists if
the old child solves the problem. The [inside construction](cuts.md#2-a-finite-obstruction)
finds such a solution. With no requirements take b.
Use it for h. It gives b on fully dark input before
and p on R. At a tested slot F use the transformation

```text
vⱼ = λz.F A ... A z A ... A       (z in position j)
u  = λz.G(z)                      (h implemented by A)

F M₁ ... Mₛ   becomes   u (P (v₁ M₁′) ... (vₛ Mₛ′)) .
```

Here the primes mean transformed subterms. Keep just
the unary parameters u and vⱼ in the recursive body.
P stays as a fixed first-order operation with access
to the saved variables. Use a unary constant at A
applied to b in place of any application of a fresh
slot with no before projection.

At a required before projection j, u and vⱼ transmit
and P selects j. The other v entries can be promised
as misses. A miss of F before was already least.
For an inside projection k, vₖ transmits and every
other v gives p. For a hit all v's give p. Thus a
usable P transmits the old result or gives a hit.
At every other nonmissing inside test G supplies p
itself. At a miss there was no hit to preserve.
The promised unary entries can be used as in
[the original comparison](colours.md#the-replacement).
The term order includes the shift at before inputs
and the comparisons work on **all** arguments. Thus
a repeated written occurrence or an invocation of a
callback inside an argument is covered by substitution.

One can use a P with an actual implementation in this
argument, including on undemanded inputs. If only a
positive promise is used, retain its fixed implementation
as a primitive in the recursive syntax and evaluate it
on each row. On a before input where P is required the
dark selection also holds on restoration. At other before
inputs a ground constant from P is allowed, as for any
first-order global.

## 3. The count and the decision argument

Let N be the finite number of possible records needing an
older block, counted over all nonempty Q. One can take all
records even if some are never used. A record cannot be
charged again after a strict decrease of Q, since Q is a
component of it. Thus along a path use at most

```text
d = N + q
```

promotions, in the sense of [the bounded promotion lemma](promote.md).
Charge one at each first use needing a saved block and at
each higher step strictly decreasing Q in all children.
At a local or first-order head its branches introduce no
new bound function. A split can only decrease the set of
remaining before requests. At the first use with just one
continuing child use [the bounded inside expression](colours.md#3-a-finite-list-of-operations-for-the-syntax)
in every other child, so no path of such a child needs
further promotions. The same applies where Q becomes
empty. With only inside requests use that decision directly.

For completeness of the syntax bound, perform the above
steps on a successful body, always choosing the required
moves on its actual values. Where we keep an entire block
continue on the original successful child. On a repeated
use continue on its transformed successful body. Treat
fixed P's as single first-order heads and u, v as variables
with the promised entries. This introduces no additional
original higher heads on a path in the body on which we
recurse. Moves descend through a proper subterm. More
formally use first the maximum number of original higher
heads on a path and then the remaining ordinary syntax
size. Expansions of fixed terms do not take part in this
induction. The sufficiency checks give the parent hits
when the recursive bodies have been constructed.

All inserted fragments have a finite list of possible
shapes apart from places for older unary words. At any
time at most d whole blocks have been retained. Their
formal types are known. In bounding the auxiliary A,
count all the retained entries, the fresh entries and
the inside global tuple. Their number of combinations
is bounded by

```text
|T| × ∏ (s+2)
```

over the slots in at most d+1 blocks of known arities s.
Use the largest such product. An inside-only use of a
saved slot can branch. Its column is nevertheless fixed
by those data. Along each path the [inside algorithm](cuts.md#2-a-finite-obstruction)
needs at most this many non-unary choices, counting
binary ground queries and every choice other than
an older unary. Indeed such a choice removes all rows
of at least one combination on the chosen child. Older
unary heads can be kept as words. Auxiliary and guard
expressions used inside a step can depend on the old
block and have their own fixed implementations. These
give the finite vocabulary in the promotion lemma.

Now run that lemma and the [ordinary interval calculation](common.md).
All before and original inside requests are initially
active. A terminal display succeeds on setting all remaining
free unary names to I. The calculation can return a larger
class of actual solutions than the syntax used for the
count. Positive comparisons at the real inputs suffice
for soundness. Completeness follows from the representation
just proved.

As in [the unary argument](colours.md#7-return-bound), return
zero on a negative decision. On success print a solution
or enumerate until one is found, expand the operations, fill
the spare if required and normalize. If D is its ground
head depth and M ≥ 1 bounds the number of tests per row
per child in the original single-source rules, use

```text
(q+r) M^D .
```

This is a computable sufficient bound for those original
rules, not an estimate of a practical search cost. The
decision preceding the enumeration used the finite
promotion and interval calculations only. The use of
a height found after the decision is therefore not
circular. A negative claim for a nested input needs
all the relevant alternatives of [the finite preparation](rows.md#3-removing-nesting-from-the-input)
covered, as usual.

## 4. Direct calls and restarts

Here is an explicit family in which the saved block matters
to the proof. Allow any number of higher globals with the
test of [the unary argument](colours.md#2-reducing-a-fresh-slot-to-unary-inputs),
as well as any number of the following additional globals y.
All other parameters of order at most three are unrestricted.
Use the following conventions separately at each such y.

Take a slot f of ground arity m ≥ 2. Partition its indices
into direct and restart indices. Provide one unary control
hⱼ for each restart index j. Write `Πⱼ` for projection j,
D for a constant miss of arity m, Z for the unary miss
and H for a unary hit. A dot in an entire control list
denotes Z in each position. Use

```text
C = (oᵐ → o) → S → ... → S → o
Y = C → o
```

with just the indicated controls. These have orders 3 and
4. The unknown that takes y of type Y has order five.
On each initial before or inside input use any of these
supplies at y.

| Kind | y on callback c |
|---|---|
| Direct j | `c Πⱼ (.)` |
| Restart j | `c D (., hⱼ := K (c Πⱼ (., hⱼ := I)))` |
| Miss at f | `c D v`, for any fixed list v of I and Z |

Here `K a = λz.a` for fresh z. These y are all dark.
For each individual y and restart index j assume **at
most one initial before request** has this restart kind.
There is no such restriction on inside requests, direct
kinds or misses. The arities, sets of indices and all
these choices can differ across globals. For a direct
and a restart index already at m = 2 the family includes
[the obstruction to a ground selector](silent.md).

### The moves

Direct and miss supplies have just the indicated test.
For a restart j put

```text
Pⱼ = (Πⱼ, (., hⱼ := I))
Eⱼ = (D,  (., hⱼ := H))
O  = (D,  (.)) .
```

Inside the application hits exactly when c passes both
Pⱼ and Eⱼ. If the inner call at Pⱼ hits, the outer
arguments are Eⱼ. If it fails and the outer call hits,
c passes O. This implies success on Pⱼ and Eⱼ by
monotonicity, contradicting failure on Pⱼ.

Before use the single test O if c passes it. Otherwise
a successful call has to use Pⱼ before and Eⱼ inside.
To see this, leave the value supplied at control j as
the constant at a free ground name z, with every other
entry missed. The open result as a function of z is a
miss, hit or identity. At z = b it fails. It can only
succeed by transmitting its argument, so the inner call
hits before and the shifted test at Eⱼ passes. Conversely
that inside test requires transmission, since a constant
before value always misses inside. Thus these two tests
suffice. No assumption on how often c uses hⱼ entered
the proof.


### The saved selector

Suppose the same record returns. Take P to be the old
f. Write F for the new f. Let D₀ be the direct indices
selected by some before continuation, and R₀ the restart
indices selected by some before continuation. Use

```text
G(z) = F a₁ ... aₘ
aⱼ   = z            for j in D₀
     = hⱼ(old) z    for j in R₀
     = h            otherwise .
```

At an active before choice j the old f selects the same
index and, in the restart case, the old control j is I.
Thus G transmits. A fresh inside projection j can arise
only on the corresponding input kind.

* For j in D₀ every old possibility there gives Πⱼ.
* For j in R₀ the old block is Pⱼ or Eⱼ. In particular
  O is absent. The one before request of that restart
  kind used Pⱼ in this record. No other such before
  request could contribute O. On Eⱼ the old f misses,
  but the old control used by G hits.
* At a remaining j the guard hits via h.

At a fresh inside miss the guard is irrelevant. No
constant hit at F itself is needed in this family.
Thus the test holds. If one uses fixed representatives
for the global tuples, equal inputs here means identical
tuples of dark long forms. One can also keep separate
labels for the given inside tuples and the shifts of
each before input, with the guards checked at every
such label. This avoids assuming that a table
representative uniquely determines its written kind.

The restriction on the number of before requests of
one restart kind is material **to this guard**. A second
one might use O, so an inside row on its erasure could
have old f and old control j both missed. With fresh
choice j the displayed guard would miss too. This
exhibits a failed comparison in the finite test, not
an impossibility of other guards or other solutions.
[The prefix lemma](aligned.md#4-arbitrary-repetitions-of-the-same-restart)
removes this multiplicity assumption by changing which
comparisons are needed.

## 5. A repeated example

Specialize to m = 2 with direct left and restart right.
Use exactly the three inputs of [the selector example](silent.md#1-term-and-inputs).
Nest n ≥ 1 written calls of y. At the ith callback put
the next call under its two binders fᵢ,hᵢ. At the bottom
write `e f₁ (λz.aₙ)` with

```text
a₁ = h₁ z
aᵢ = hᵢ (fᵢ z aᵢ₋₁)          for i > 1 .
```

The direct input uses f₁ under g. The third input ignores
the two arguments. For the restart input the outer
invocation at each layer supplies a missed fᵢ and a
control that restarts with fᵢ = right and hᵢ = I.
For n > 1 fix all earlier entries and eliminate the
last layer first. Applying e on input 2 gives the
last control hₙ at the head. This constant supplies
the restarted body with fₙ = right and hₙ = I. There
the argument aₙ reduces to aₙ₋₁ with z and f₁
unchanged. This gives the problem with one fewer
layer, still allowing any duplication of the earlier
arguments. For n = 1 the first restart gives `g I`.

For the guarded version define `A₁ = h₁ (e L I)` and
`Aᵢ = hᵢ Aᵢ₋₁`, where L is left. These auxiliaries
work on the shifted restart rows. There is at least
one hit among the controls and the rest pass or hit.
For i > 1 use instead

```text
bᵢ = f₁ (fᵢ z Aᵢ) (fᵢ Aᵢ aᵢ₋₁)
aᵢ = hᵢ (fᵢ bᵢ (h₁ bᵢ)) .
```

Only f₁ is used as a saved selector. The two tests on
the inner arguments and the guard can all be supplied
as unary functions at layer i. On the restart input,
after the last layer restarts the new expression for
aᵢ is `h₁ bᵢ`. When h₁ is identity, f₁ is right
and this reduces to aᵢ₋₁. When h₁ is still the outer
constant, that constant gives the result of the first
restart directly. It gives `g I` by the calculation
with h₁ identity. In contrast, omitting the guard,
using `aᵢ = hᵢ bᵢ`, fails for every n ≥ 2. On the
initial first-layer invocation, f₁ misses when bₙ
is reached after the last-layer restart. The first
control never gets its turn.

This is a test of a particular transformation on
arbitrarily long terms. The inputs themselves have a
short solution.

## 6. Checks and remaining question

Run [cache.py](cache.py) with `python3 -B`. For the
binary example the script checks all 45 before and
24 inside callback values at each of the three
supplies by two evaluators. Among 207 applications
there are 18 before and 11 inside successes. The
chosen moves are sufficient against every table.
The family comparison covers 1,044 choices of
partition and active set for arities two through
five, with 2,928 before tests and 248,080 inside
comparisons. Omitting a guard loses 51,448 of these
inside comparisons. The repeated example checks
depths 1 through 5, including 45 closed rows and
15 packed equations. The four intended failures
are on the unguarded restart. The [promotion tests](promote.py)
are separate.

These are bounded checks of the local arguments.
There is no full saturation program, Lean check or
independent review here. The general problem left
by this test is how to deal with repeated conflicting
records when an old block cannot supply a selector
at a later test and no guard covers that failure.
