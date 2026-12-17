# One branching slot after a word of unary calls

**Draft bound at J for [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).**
Allow a single callback taking a branching slot f of any
arity and any number of unary or ground slots. The finite
test below gives a computable sufficient bound on simultaneous
local returns. For a simple sufficient case, on every dark
supply Y require

```text
Y (λf r. U (g rᵢ))   ≠   g I                                  (1)
```

for every unary rᵢ and every word U on the other unary slots.
It suffices to try words with no repeats, including the empty
word. There is **no** such exclusion on first reading f under g,
even with different directions on different requests. Nor is
there an exclusion on using rᵢ under g after reading f before g.
Section 1 allows some slots to skip (1).

The construction works on [both three-slot examples](routes.md#6-why-the-test-matters)
where two simpler rules fail. It also handles the same pattern
with arbitrarily many unaries on one branch. The key is to
test each unary separately using the callback. If the unary
comes before f, consult its saved copy. If f comes first,
ignore that saved unary. We implement this choice with a
lambda term, without inspecting any source code during a call.

This is an ordinary proof for review. The [program](prefix_unaries.py)
checks finite cases. There is no Lean verification or unconditional
bound for arbitrary slot lists here.

## 1. Conventions and the word tests

Use long normal forms modulo αβη, simultaneous capture-free
substitution, one atom o of order one and arrow order
`max(1+domain order, range order)`. Set

```text
S = o → o           I = λx.x             g : S → o
J = λg.g I          P = oⁿ → o           n ≥ 2
C = P → Sᵏ → o      y : C → o .
```

A power denotes a list. P and S have order two, C and g
order three, y and J order four. Abstracting over y gives
order five. Use the [same preparation](diagonal.md#1-conventions-and-the-two-tests)
as for two slots. It handles repeated occurrences and nesting
in the input. For each independent list seek a common ground
body in its globals and a ground spare b. It cannot write
g or the inside pin p. Initial inside tests are converted to
before by replacing p with `g I`. Let q be the resulting
number of requests, each with supply over b,g and goal `g I`.
A later shift uses the dark input d obtained by replacing g
with `λv.b`, and the goal p.

A global binding a branching slot must take one callback
as displayed. Treat a ground slot as unary by sending x
to `λz.x` and reading the result at b. Use (1) and the tests
below **after** this change. A callback with no branching
slots needs no test, and globals with only such callbacks
can take several. Equally one may handle a separate global
by the [two-slot theorem](diagonal.md) using its own records.

Write Y for the dark supply of y at d. A Y constant at b
passes vacuously. Otherwise its long body starts with its
callback and Y sends a callback constant at z to z. Write
r for the list of unary arguments and U for their composition,
outermost first. Use each index at most once in U. With
fresh ground holes z and z₁,…,zₙ write

```text
M(U)   = Y (λf r. U z)
P(U)   = Y (λf r. U (f z₁ ... zₙ))
R(U,j) = Y (λf r. U (g (λx.f b ... x ... b)))        (x at j).
```

M and P give b or select one of their holes. Success means
selecting a hole, or giving `g I` for R. These are finite
normalization tests. The P and R probes were used for
[replacement by unary interfaces](anchor.md#1-the-test).

**Test.** Choose a set T of unary indices for this global,
common across the list. Write V for U restricted to T,
keeping the order. At each d and every U require

* (1) for each i in T absent from U,
* success of M(U) implies success of M(V),
* success of P(U) implies success of P(V),
* success of R(U,j) implies success of R(V,j), for each j.

P(V) and P(U) need not select the same direction. When T
is the whole set the only restriction is (1). Outside T
the unary will just use the fresh value. No restriction on
duplication, number of calls or size of a substitution enters
this test.

## 2. Paths and sufficient lists

Use the [positive comparisons](rows.md#1-terms-and-levels).
A slot may be a constant miss D at b, a projection, or inside
a constant hit H at p. Only D and projections are used in
a quiet test. A list is sufficient at a supply if passing
the listed tests forces success for every denotable callback
at that level. We use only the following facts.

* If Y succeeds on an inside callback, all its positive tests
  are sufficient by monotonicity.
* If Y succeeds before, there is a [sparse move](sparse.md)
  with one quiet test δ of the callback and all positive
  tests of its erasure inside. A quiet test is necessary
  since Y itself has no g. We may trim any projection not
  used on the way to g and from g to its bound variable x.
  A test passing with a miss there passes with the projection
  as well.

With a written callback specialized at the older entries,
reduce repeated readings on a path. After a first projection
at a slot, use that same projection on the rest of the path,
including below g. A constant would have ended the reading
at the first visit. The reduced paths suffice for the above
tests. Before, the part up to g or the first f has form

```text
U (g v)                  or                 U (f E₁ ... Eₙ).
```

An initial U ending at b could not succeed. Inside, replace
the first possibility by U p. Indeed U b cannot succeed at
a dark Y, as neither term has a source of p. All slots
appearing in U are unary.

For a word W let its stops be the tests putting I at all
earlier letters and H at the chosen letter. Put D at every
unspecified slot. Let W⋆ put I on W and D elsewhere.
Write W⋆[a] for that vector with f assigned a. We use the
following sufficient lists.

1. M(W) successful gives the stops and W⋆ inside. These
   generate all positives of W p.
2. P(W) selecting h gives the stops, W⋆[H] and W⋆[h] inside.
   These generate the positives of W applied to f with
   p in arm h only. Here h stands for projection h.
   Before one can use W⋆[h] quiet, with just the stops
   and W⋆[H] shifted. Indeed with `g I` at h only the
   same probe succeeds and these are the trimmed tests
   of that callback.
3. R(W,j) successful gives W⋆[j] quiet and just the stops
   shifted. The callback of this probe uses f under g.
   Its erased tree ends at b after W.

In particular the before and inside lists for P are different.
M(W) also succeeds whenever P(W) or R(W,j) succeeds, by
setting the holes to p or replacing g by `λv.p`, and using
monotonicity.

**Consequences for an actual call.** With f before g, or
after U on an inside success, P(U) selects some hole. For
the before case replace g by `λv.p`. In either case replace
all arms of f by p. This can only improve the result. The
same reasoning gives M(U) if f was absent before g or the
inside answer ended in U p.

For `U (g v)` at a before success, each unary needed on the
trimmed quiet path is either in U or outside T. Otherwise
replace the callback with `U (g rᵢ)` for the first such
unary. It has the same erased tests and passes the old quiet
test, so it would contradict (1). If f is used under g at
direction j, R(U,j) succeeds by the same argument. These
conclusions concern only the quiet path. No claim is made
about the other branches below g.

## 3. The term

Save one block (F,R) and use a fresh block (f,r). At a first
placement use the double call below. At a repeat of the same
record use only its inner call, retaining the original F,R.

```text
y (λF R. y (λf r. main X t))
```

Here t is the list of implemented unaries. Use separate
callback holes main, test and side₁,…,sideₙ. For the moment
fill them all with copies of the original c. Write K a for
`λw.a` and Kₙ a for a constant of type P. In the following
expressions z is a ground argument bound afresh.

```text
Wⱼ       = sideⱼ Πⱼ r
u z      = f z ... z
vᵢ z     = f W₁ ... Wᵢ₋₁ z Wᵢ₊₁ ... Wₙ
X a₁ ... aₙ = u (F (v₁ a₁) ... (vₙ aₙ))

Bᵢ z = test (Kₙ z) I ... I (K (Rᵢ z)) I ... I        (exception at i)
tᵢ z = rᵢ (Bᵢ z)                                      i in T
tᵢ z = rᵢ z                                            i outside T .
```

All variables newly passed to the recursive body from (f,r)
are unary, namely u, the vᵢ and the tᵢ. The saved F is
available in the body to implement X. Use distinct fresh
binders including for the holes inside W and B.

A fresh constant at f wins. With fresh f a projection, a
saved constant wins. Two equal projections transmit their
arm. Saved i and fresh j different give constant Wⱼ.
No direct probe of the branching slot is used in X.

On the inside value of test, which is c or its erasure,
the formula for Bᵢ has this table.

| First part of c | i in U | i absent from U |
|---|---|---|
| U then f | Rᵢ z | z |
| U then p | Rᵢ z | p |
| U then erased g | Rᵢ z | b |

Indeed a letter i in U encounters the constant at Rᵢ z.
All other letters are set to I. If i is
absent, f gives z without evaluating any of its arms. A
later use of i in an arm cannot intervene. In the last
cell the projection under g would be lost. This is exactly
where (1) is used. All calculations on dark data with
a ground argument z still free are calculations of actual
transmission, so preserve the fresh x under g.

## 4. Where the surviving g can be placed

Consider a before application at which **every** continuing
request gets its g from c. On a given request keep g in
just the designated hole below. Erase it from test, the
other holes and the supply used for y. We check success
on each request with these separate choices. No term has
to detect the request.

### U then f

Let h be selected by P(V), and j the quiet direction of f
on the original call. Designate main if j=h, and sideⱼ
otherwise. Apply the before list for P(V) to the outer y.

* At saved V⋆[h] take the original quiet δ and original
  shifted tests on the inner call. On δ the unaries in
  U all pass. At f we obtain j for j=h. Every remaining
  required unary then passes, using the first row of the
  table in section 3 and the saved I on V. Thus the actual
  direction and the path under g are both preserved. If
  j differs from h, X gives the result of the designated
  sideⱼ at the original quiet arguments. That result is
  `g I`. Even the erased main still reaches f after U.
* On a fresh shifted test the actual fresh unaries are
  preserved throughout, since the saved values on V are
  I and the table bypasses the other saved unaries. A
  fresh f hit passes. An equal projection acts unchanged.
  On a different projection l, Wₗ hits because it is a copy
  at the very same positive test. Thus we can promise the
  actual unaries with f either h, a hit, or a miss. No
  other projecting direction is needed. The hit in place
  of a different projection is an improvement inside.
* At a saved stop on V take the inside list of M(U) fresh.
  Through U the first fresh stop or saved stop gives p.
  Earlier unary letters pass. The fresh list also allows
  all of U to pass, in which case the saved stop answers.
  The written callback needs only that stop on U.
* At saved V⋆[H] take the inside list of P(U) fresh.
  Either U has a fresh stop or X hits, since fresh f hits
  or projects. In the latter case promise U⋆[H].

### U then g

Designate main. If f is used under g at j, take the outer
before list for R(V,j). Otherwise take the analogous list
for `V (g I)` by M(V), namely V⋆ quiet and the stops shifted.
With the saved quiet vector and fresh δ, every unary actually
needed transmits. In T each such index was on V, as proved
in section 2. All other needed unaries simply use the fresh
value. A required projection at f is the same on both
blocks. Thus the written δ is implemented, including under g.
The fresh shifts can use just the stops on U. At a saved
stop use M(U) inside, as above.

### Separation

If the designations differ, take the double call as one
fixed operation on the separate callback holes. With y
fixed it has order four, and uses no older local in its
definition. For each before request the surviving source
can be put in the designated hole alone by the preceding
calculation. Thus the [sparse move](sparse.md#3-one-test-for-a-surviving-application)
can give that hole the continuing test. The shifted tests
use the erasures and are unchanged on restoration. Existing
inside requests pass by section 5. Each child gets strictly
fewer before requests, so we can keep its slots at full arity.

If all designate the same sideⱼ, f is used before g with
that direction on every request. Simply replace f by
`λa₁ ... aₙ.vⱼ aⱼ` using the **fresh** f and fresh unaries,
with W as in section 3. There is no saved call in this
case. On quiet j the actual argument is preserved. On
any inside test with a different projection l the first
encounter with f restarts the original c at l with all
other slots unchanged. Thus the inside table is preserved.
This is the one-slot [restart](retry.md#3-restarting-on-a-mismatch).
Its alternatives need only inside solutions, since every
continuing quiet test uses the main copy. The written
projection is always j if needed. One may equivalently
use the fixed restart operation on separate unary holes.

The remaining case is that all designate main. Use the
saved call, with only inside requirements on the other
holes. All promised projections of f on the new shifts
agree with the quiet one, when both project.

## 5. Changing the callback while reusing the saved block

Use the [written and physical variables](ray.md#4-the-invariant-at-a-cut)
separately. An implementation on physical variables
dominates the promised written entry on each test, also
after shift. Group existing inside rows by the same dark
globals and agreement on **written** projections, meaning
no local has two distinct projections in a group. A miss or
a hit can coexist with any projection. Reserve a group for
each surviving before request on its erasure and require
agreement also with that request. New shifts join this group.

**The common prefix.** Normalize the written callback
leaving the older written variables free. On each older
variable follow the common projecting child wherever
there is one. Individual assignments can cut this tree
short at constants. Hence before reaching f the successful
inside callbacks in a group all have one of the forms

```text
U′ p                  U (f E₁ ... Eₙ),
```

where U′ is a prefix of U. If any reaches f, use its U.
Otherwise take a longest prefix among the actual successes.
Remove repeats by first occurrence, preserving prefix order.
A ground older variable with no projecting row just ends a
path. In a reserved group use the **before** U. Until f
or g that path had only projecting older entries. An
ordinary inside success there either follows it or stops
early at p. If the before callback reached g before f,
the inside tree must stop at p on a prefix of U, since
it cannot succeed on a unary word ending at b.

**Saved choices for ordinary groups.** Take V as before.
If some member reaches f, use the inside list for P(V)
with its selected h. Otherwise use the inside list for
M(V). Use these same saved choices on **every** member
of the group at placement. These lists are sufficient
regardless of whether an original callback hits on the
listed vectors. At a repeat only the same saved choices
can occur. In a reserved group choose by the before case,
using the inside list for P(V) when f is early, or the
stops together with the saved quiet vector of section 4
when g comes first. For V⋆ sufficiency inside follows from M(V).
For V⋆[j] replace g by `λv.v p` in the successful
R(V,j) probe. This produces the callback V applied to
f with p at j and b elsewhere. Its other minimal positive
V⋆[H] is already implied by V⋆[j] because H dominates j
inside. In particular the quiet vector is included even
for a shift which first arrives after the saving step.

Here and below we can list V⋆[H] redundantly along with
V⋆[h]. The explicit H test is useful in the before list,
where a quiet projection and a shifted hit are different
requirements.

**Fresh choices on every saved row.** Let U now denote
the full chosen word of the group, not the possibly
shorter U′ of an individual callback.

* On an actual U′ p take the inside list of M(U). This
  is available even if U was selected using a longer
  member, by section 2. Through U′ the saved entries
  on T either pass or give a hit, unless a still earlier
  saved stop has answered. The fresh prefix passes or
  stops as well. Thus the first applicable stop or the
  terminal p answers. Promise only this prefix or stop,
  with f missed.
* On an actual U then f, the saved choices are the
  stops of V, V⋆[H] or V⋆[h]. For the stops and H
  use M(U) and P(U) respectively, just as in section 4.
  For h use **all actual positives** of the current
  callback. The unaries are unchanged. On a fresh
  disagreement W gives p at that very positive test.
  Again only h can be required as a written projection.
  In a reserved group this h is the before j, since
  all designations are main during storage.

This proves success and compatibility at placement and
on every repeat. In the separation case of section 4
it also proves success on any one existing inside row
by using the singleton ordinary group. Nothing requires
the callbacks at two visits to agree on their branches.

## 6. Realization and bound

For the nonsplitting steps implement W and the unary
probes by [inside synthesis](cuts.md#2-a-finite-obstruction)
on the physical older, saved and fresh entries. For W
require a hit on exactly the needed positive tests of
the current written callback at the specified projection.
For B require the indicated hits and transmissions. Test
transmission by giving its ground argument z the pin p.
On a dark assignment the open result can only be b or z,
so a hit forces z. On an existing inside row it may improve
to constant p. Test a required constant hit with z=b.

The original written c with the older implementations
substituted witnesses all these positive requirements,
by the tables and domination. This is only an existence
argument for finding the auxiliary terms. It does not
assume an implementation of the new recursive call.
Use the actual fresh slots at this step, and the auxiliary
terms found by inside synthesis. Restore any erased
global supplies by monotonicity. Thus even repeated uses
of one implemented slot in the written continuation
have the promised meaning. The [bounded shapes](colours.md#3-a-finite-list-of-operations-for-the-syntax)
apply to the auxiliaries, including z as one extra ground
input. Apart from arbitrary words in older unary names the
number of different data at an auxiliary is bounded by
the inside inputs and the boundedly many full blocks,
with at most the fresh block and z added. A necessary
non-unary query strictly decreases this count in each
child after unanimous projections are removed.

As in the [two-slot bound](diagonal.md#7-the-bound),
work in intervals with unchanged before set Q. At a local
head discharge the hits and follow projections. Ordinary
calls binding only unaries or grounds preserve compatibility.
If the head supplies the surviving g on any request, it can
stop that request by the sparse move. Start a new interval
at any strict decrease of Q, including a separation. Allow
one promotion there, meaning a binding of a block at full
arity for arbitrary later use. Within an interval store just
once per record. Include the following finite data.

* The global and Q, and the chosen T.
* For each before request the case U then f or U then g,
  the word, δ, and the saved choices of section 4.
* For each ordinary group number, absence or the full
  word U chosen in section 5, whether some member reaches
  f, and the saved list and direction if present.

A repeat requires equal data. Ordinary groups may shrink
and never receive shifts. A reserved row arriving after
placement inherits the quiet saved vector. The recursion
with Q unchanged proceeds into a proper subterm of the
written solution, including on a repeat. At the fixed
operation for separation Q decreases even though there
are copies. The auxiliaries do not use this recursion.

Take B at least one and at least the number of assignments
to any new block, using products of arity plus two for
the slots, including at separations. With q initial before
requests let

```text
c₀ = 0             cᵢ₊₁ = B (cᵢ + 2q) .
```

At a decrease keep the old ordinary and reserved groups
and the immediate shifts separate, refining by the new
written block. Thus c_q ordinary numbers and q reserved
numbers suffice. Count N possible records on these
numbers, allowing all repetition-free words of the slot
lists and all subsets of their finite assignment sets.
Include the other record families if combining rules on
different globals. A sufficient promotion budget is

```text
q + (q+1) N .
```

Run the [bounded promotion calculation](promote.md#6-termination-and-scope)
with the [word procedure](colours.md#6-the-finite-calculation).
It tests actual terms of the allowed shapes. Coverage
follows from the preceding descent. Expansion and testing
give soundness. The number of records did not depend on
the size of the library computed using the budget.

As in [preparation](uniform.md#1-scope-and-the-spare),
for closed pure witnesses check inhabitation of each
original unknown type separately and use its inhabitant
to fill the spare. For open witnesses use the spare and
collapse extra atoms. Undo any padding. On a rejected list
return zero. Otherwise print and normalize a solution, or
find one by enumeration after the positive decision. At
ground-head height h′ and maximum total number M≥1 of child
tests from one row at an [original move](tokens.md), the
bound on simultaneous local returns is

```text
q Mʰ′ .
```

Take maxima over the finitely many preparation alternatives
and sums for lists kept simultaneously. This bounds what
one successful derivation needs. Failure of the word test
alone gives no negative answer.

## 7. Examples and checks

With two unary slots write L,R for the binary projections,
Z for unary D and K for the unary constant constructor.

```text
A    Y c = c L (K (c R Z (λx.c L I (K x)))) Z
     c f r t = f (r (t b)) (g t)

B    Y c = c D (K (c L I Z)) Z
     c f r t = r (g (λx.f x b))

C    Y c = c R Z Z
     c f r t = g (λx.f b x)

D′   Y c = c D Z I
     c f r t = g t .
```

The letters on the left label separate supplies for the same
parameter. At A the direct probe chooses L. The quiet
choice is R and the last re-entry uses L,I,H to return x.
On that arm Bᵣ z gives z because f comes first. Keeping
the saved r everywhere instead loses x. At B the reverse
choice fails. Here r comes first, so Bᵣ z gives the saved
r applied to z. The outer hit can answer before consulting
the missing F. B and C need opposite projections at the
first use of f under g.

For A through C take T to be both unaries. For all four
take T to contain only r. This is the **only** subset working
for this list. At B deleting r from the word r loses the
f probe. At D′ retaining t violates (1). With t left fresh,
D′ can transmit x. With both retained, Bₜ gives b on
the erasure of `g t`, and the whole result is `g (λx.b)`.
The checks use the two-parameter body with the same c in
all holes. The separation argument explains where its
surviving g is supplied.

For k≥2 the A computation extends to a branching slot
of any arity. Use the first and last projections, still
written L and R, and b between the displayed arms. Set

```text
Y c = c L (K (c R Z ... Z (λx.c L I ... I (K x)))) Z ... Z
c f r₁ ... rₖ = f (r₁ (... (rₖ b))) b ... b (g rₖ).
```

With a nonempty unary prefix, a first slot other than
r₁ immediately misses. A first r₁ restarts with r₁
missed. With an empty prefix none of the unaries at
the outer call transmits x through a leading g. Thus
(1) holds for every k. At the last re-entry every one
of the k unaries is read. Replacing the use of any
one of them in the first arm by Z loses the result.
This includes the [failure of the two-coordinate restriction](routes.md#6-why-the-test-matters)
at k=2.

Run `python3 -B prefix_unaries.py` here. The bounded
[checks](prefix_unaries.py) use typed terms, long forms
and separate head reduction.

* For all 285 binary and unary supplies, 198 pass
  (1). All 4,914 successful applications on these
  supplies pass the new construction. On the other
  87, the program checks 2,102 additional successes
  meeting the path condition locally. The 93 cases
  omitted here are outside that condition. The
  [two-slot theorem](diagonal.md) covers them separately.
* For a branching slot of arity two to four with two
  to five unaries there are 2,115 word tests, 428
  ordered relays, 20 tagged positive calls with the
  opposite choices checked, 17 cuts and five products
  at J. A separate product checks the mixed choice of T.
* With two visits using one saved block, 220 successes
  and 220 changes to the wrong branch give the same
  long forms before and after the transformation. The
  terms read both old and new variables under g.
* Five failing tests with a new unary first needed under
  g check the exact lost answer. Ten further failures
  test the two fixed choices of always using the saved
  unary and always ignoring it.

The unresolved case already arises when one unary can
be needed before f on some requests, after f on others
and first under g without f on yet others. The word test
does not establish that a common choice of T must exist.
Several unrestricted branching slots are a further problem.
