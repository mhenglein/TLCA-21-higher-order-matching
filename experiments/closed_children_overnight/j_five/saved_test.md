# Recovering an earlier choice from a successful test

**Draft ordinary theorem for [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).**
At the target J and order five, a call may supply
different projections of a branching slot and also a
constant miss. Keeping the earlier slot itself then
need not work. Keep its **test** as well. On a row
where the earlier callback hit, the new expression
always gives a projection or a hit. On the required
before rows it still selects the correct arm.

This removes the syntax restriction on the supplied
terms in [the earlier split](previous_arm.md) under a
finite condition on pairs of steps. There can be a
problem on a row that moved inside **later**. Only
some intervening calls can cause one. If the graph
of these dependencies has no cycle we get a computable
sufficient bound on simultaneous local returns, with
the separate all-main hypothesis in section 1.

For a simple case take one global that binds a
branching slot. If at most two requests there can
depart from the path to g, the graph is empty.
The [example](#6-an-extra-invocation-at-a-miss)
also covers a third such request and a varying
first direction. Another example gives an actual
loss after an intervening call. There is no
unconditional bound or Lean claim here.

## 1. Setting and separate hypothesis

Work up to αβη on one atom o of order one, with
`ord(A → B) = max(1+ord(A), ord(B))`. Use long normal
forms, simultaneous capture-free substitution and
fresh binders between copies. Write

```text
S = o → o        I = λx.x       g : S → o      J = λg.g I
P = oⁿ → o       C = P → Sᵏ → o                y : C → o .
```

Powers stand for lists. The orders of P,C,y,J are
two, three, four and four. Abstraction over y gives
order five. Each y binding a branching slot takes
one callback of the indicated type with its own
n ≥ 2 and k ≥ 0. Its branching slot is f and its
unaries r. Allow several callbacks at other globals
binding only ground or unary slots. Additional ground
slots at y can be made unary by constant supply
and reading at b.

Use the [finite preparation](rows.md#3-removing-nesting-from-the-input)
including repeated and nested unknowns. Follow
[the spare and closing conventions](uniform.md#1-scope-and-the-spare).
A list asks for one ground body over its leading
parameters, called globals, and a spare b. It cannot
use g or p directly. Change the initial inside requests
to before by putting `g I` for p. Write q for the
resulting count. Before we require `g I` over b,g.
Inside we require p, with the globals dark, obtained
by putting `λw.b` for g. A slot has a projection or
a constant miss D at b, also a constant hit H at p
inside. Use [comparison by hits](rows.md#1-terms-and-levels)
on denotable values including the shift inside.

For the case where all labels below are main, assume
one of the following.

* Use the [second requirement alone](previous_arm.md#2-hypotheses)
  on the marked-position replies. That is, check the
  shifted stops off the first arm when the early
  direction is that first arm, and the full inside
  bullet on prunings of a common shape.
* Use the [common-tree test](common_arm.md#one-test-for-all-the-earlier-choices)
  alone. Count an input as relevant whenever a saved
  stop off the first arm can be required in either
  of those two bullets at any global. Check the
  selectors Dᵧ there for all branching globals.
  The [proof on the common tree](common_arm.md#3-the-common-tree-as-an-actual-term)
  uses the projection syntax restriction only to
  justify the split and to rule out off-arm stops
  on non-relevant inputs. Here the split will be
  proved separately and the latter exclusion is
  by the definition of relevance.

In these tests use fixed representatives. In particular
one need not assume that f arguments in a dark supply
are literal projections. The second option allows the
set of relevant inputs to be overestimated.

## 2. The steps that can need a saved test

Follow a successful written term with the [sparse
rule](sparse.md). During an interval of unchanged
before set Q there is one before row per surviving
index. On loss of any of these, we may keep the
full new slots on each child and start again. This
includes a surviving g from the head on any of
the before rows. Otherwise use the head dark, Y.
Restoring a supplied g at the end preserves hits.

Consider a written callback specialized on a row,
called c, and write c⁻ for its erasure. An inside
hit gives a sufficient list by taking all positive
tests. A before hit gives a quiet vector δ of
projections and misses, sufficient together with
the inside positives of c⁻. Trim δ to the
[unique path](retry.md#2-the-projection-is-intrinsic-to-the-call)
to g and then to x bound there. Drop repeated
queries along a path, even across g. A projection
takes its earlier arm and a constant has already
stopped.

Say f is early if it occurs before g. In this case
write j for its quiet direction. With U the preceding
unary word, the [first arm](arm_tags.md#2-an-arm-and-its-word-of-positions)
h is given by

```text
Y (λf r. U (f z₁ ... zₙ)) = zₕ
```

on fresh ground names zᵢ. Label this before request
sideⱼ if j differs from h. In all other cases give
it the label main.

Independently, classify the path as [Path, Exit or
Late](first_exit.md#2-the-path-test). Cutting branches
not on the path to b gives the single-path callback.
Path means that this still succeeds. Exit means that
it even loses the head g. Late means that it keeps g
but loses x. If f is not early we always have Path.
Indeed the erasure then has only unary stops and
keeping just the path preserves them and the quiet
test. A side label always implies Exit. The first
arm is not j so with just j retained even the
application with g replaced by `λw.p` fails.

Make these reductions before saving a test.

1. If all first uses of f under g agree when present,
   use [restart](retry.md#3-restarting-on-a-mismatch).
   This includes all labels equal to one side.
2. With all labels main use the [marked position
   operation](arm_tags.md#5-the-two-calls) under
   section 1. Its first test is vacuous here.
3. If there is no Late, use [first departure](first_exit.md#2-the-path-test).
   A split decreases Q on all children. A common
   Exit label permits restart. All Path is already
   covered by all main.

We are left with **different labels**, at least one
side and at least one Late. There must therefore be
at least two distinct non-Path requests. The two
requests need not be the ones giving opposite
first uses under g.

For each Q make a finite list of possible keys κ
for the remaining cases. A key specifies y and per
request its early direction j or blank, and its
Path, Exit or Late status. It can include its
full reduced before callback and label. Enumerate
[finite tables](rows.md#2-computing-the-finite-data)
or reduced trees. Under a first g it suffices to
retain the tree to x, cutting nested g to b.
Only the finite possibilities above enter the
tests. An overestimate retaining the stated
implications is enough.

## 3. A witness for the selector

We need a slightly more precise form of the
[previous split](previous_arm.md#4-splitting-with-o).
There the double call has a main hole, a test hole
and one side hole per direction, all of type C.
On an outer choice i and a different fresh choice l
the response is

```text
Sᵢ  = sideᵢ Πᵢ R
Wₗ  = sideₗ Πₗ r
Eᵢₗ = O (Sᵢ,..., Wₗ at i,..., Sᵢ)
Gᵢₗ = P (Sᵢ,..., Eᵢₗ at i,..., Sᵢ)
P(a₁,...,aₙ) = y (λu w.test (Kₙ (u a₁ ... aₙ)) w).
```

Here F,R are outer slots, f,r fresh slots, Kₙ is
the constant constructor and O is an extra argument
of type P. The probe denoted P in this display
selects h when the test callback starts U then f.
In `y (λF R.y (λf r.main X s))` put `sₐ z = Rₐ (rₐ z)`
and let X use F on n results. Its i-th result uses
f with its i-th ground input at i and Gᵢₗ at each
other l. This is a fixed term with five kinds of
parameters including y and O.

**Local facts.** Before, put c only in the designated
hole, c⁻ in all the other holes. At early f it suffices
that O selects j. Otherwise **any quiet O** works.
Inside, put c everywhere. Any projection or H works
for O. Even D works if c ends at p before f.

Indeed the [proof by outer tests](previous_arm.md#preparations-for-varying-projections)
uses only the indicated value of O, not the syntax
of Y. At an inside test a hit of O improves any
projection. If f is absent above p, the inside
reading is just its unary prefix on both calls.
For g before f only the two agreeing quiet choices
are needed under g. On the shifts the unary prefix
suffices. We use O as an independent argument here,
so restoring g in its implementation can only improve
the comparisons.

Mark `bad(t,y)` if, at the dark input t, there is
some successful inside c on which this double term
with O=D fails. Test this directly on the finite
tables. One may overestimate bad by allowing
every t where a non-Path before success is possible
at this y. To check the implication, in an inside
success replace p by `g I`. If the new success is
Path, the original has a single successful path
to p in the sense of [the one-path argument](ray.md#3-a-before-path-and-its-shifted-rows).
Use its stops and endpoint as the sufficient tests
on both calls. Earlier stops still answer. Where
both project they agree. No disagreement is needed.

### First occurrence of a key

Keep the original application with a raw block V,A
for f and the unaries. Use the original quiet and
shifted tests. Inside use sufficient tests **met by
the original callback**. Section 4 gives a choice
of such tests preserving compatibility where needed.
Keep the original written callback M available for
the following existence proof, implemented with the
then older variables only. It does not contain V,A
free. Test the saved slot V by

```text
O z₁ ... zₙ = M (Kₙ (V z₁ ... zₙ)) A .
```

The f at every use now ignores its arguments and
calls V on the names. No name or binder from a
later step is captured.

* On an early quiet test, after erasure, M starts
  with the unary word U then f. A passes U and V
  selects j. So O selects j.
* On every saved inside test α, including the
  shifts at this very step, `M α = p`. Follow the
  tree until it ends or first reaches f. In the
  first case O is constantly p. In the second V
  cannot be D. Thus O is a projection or constantly
  p. This also covers a hit at V itself.
* On any descendant of these inside tests the
  assignments to all the parameters used in O
  are retained. On a **later** shift of an early
  request its saved quiet assignments shift unchanged,
  and O still projects to j.

These arguments apply to the original promised
entries. The actual older implementations dominate
them. Inside they preserve a hit and can only
improve a projection to a hit. Before, a projection
on the dark data persists. Thus at a repetition of
the key we have the needed selector except possibly
on **later shifts from requests blank at that key**.

The displayed M is not a recursive definition of the
answer. At the split view O as one extra hole, so
the fixed operation on all holes still has order
four. Its before comparison uses O erased and just
the designated callback unerased. By the sparse
rule the only before demand goes to that callback.
The O argument has only inside tests and the displayed
term witnesses them. Solve them by
[inside synthesis](cuts.md#2-a-finite-obstruction).
It is also permissible to retain its fresh ground
binders in this child. Other children descend into
the original proper argument body. As the labels
differ, every child has fewer before requests.

## 4. Later shifts and a graph

Consider a key κ, its global y, and a blank request
a there with `bad(dₐ,y)`, where dₐ is the erasure.
Draw an arrow

```text
κ → λ
```

to **each** possible key λ for this same Q at which
a has non-Path status. Allow the two globals to be
different. Repeat for every such a. There are no
self arrows since a blank has Path status.

**Hypothesis.** Require that the graph for each Q is
acyclic. In saving a new raw block at λ, invalidate
every earlier saved test at κ with `κ → λ`. If Q
changes discard all these records. With Q unchanged
save a new raw block only for a key having no valid
saved test. A repeat of a valid one uses section 3
for a strict decrease.

### Why an uninvalidated test suffices

For the one outstanding case in section 3 track
compatibility of projections with a on the original
written variables. A variable may miss on either
side. No variable may project differently on both.
All new rows arising from a after the saved step
and their descendants remain compatible as long
as the record stays valid. We spell out the choices.

* A local descent preserves older assignments. At
  a unary-only step no new projections can disagree.
  In a restart state every new written projection
  uses the single direction for that child.
* Across a raw step the old reserved groups become
  ordinary groups. Keep origin labels but **do not
  merge** any groups. Compatibility with a single
  a does not imply pairwise compatibility where
  a misses. At a marked position step consider an
  individual tracked row even if its group is now
  ordinary. If a starts U then g, that row ends
  at p on a prefix of U as explained below. If a
  starts U then f, that row can similarly end at
  p earlier or reach f after exactly U. This follows
  by normalizing with older locals free. Every older
  position encountered up to this point projects on
  a and either agrees or stops on the inside row.
  On rows ending before f promise no f projection.
  On one reaching f even the group's common tree
  must have the same U and hence the same first
  arm h. By [the placement and reuse proof](arm_tags.md#6-reuse-and-termination)
  this is the only new projection that can be
  promised there. The step is all main so a itself
  uses h in this case. Immediate shifts satisfy the
  same compatibility by the reserved group argument.
* At a raw step λ while κ stays valid, a has Path
  status. In the before erasure record its path ρ
  up to g. Use the quiet continuation and all
  stops on ρ. For any already tracked inside
  descendant of a, use these stops and the endpoint
  of ρ as inside tests. These are sufficient and
  met. By [the path proof](ray.md#3-a-before-path-and-its-shifted-rows),
  the callback following ρ to p with b elsewhere
  succeeds. On a compatible descendant the same
  path meets p no later than the erased g. To see
  this, a path ending instead at b with all other
  arms raised to p already fails by the free-name
  identity on that prefix of ρ. It would dominate
  that unsuccessful reading's entire inside callback,
  contradicting success of the descendant. Thus
  all new projections are compatible, even if
  δ additionally uses letters under g.

At the repetition of κ, a is still blank. Its
erasure is a unary word U ending at b. Every
compatible inside descendant must finish at p
by the end of this word. Indeed an older constant
can only cut the word earlier, and `Y (λf r.U b)`
cannot supply p. Hence O=D is harmless there,
as required.

## 5. Counting the changes

In reverse topological order compute

```text
b(κ) = 1 + sum of b(λ) over arrows κ → λ .
```

Every placement after the first at κ needs at least
one intervening placement at an indicated λ.
The intervals between consecutive placements at κ
are disjoint. Induction therefore bounds the count
at κ by b(κ). Let P₀ be the maximum over Q of
the sum of these bounds for that Q, taking zero
for an empty graph. Then put

```text
L  = q + (q+1) P₀
c₀ = 0                  cᵢ₊₁ = B₀ (cᵢ + 2q).
```

Here B₀ ≥ 1 bounds assignments per full block including
fixed operations. Take products of arities plus two,
with the addition in each factor. There are at most
L changes by raw placement or strict decrease. After
each change move the former ordinary and reserved
groups and up to q additional sets of shifts to
ordinary groups, refining by the full new block.
Start fresh reserved groups. If the common-tree
option is used, this preserves the exact raw entries
on each group as well. For section 4 one can keep
the origin of a row just for the induction. There
is no need to split groups further or add this
history to the finite records.

As in [the previous count](previous_arm.md#6-a-computable-bound)
take N counting marked position records on c_L ordinary
numbers and q reserved numbers. In each interval
between changes charge a full block only once per
such record. A sufficient promotion budget on each
path is

```text
L + (L+1) N .
```

Use [bounded promotion](promote.md#6-termination-and-scope)
and the [finite unary calculation](colours.md#6-the-finite-calculation)
including the bounded forms of the inside witnesses.
The induction on before count and written size now
proves completeness on passing lists, with inside-only
children handled independently by the projection
procedure based on Padovani's cellularization.
Soundness is by expanding the printed terms.

On rejection take zero. On acceptance expand, undo
padding and normalize with the original spare rules.
For pure solutions check inhabitation of every
original unknown type including on empty lists and
use a long inhabitant body in place of the spare
with fresh names. This preserves hits. For e the
resulting long ground-head height and M₀ ≥ 1 bounding
the total children per row in the
[original moves](tokens.md), use

```text
q M₀ᵉ
```

as a computable sufficient bound on simultaneous
local returns. Take maxima over alternatives and
sum for simultaneous lists. This obtains the
number by a separate terminating calculation.

### A simple empty graph

With just one branching global suppose that at
most two before indices can have non-Path status
at it, allowing **all** possible successful before
callbacks independently. Every key requires both
indices non-Path. Thus every blank at such a key
is on an input that never has non-Path status.
There is no arrow. This observation puts no
bound on the other requests. It still needs
section 1 for all main.

## 6. An extra invocation at a miss

Take binary projections L,R and unaries r,t. Write
K for a unary constant. Use one branching global.
On its before requests allow arbitrarily many
copies of the 18 one-direction supplies below,
arbitrarily many of Z, and at most one request
each with A′ and T.

```text
12    c v                            v any quiet triple
 6    c D (K (c i I a)) D            i = D,L,R    a = D,I

Z c  = c L (K (c R I D)) D
A′ c = c L (K (c R D (λx.c L I (K x)))) (K (c D D I))
T c  = c L (λx.c R D (K x)) D .
```

A′ has L, R and D in the f position. Its final
invocation is observable. For `c = λf r t.t p`
we get p, but for `λf r t.t (f p p)` we get b.
These callbacks agree at **every** f projection,
so no replacement by a supply using only those
projections can preserve the inside table.
The Z probes with empty word and with r select
L and R respectively.

**All main.** Use `saved_t b` for a saved R against
first arm L. For Z no off-arm stop is required.
If it moves from L to R it never comes back to L.
With r in the prefix it starts on R and remains
there. In A′ the extra invocation from t cannot
visit an arm when f is reached first in the callback,
since its f is D. It also cannot reach any f after
a nonempty prefix. Starting with t gives that last
invocation which has f=D. Starting with r next
reads r at D. Thus in an arm reading the extra
term can only give b, leaving the A calculation of
[the earlier proof](previous_arm.md#7-examples).
Only t on R can take the reading back to L.
The same reply works for T. The one-direction
lines never need an off-arm reply. This proves
the first option of section 1.

**Graph.** Of these supplies only T has any Late.
The one-direction supplies have Path by restriction
to one arm. For Z or A′ a Late would need early
f with j=h. When h=R for Z, the prefix already
forces the last invocation and only R can be read.
Otherwise h=L. The only way to change from L to R
is the outer r, which ignores its argument. It cannot
pass the bound x to a later computation if it first
fires under the surviving g. If it fires before g,
a surviving g on L requires a return to L, possible
only for A′. This return is to the final L invocation
with r identity and t constant. There is no further
visit to R under this g. In particular the first
visit to R already loses the head on deleting the R
arm. The extra t invocation of A′ yields only b when
f comes first. Thus a column with j=h either has Path
or loses the head. Every key must contain T.

For Z even
at O=D every inside success passes the double
operation, as checked on all 150 tables below.
One can see this directly. If a prefix reaches
an arm via r it can only be R and there is no
other visit. With empty prefix any successful
switch on a callback must start by reading r on
L, then reach the R endpoint with r identity
and no t. The saved L stop is then at the first
r. In the inner call with outer L and that stop,
the L arm gives p already, without any disagreement.
The R endpoint on the outer tests uses the outer
reply on a disagreement. These are the only two
projecting arms to check. The single-arm successes
are Path after lifting p to `g I`.

Consequently only a blank A′ can give an arrow.
Its target uses A′ non-Path and has no outgoing
arrow. This proves acyclicity. Both kinds of
vertex can occur. Take T on `f (g r) (t b)`.
Use A′ either on `g I` or on `f (r (t b)) (g t)`.
Give Z the switching callback `f (r b) (g I)`.
Add literal requests at L and R with opposite
first uses of f under g. Independent callbacks
on these requests can be supplied by a further
order-three parameter. They make real calls of
one common body `y e`. The graph test itself
requires no assumption that these choices are
made in the same witness or in any particular order.

**Why recover the slot.** At the inside test
`(D,D,I)` on `λf r t.t p` the saved V is D
but O is H. On the next inside callback
`d = λf r t.f (r p) (t b)`, A′ d gives p.
The double call with V in the selector position
gives b. With O it gives p.

### A later shift can lose the choice

Here is a boundary for a simple extension without
checking intervening calls. Take Y=A′ and use T
also as an intervening global. With an ignored
first block use

```text
Y (λV A B. T (λh a d. Y (λf r t.
    h (g a) (f (r (d b)) (t b))))) .
```

The ignored block leaves the inner expression.
T first takes L. It gets g with an argument that
uses the R arm with d constantly the fresh x.
The innermost call there returns x as in the
inside calculation above. Thus we have `g I`.
The first block needed no f, and its entire
callback erased at g normalizes to b, independently
of V,A,B. Its recovered O is D.

At the later Y, the before continuation from T
also has no early f. But the shifted R call now
uses the successful d-shaped callback with x
instead of p. Replacing this Y by the double call
with main designated and O=D loses x. A projection
instead succeeds. This tests precisely the invalid
inference about delayed shifts. A single request
here needs no such split and is no counterexample
to a bound or to the decision procedure.

## 7. Checks

From the repository root run

```sh
python3 -B experiments/closed_children_overnight/j_five/saved_test.py
```

The [program](saved_test.py) uses the
[344 before and 150 inside tables](asymmetric.md#8-reproduction-and-limits).
It checks the 21 displayed supplies and the two
earlier A and X controls.

* On 11,362 original applications it checks 1,593
  successful before choices and 1,329 inside
  choices of the selector. With a deliberate D
  the inside failures are six each on A,X,A′
  and four on T. There are none on Z.
* On 2,700 positive inside assignments the recovered
  selector gives 1,696 hits and 502 projections
  each way. On 368 distinct early before table and
  quiet-vector pairs it selects the required arm.
* There are six inside controls, six tests at two
  successive calls, two positive products and one
  negative product at J and three checks with an
  intervening T. The row tests use long normalization,
  a three-value observer and head reduction. The
  open choices and products use long normalization.

These checks do not implement the general search.
The proof is ordinary mathematics for review and
has no Lean verification.
