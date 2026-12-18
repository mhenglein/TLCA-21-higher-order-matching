# Recovering choices in an order on the before inputs

**An order-five bound at J, for [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).**
There is a way past [the opposite orders of the
same unary](paid_path.md#8-checks-and-a-limit).
We can often recover a branching choice **without
checking the earlier block at any slot**. The
test now compares the before inputs, with no
condition on the order of the inside readings
when the graph below is acyclic.

Here is one consequence. At each global binding
a branching slot take one callback with **one**
such slot and any number of unaries. Its arity
and all other counts may vary. Assume

* at each dark input all the arguments given
  to this branching slot are literal projections,
  or each ignores its arguments or is a projection
  in one fixed direction for the input, and
* across all these globals at most one erased
  before input permits a **non-Path success
  aligned with its first visits**.

Then there is a computable sufficient bound on
simultaneous local returns. Alignment means
that every first child on the path to the
surviving g agrees with the required child.
The single path need not succeed by itself.
Multiple other inputs may reach g after a
different first choice.

**Correction.** Checking only Late successes
in this example condition would miss an
[aligned Exit](choice_words.md#6-reproduction-and-scope).
That broader sufficient condition is withdrawn.
Section 5 still has a bound by the more precise
[reply test](reply_inputs.md).

This is an ordinary proof using [the shorter
path construction](paid_path.md). The full test
also covers multiple branching slots. The result
is conditional, with no Lean verification or
claim about an arbitrary order-five list.

## 1. Setting and finite condition

Use [the same notation](paid_path.md#1-notation-and-earlier-steps)
and [finite preparation](rows.md#3-removing-nesting-from-the-input)
at `J = λg.g (λv.v)`. Types are simple over
one atom o of order one. Put
`ord(A → B) = max(1+ord(A),ord(B))`.
Use αβη equality, long forms and simultaneous
capture-free substitution. A ground body over
globals of order at most four and the spare b
must give `g I`, with `I = λv:o.v`, on each
before request. It cannot name g or the pin
p. Put `g I` for p to convert any initial inside
requests to before. Group identical erasures
to one dark input t per class by putting
`g := λv.b`. Later shifts ask for p on t.
Use the [open and closed pure conventions](uniform.md#1-scope-and-the-spare).

Each global y binding branching slots takes
one callback, with slots of types `oⁿ → o`,
positive n after padding. Branching means n ≥ 2.
Other globals can take several callbacks.
Use the [Exit test only](paid_path.md#exits)
from the previous result at all steps with a
failure of alignment. If one choice per slot agrees
with all first uses under g, [restart](retry.md#3-restarting-on-a-mismatch)
on the whole block suffices. One may always
take this option, including on calls without
Exit. A first use means first on the quiet
path in the specialized callback. Reduce
repeats even through g.

For the other aligned calls test every
simultaneous before case that stays in one
child. Use the quiet choices, early paths ρ
and shifted stops from [the same setup](first_child.md#what-a-list-of-visits-gives).
At a Path use just the shifts on ρ. Form

* A, the classes with an actual saved shift
  departing from ρ, and
* Bₛ, the classes where the branching slot s
  is first needed under g in the quiet test
  for at least one member.

Each member of A permits a non-Path aligned
success. It could visit a side branch before
g and still return to the first arm.
These sets concern the same occurrence with
the same remaining classes. They need not
be equal for two calls of y.

### A graph criterion

Put an arrow `a → b′` whenever a is in A and
b′ belongs to any Bₛ in that case. Take the
union over cases and globals. Loops count as
cycles. If the resulting finite graph is
acyclic, the condition for these calls passes.
For instance, with a single branching slot f,
any class in A uses f on ρ. So that class
is not in B_f. When all edges have the same
possible source, there can be no cycle. This
proves that the example class in the introduction
passes. Its Exit condition follows from option
3 there.

### More generally

Assign the classes levels `1,…,q`, allowing ties,
where q is the initial request count. At one
of the above steps put

```text
j = max ({0} ∪ {level(a) | a in A}).
```

Require the [replay check](paid_path.md#replay)
with the following change. Include in P only
the **mandatory** slots and any others we
choose. A branching slot s is mandatory if
some b′ in Bₛ has level at most j. There is
no other requirement to include branching
slots in P. Keep the minimum lengths k₀ and
the check on every saved list through at
least k₀, including any permissible extensions.
As before, require no departure at a required
pair up to and including each minimum length.
At `P = ∅` take `k₀ = 0`. Every check then
passes because the cut is at the root.

The graph criterion uses levels strictly
increasing along arrows. No slot is then
mandatory. Conversely taking all levels equal
and including every branching slot permits
the earlier sufficient test. Finiteness follows
from the same enumeration of supplied values,
reduced trees, stops and choices as in that
test. We prove the more general result.

## 2. A uniform query on early readings

A **written** local is an original variable
with promised entries, dominated by the actual
implementation in the new syntax. On an
ordinary inside row each entry is a projection,
D (constant b), or H (constant p). Reserved
rows in this interval come from shifts of
one of its continuing before classes. We will
ask for terms giving the indicated projections
on all ordinary rows and on some dark quiet
assignments. All occurrences of earlier written
variables in these terms use replacements
fixed independently of which row is under test.

Suppose an original written callback M has
been given one such replacement for each
older variable. Leave the globals and its
own formal slots free. Call the result M′.
On a row where each older variable with a
promised projection has the very same projection
in M′, the actual promised tree c is a pruning
of the tree of M′. At before use the erasure.
Indeed normalize M with all those first-order
variables still free. A constant cuts off a
branch, whereas a projection follows the same
branch in both trees. This description survives
reducing repeated slot tests. The tree of M′
can have either b or p leaves inside.

Fix a formal slot s. We seek a single expression
selecting its direction on all the following
rows, using Y (the current dark y), M′ and b.

1. Before on a dark quiet assignment where s
   occurs on ρ and all first visits to a
   child on this path agree with ρ.
2. Inside where the position of s and the
   required child occur on the path following
   first visited children, with this child
   **actually visited** on c. A visit means
   an occurrence in the [word of position
   tags](first_child.md#2-visits-and-the-first-child-at-each-position).

In both cases the positions followed up to and
including the specified child of s are the
successive first children in the tree of M′
as well. Visits in c are a prefix up to its
first used cut, retaining that position even
if it becomes a leaf. In (1) the whole path
to the erased g remains present in M′, as all
the older choices along it projected. M′ is
dark there. Other branches can only have been
extended at b.

### Walking to the slot, without knowing its address

Take fresh holes `z₁,…,zₙ` for the arms of s.
Make a finite expression W(π) for each possible
sequence π of distinct formal slots with their
directions. Start at the empty π. Each step
is an expression in the ordinary term language.

* Give the slots of π their projections. Give
  every unused slot r a constant at a separate
  expression Hᵣ. Apply M′ to this vector. This
  defines W(π). With no unused slot we can
  just use b.
* For Hᵣ use the [position probe](first_child.md#marking-one-position-with-the-callback-still-free)
  `Pᵣ(F,M′,v)`. Give F the projections of π
  and D elsewhere. If r is s, the v's are the
  holes z. Otherwise put
  `vᵢ = W(π followed by r at i)`.

In the probe use fresh binders, keeping the
holes and the recursive expressions out of
scope of those binders except as arguments
inserted without capture. The recursion has
at most m steps for m slots. In particular
there is no term inspecting a supplied tree.

Along any required path the first application
selects the next slot's Hᵣ. The probe marks
its children at **this address alone**. To
recall why, along π the probe runs fresh
projections agreeing with F. On a first
disagreement it gives the whole original
M′ on the fresh slots. At r it makes the
fresh r select among the v's. Thus an
occurrence of r outside the chosen position
is unchanged. The position proof applies
in both cases because the indicated child
was actually visited first there. Extending
unvisited cuts cannot change its first
visit. Therefore at s it selects exactly
the required hole. All other preceding choices
continue along the specified path. This proves
the uniform claim. A slot first needed under
g is deliberately outside it.

With just one branching f, all earlier slots
on these paths are unary. In that case the
following simpler term suffices for f, since
there cannot be an earlier branching position.

```text
y (λf r. M′ (constant at f z₁ … zₙ) r) .
```

Here r is the whole list of unary slots.
In (2) this selects the first arm visited
at f. In (1) it selects the arm of ρ.

## 3. A shorter list, calculated by evaluating a term

Use exactly the intervals, ordinary groups,
reserved groups and records of [the previous
proof](paid_path.md#3-what-to-remember), with
the current choices of P. Grouping uses the
promises, with at most one direction at each
written variable in a group. The following
invariant replaces the single designation there.

For each level r ≥ 1 and each earlier written
variable x there is one term Dᵣ(x) of its type.
It uses the globals, b and only these physical
blocks.

* All full blocks before this interval and
  the raw block at its start, if present.
* The first block O of each record so far
  in the interval, called a reference.
* Other saved blocks of **strictly smaller
  level than r** in this interval. The level
  of a saved block is the j of its step.

This term must give the exact projection of
x whenever one is promised on **any ordinary
member** or on the **quiet assignment of a
class of level at most r**. On the latter use
the erased globals. There is no demand on
a constant entry. During the interval no
requirement for these terms is made on
reserved inside rows. At a change of interval
we will give fresh designations.

At the present step let Mᵣ be M with these
substitutions. As usual use I for an older
unary and b for an older ground variable.
These terms can be very large. We only use
their existence and their behavior with the
indicated physical variables assigned.

### A finite table for each group

For an ordinary group take C₀ from [the
common projection choice](paid_path.md#two-substitutions),
following each older projection present in
the group and putting b for missing ones.
The first-child path γ has successive positions
`w₀,…,wₐ`. For each length k use the list
V(k) of stops through the first visit to `wₖ`
and its endpoint test. The stop at a slot
projects along its address, gives H at that slot,
and D at unused slots. Departures in V(k)
refer to *stops* projecting differently from
γ. A required pair is a slot, departing arm
and intended arm also occurring in a saved
shift leaving a before path ρ for the first
time.

If j = 0, no required pair exists. Take full
length a in the group. Otherwise use just Mⱼ.
On each assignment of the allowed physical
blocks define

```text
d = greatest k ≤ a such that Mⱼ on α gives p
    at every stop α of V(k) departing at a required pair.
```

In this test supply the globals at the group's
dark input. Use the underlying lists before
strengthening them. Stops accumulate with k.
There is at least length k₀ because no required
departure has yet occurred. Put the entire
**table of d** in the key of the record.
At first placement on a row use the saved
list V(d) with any chosen extensions.

This d reaches every `wₖ` actually visited by
c on γ. Indeed each earlier stop in question
is at a slot visited on c strictly before that
visit to `wₖ`. All older entries on its path
project, including in the arm off γ. Therefore
Mⱼ on that stop hits by the invariant. This
proves the assertion even when c cuts to p
at `wₖ`. At a repeat of the key the assigned
earlier variables are unchanged, so the earlier
saved choice again has the right d. For precision
one can include the ordered names of the
arguments of the table with it, or the subset
of numbered blocks so far available for that
level. No key contains an unbounded syntax
tree or the names of old unary variables.

### Using the saved lists

Use the [two calls and replay](paid_path.md#4-two-kinds-of-reuse),
substituting Mⱼ for M* in the saved reply at
a required pair. For j = 0 this reply is
never used. The key can change without a
change of reference. We spell out the facts
needed from the comparison.

* At a first placement, for a saved departure
  against the first direction on an ordinary
  member, Mⱼ hits if the pair is required by
  construction of d. For a saved shift leaving
  ρ in a before class, that class belongs to
  A. It has level at most j. Thus Mⱼ sees all
  the older projections on the path to its
  actually visited stop and hits there too.
* An earlier fresh departure from γ or ρ takes
  the actual fresh positive. An ordinary saved
  departure at w uses the fresh list cut at
  the first visit to the first child of w if
  it is visited. The only added endpoint follows
  γ, so it causes no spurious earlier departure.
  If the saved vector is just the endpoint at
  d, no actual projection can need passage
  farther on that path. Such a projection would
  witness the visit to the next child, already
  covered by d. Replies to existing rows with
  no before obligation can use the inside
  solution of the current parent.
* At a repeat the old reference O may have
  saved a different length. Replaying it only
  on P is safe by the check from k₀ on. A hit
  or disagreement ends an existing inside
  reading. On new shifts the earlier O has
  the shifted quiet assignment. The [quiet
  and reserved calculation](paid_path.md#5-quiet-and-reserved-rows)
  is unchanged. It does not use the direction
  terms Dᵣ on reserved inside rows.

Consequently the only new ordinary projections
promised are on the common γ, at edges whose
child was actually visited on c. This last
qualification follows for actual positives
from their visited stops and endpoint. For
the shortened fresh list it follows from
the visit justifying its new endpoint. All
preceding first children were visited. Within
a reserved group the projections agree with
the quiet δ.

Moreover on **every** promised projection of
a new slot its physical F from the current key
gives that exact projection. We only promise
transmitted agreements. At a replayed slot
O has the same projection, since a disagreement
there would have led to a hit instead. These
facts also hold for the initial use with O = F.

## 4. Closing the induction and the count

Fix a new branching slot s and a level r.
Define Dᵣ(s) by these rules.

1. If s is in P, use its reference slot Oₛ.
2. Otherwise if j < r, use its slot Fₛ in
   the block for this key.
3. In the remaining case j ≥ r, use the
   expression of section 2 with M′ = Mᵣ.

In the third rule, s cannot be first needed
under g in a class of level at most r. This
would have made it mandatory. Hence every
required projection at this level is covered
by that section. On ordinary rows this uses
the visit assertion at the end of section 3.
The term only uses earlier Dᵣ's and the globals.
In particular it does not use the new F.
The other rules meet both the projection and
variable requirements directly.

Keep old terms until a change of interval.
A new unary takes I and an unprojected ground
slot takes b. A fixed restart slot uses its
fixed projection. On a raw step use the slot
itself. When restarting an interval, every
earlier branching variable can now use its
**own** physical Fₛ or raw or fixed choice
on all projecting rows, including former
reserved ones. This uses the agreement with
F established separately from the induction
for Dᵣ. A before projection stays that
projection on shifting. Thus no new row
lacks an initial designation. This proves
the invariant from the empty context.

### An explicit recursion

Use L bounding changes of interval, B bounding
assignments to one full block, c_L bounding
ordinary groups, m bounding block length and
N bounding records, from [the earlier count](paid_path.md#6-counting-the-blocks).
Include all choices of levels and replay data
in this finite overestimate of N, **not**
the tables of d. Use B,m,N at least one.
Number references by record in the current
interval. Number other placements separately
in order within their level. The choices
of entries for each block come from a fixed
finite set. One may take B large enough to
include the union of all the assignment
alphabets, with unused entries for blocks
of another type.

Suppose p bounds all full blocks on entry,
including earlier intervals. Put

```text
K₀ = N
Hᵣ = p + N + sum of Kᵢ for 0 ≤ i < r
Kᵣ = N · 2^(Hᵣ) · (m+1)^(c_L · B^(Hᵣ))         for r = 1,…,q .
```

K₀ suffices since no table is needed at zero.
At level r, Hᵣ bounds the available numbered
blocks for the table. Its domain can be padded
out to all assignments at that bound, even when
some numbers are not yet used. Fix the types
of slots from their records or include the
disjoint type tags in B. The subset factor
allows recording which numbers are used.
There are at most m+1 possible lengths in
each group. Thus Kᵣ bounds the placements at
level r. The estimate holds irrespective of
the time order of the levels on a path.

Start at p = 0. Iterate

```text
p ← p + 1 + sum of Kᵢ for 0 ≤ i ≤ q
```

L+1 times, recomputing K with the current p.
The extra one pays for the next raw step where
one occurs. This gives a computable full-block
budget. As in the earlier proof, apply
[bounded promotion](promote.md#6-termination-and-scope)
with [inside synthesis](cuts.md#2-a-finite-obstruction)
for the replies. The unbounded Dᵣ terms used
to prove existence do not enter the decision
syntax. They witness only the finite positive
inside tests on those bounded blocks and the
older unary parameters. The latter are handled
by the [word procedure](colours.md#6-the-finite-calculation).
This uses the project's [application of
Padovani's projection result](../../../research/observations.md#projection-targets-at-every-order).

After rejection use zero. On acceptance obtain
a witness, expand it, undo padding and apply
the spare convention. For a its long ground-head
height and M ≥ 1 bounding all child tests
from one original row, take `q M^a` in the
[single-source rules](tokens.md). Take maxima
over finite preparation choices and sums for
lists held together. This gives a computable
sufficient return bound for the passing lists.

## 5. Opposite orders and a cycle

Use the [six-request table](paid_path.md#7-two-possible-lengths).
Keep the body and all rows except W. With the same
arities and L,R the binary projections, replace W
by

```text
d k = g k                     z a = a L I
y c = c D (K (c R I D D)) D D
m x u t f r s v = r (f b t) .
```

This still works. After d the N and W rows
are both inside. They read r on opposite
sides of f. At T a saved shift needs a
change at f from L to R. On the N group
the common tree is `f (r b) (s b)` and on
W it is `r (f b b)`. These trees are at the
same record in the double z example. The
T,A,B before classes there still require
a change below g at T and opposing first
uses of f under g on A and B.

**Why the preceding test fails here.** If
replaying f but not r, at W every safe
entry must have f nonmissing. The callback
`f p p` passes all those entries and misses
on W. If replaying both, at N a safe extension
on V(1) with f at L must have r nonmissing.
All safe extensions of that list pass on
`f (r p) b`, which misses on N. V(2) already
uses the required departure at the other arm
and cannot be the free minimum. These are
[the two failures](paid_path.md#8-checks-and-a-limit)
with W using the other direction. There is
no sufficient permitted replay on this record
with f mandatory.

**Checking all steps of this example.** At
z all supplies use at most one direction
per input. At y only T can have a Late
success. On every other input a return
through another arm under g would have
to use a slot ignoring its own argument,
with no access to the new x. However N
can reach g by L, R, L before that g.
For example take `f (r (g I)) (s b)`.
The resulting aligned Exit contributes
a departure too. So the previous argument
for giving level 1 solely to T was
insufficient.

Use instead the [test with a separate support
per reply](reply_inputs.md#2-which-earlier-choices-to-recover).
There is no pair to pay for at z. Thus a
dependency from a z record cannot be in a
cycle. For y, only T and N can contribute
to the two lists for a reply. At A,B,W
at most one direction occurs. At E a change
can only jump from L to a final R, with
no access to the earlier argument. This
cannot give a departure followed by a
return to the first arm. In an aligned
before success there is therefore no
departure there. In an ordinary group no
such departure occurs by the last first
visit on the first arm. This is the
[terminal-call argument](reply_inputs.md#4-one-branch-a-cycle-removed-and-a-cycle-left).

At T and N every successful probe
`y (λf r s v.U (f l h))` on a unary prefix
U selects l. Only the empty U succeeds.
At N a first r invokes another call with
r missed. At T a first s invokes one
with s missed. Every other first unary
misses. So the empty probe recovers all
the required projections at any earlier
y record, by the [first-arm argument](reply_inputs.md#4-one-branch-a-cycle-removed-and-a-cycle-left).
This removes every possible y to y
dependency. The previous-arm split covers
a different first arm on these supplies.
This proves the bound by the finer test.

On the displayed call alone the small
expression of section 2 selects L on N,T
and R on W,E. It still does so when the
argument x of m is any projection or D.
At A,B it returns b on the erasures.
Their first f is under g. The local
calculation does not test other possible
records.

### Why a cycle is possible

Take two inputs T₀,T₁ with the y of T. Retain
B,N,W with their y supplies, using the new W.
Let d be as above on N,W and `d k = k b` on
T₀,T₁,B. Use two globals m₀,m₁ with arguments
`t f r s v`, giving the following bodies at mᵢ.

| Input | Body |
|---|---|
| Tᵢ | `f (g s) (r b)` |
| other T | `g (λw.f w b)` |
| B | `g (λw.f b w)` |
| N | `f (r t) (s b)` |
| W | `r (f b t)` |

The erased inputs T₀,T₁ differ since the first
body erases to an f head and the second to b.
Each expression `d (λt.y (mᵢ t))` works on
the whole list. One case gives a graph edge
from T₀ to T₁, the other its reverse. In each
case two late directions conflict. In at
least one case f would be mandatory under
any ordering. The N,W conflict of the replay
test is still present in both. This shows
failure of the finite condition, with no
implication of failure of the actual matching
problem. A possible next improvement is to
check when such a cycle needs **any** older
projection in the off-path argument.

## 6. Checks

Run `python3 -B choice_order.py`. The [script](choice_order.py)
checks the six rows twice, including the two
products, 18 answers on open holes and ten
rows with two products for the cyclic example.
It compares the graph calculation against all
orders with ties on the 64 loopless three-class
graphs. The input to this graph comparison
is a set of arrows. The extraction of the
arrows for the examples is by the proof above.

For two branching slots and one unary, 36,812
successful single prunings of reduced inside
trees give 60,032 preserved edges. There are
31 typed checks of the walk with its holes
free, including two positions at the same
slot. A late-only control returns b. On
680,560 pairs of completions of a cut tree
the computed length always covers the actual
path. It is shorter than the whole first-child
path on 23,770 of them. The length checks take
every off-path stop as required. These checks
use five fixed supplies from [the earlier
examples](first_child.md#8-checks-and-scope),
with repetitions of prunings and completions.
They test local statements of the proof.
They do not implement the general search.
