# How far to save a path at J

**Ordinary proof for review on [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).**
Here is a computable sufficient bound on simultaneous
local returns at order five, under two finite tests.
There can be arbitrarily many requests, branching
slots and changes of direction in a callback.

We drop the [requirement to tell the inputs with
competing children apart](first_child.md#1-exact-test-and-theorem).
In its place we check where the earlier choices
might first matter. The [six-request example](#7-two-possible-lengths)
has two inputs that cannot be distinguished by
**any** query on the globals. They need different
answers at a change of direction. The new rule
sometimes stops the saved path early on just
one of these inputs.

A simple instance of the tests is the following.

* Each global binding a branching slot takes
  one callback with one such slot f, of any
  arity, and arbitrarily many unary slots.
* At each erased input its supply gives f only
  literal projections, **or** gives it constants
  and at most one direction. In the second
  case the direction can depend on the input.
* Pick a set V of unary slots per global. At
  the inputs of the second kind every invocation
  uses constant misses outside V. At the inputs
  of the first kind it uses constant misses on V.

The last item can be weakened substantially. For
example V slots can occur at the first kind of
input too if the replay test below passes. With
V empty we may allow any unaries on the first
kind. Directions of the **first** reading need
not be constant even for a single input.

The argument combines [first visits](first_child.md),
[the use of an earlier arm](previous_arm.md) and
[replaying tests in their own order](simultaneous.md).
The new point is that a **later part of a path**
can need a different saved block for each set
of earlier choices. We only have to remember one
reference block per record to describe those
choices. This avoids a circular count.

**Correction to the treatment of Exit.** A
departure and a different **first** arm are
distinct tests. [A typed example](choice_words.md#6-reproduction-and-scope)
shows the difference. Section 2 now uses the
first-child test and section 5 includes visits
before g that return to the chosen arm. No Lean
verification or unrestricted bound is claimed.

## 1. Notation and earlier steps

Use the [prepared lists](rows.md#3-removing-nesting-from-the-input),
one atom o of order one, `ord(A → B) = max(1+ord(A),ord(B))`,
αβη equality, long forms and simultaneous substitution
avoiding capture. Put

```text
S = o → o          g : S → o             I = λx:o.x
J = λg.g I         Bₙ = oⁿ → o
C = Bₙ₁ → … → Bₙₘ → o                    y : C → o .
```

A power denotes ground arguments. A slot branches
if n ≥ 2. At a branching call C has order three,
y and J order four. Abstracting over y gives
order five. Use the [spare and pure conventions](uniform.md#1-scope-and-the-spare).
The ground body has globals and a spare b. It
cannot name g or the pin p. Turn any initial
inside request into a before request by replacing
p in its data by `g I`. Let q count the resulting
requests. The goal is `g I`. Erasing g to `λv.b`
gives an input t, over b. At a shift to t the
goal is p. Retain t inside, with the older
assignments unchanged. Use the [order by
preservation of successes](rows.md#1-terms-and-levels),
including the shift at the before level.

Use one callback at globals binding branching
slots. Turn a ground slot there into a unary by
sending constants and applying at b. Other globals
can take several callbacks. The tests apply to
this representation, or after [packing](uniform.md).
Fix the dark supply Y of y at each t. An invocation
means an occurrence of the formal callback in
the long form of Y, even in an argument of another.
Take all arities positive at these calls.

Recall the [first-child setup](first_child.md#2-visits-and-the-first-child-at-each-position).

* Take one class per identical erased tuple.
  In a continuing call the argument M contributes
  the g, with y dark. Otherwise at least one class
  is lost. Use one common quiet vector δ per
  continuing class. Keep its required projections
  up to the g on path ρ and under g to the bound
  x, including the requirements of all members.
  Give D (constant b) elsewhere. Shifts come from
  the visits to slots outside g in the callback,
  including visits made under g in the result.
  Take their union in the class.
* Leave the callback slots free in a specialization,
  giving a first-order tree. Reduce repeated
  slots on a path by taking the earlier choice.
  This is valid even across g. A constant would
  have stopped on first use. Write Bρ(z) for
  just that path to z with b on all other branches.
  At **Exit** we have `Y(Bρ(p)) = b`. Otherwise
  `Y(Bρ(z)) = z` for a fresh z. In the latter
  case use just the stops on ρ as shifts if
  the single path through g and down to x already
  works (Path). In all other cases use the actual
  visited stops.
* A stop at a slot projects down its address,
  puts H (constant p) there and D elsewhere.
  The endpoint of a path projects through
  that path and misses elsewhere. To follow
  visits inside, tag every position of a tree,
  including each leaf, with a different unary
  enclosing it. Applying Y gives a word on the
  tags ending at b or p. A position is visited
  when its tag occurs. Cutting to p at a visited
  position gives a successful callback. Use the
  stops at all visited slot positions **before
  the first visit there** and the endpoint test
  at that cut. This list suffices under Y by
  cutting unvisited parts to b. For an actual
  inside success one can instead use all
  visited stops and its terminal p test.

A supply constantly b needs no continuing tests.
Otherwise it starts at its argument and visits
the root. All before and inside choices here
are finite, by [enumerating the paths](first_exit.md#2-the-path-test)
and [computing the finite tables](rows.md#2-computing-the-finite-data).
Keep the same representatives throughout.

## 2. Two finite tests

### Exits

At each continuing class read the visits in
the erased callback through the leaf of ρ.
Call it aligned if, at every position of ρ,
the first child visited there is on ρ.
This holds whenever there is no Exit, by
[the first-child comparison](choice_words.md#2-a-comparison-at-one-application).
A failure of alignment implies Exit. The
converse fails. Where the first visits do
align, the shifts can still depart because
Y may use other children before reaching g.

At a continuing tuple with any failure of
alignment use one of these options. Require
at least one on each such tuple. These tests
use the original Path and Exit definitions.

1. All first uses under g of any one branching
   slot agree in direction. Apply [restart](retry.md#3-restarting-on-a-mismatch)
   on all of them. An early mismatch can
   restart. Each resulting argument now has only
   unary or ground interfaces, or literal choices.
2. All members are Path or Exit with at least
   two labels in [the outer split](first_exit.md#4-a-double-call-with-an-outer-reply).
   Use that split. Alternatively use
   [separation on the exceptional inputs](first_child.md#3-separating-classes-when-the-head-path-fails)
   when its query exists and there are at least
   two classes.
3. There is only one branching slot f. At every
   dark input for this y its arguments are all
   literal projections, or each is a fixed
   projection for that input or ignores all its
   ground binders. Use [the earlier arm split](previous_arm.md#3-a-previous-arm).
   This option only uses the first supply
   condition there. Briefly, on a new pattern
   of early directions (blank if none) keep
   the full raw block. At a repeat, the stored
   f projects on the inputs with literal
   projections. This decides whether to give
   the fresh or saved answer on a mismatch.
   There is no mismatch at a one-direction
   input. The [split calculation](previous_arm.md#4-splitting-with-o)
   uses actual inside positives. Its labels are
   main and one side per early direction
   different from the first arm. At least
   one label is a side by failure of
   alignment, since f is the only branching
   slot. If all labels are the same side,
   option 1 applies.

If only one class remains, restart always suffices.
In option 3 retain the key up to the next loss of
a class, even across other raw placements. This
raw step restarts the count in section 6. It
is separate from the reference block below.

### The path to be saved

At an aligned call fix the before data. For
each ordinary inside group we will have a common
tree C₀ over the formal slots with leaves b.
Members may cut subtrees to b or p. The actual
choice of this tree is described in section 3.
For the test we may use **all** such reduced
trees at each t, even if `Y C₀` misses.

On C₀ start at the root. Go to the first child
visited in the whole word at this position, then
do so at that child, and so on until there is
none. Let γ have edges 1 through a, with positions
`w₀,…,wₐ`. The root is `w₀`. The positions can
end at a slot. Let V(k) be the sufficient inside
list from cutting at the first visit to `wₖ`,
for `0 ≤ k ≤ a`. This includes the endpoint test,
with D at the cut if it is a slot. In particular
V(0) contains the all-miss vector.

A stop not on γ first departs from γ at some
slot s in direction i instead of h. Its **pair**
will mean (s,i,h), with i and h different.
Call a pair required if some saved before shift
first departs from ρ at s in direction i instead
of h. A departure requires a visit strictly
beyond that slot. Thus not every alternative
direction is counted.

### Replay

Choose a set P of slots including all branching
slots, and a number k₀ for each ordinary tree.
Use the same P throughout the record, across
all before and ordinary data in it. Require that

1. V(k₀) has **no stop departing at a required pair**.
2. The following old entries suffice for replay.
   On each ordinary tree and every k from k₀ to a,
   use the saved list V(k). On an active class
   use the saved shifts, the quiet δ shifted
   inside and the list V⁺ of visits in the
   erasure through the leaf of ρ, cut there
   to p. These are stops already among the
   shifts, plus the endpoint of ρ. For Path
   just use the stops and endpoint of ρ.
   On ordinary entries check along γ. On active
   entries check along ρ. At successive edges
   whose slots belong to P, in their path order,
   the old slot must project to the indicated
   arm, until it hits or projects to a different
   arm. Either ends the check successfully.
   A miss before such an end fails. All required
   projections of the quiet δ must also pass on
   a quiet replay, which uses that same δ.

One may strengthen a list for the second test.
Give extra entries at **misses only**, taking
a finite family of such extensions of list
members. Require that the new family still
suffices for Y. For a before test keep the
same quiet δ and check sufficiency with those
shifts. Require the replay check on every new
entry. In these choices remember the underlying
old list member. Do not change δ, including on
a later shift. No strengthening is needed on the
fresh call. In section 4 the comparison can use
the weaker member. Extra entries improve its
inside assignments. This includes the use of a
physical slot in a reply.

For the simple case at the start take P to be
f and V. At a one-direction input there is no
departure. Take k₀ = a. Every edge of γ and of
ρ uses a slot in P, since all other slots always
miss. A reserved endpoint, an ordinary endpoint
at a, any stop and the quiet vector pass the
check. At a literal input only f in P can be
an edge. If f is a path edge take k₀ just through
it. No other arm can have been visited earlier.
Otherwise take k₀ = 0. Extend a missing f to
all its literal projections in each relevant
list. To justify this use the [literal
restriction](previous_arm.md#3-a-previous-arm).
More explicitly, it suffices to compare two
callbacks on inputs with f a projection at
each level. All calls of Y have this form, even
in nested arguments. A test implied at a miss
by the original list demands only these extensions
in the restricted comparison. For a before
application use this argument on the shifted
positives of the callback cut to its visited
parts, with the original quiet test. Equivalently
replace calls with f literal i by calls to a
separate formal argument for i, applying the
sparse move there. Thus the earlier stops can
be covered with f always projecting. In the
V⁺ list use the same restriction. A shifted
δ already projects if f occurs on ρ.

All of this is finite. In particular the replay
test can quantify over all the ordinary trees
simultaneously at each before tuple. Identical
data need only be tested once. A smaller test
can omit groups excluded by the group count in
section 6.

**Theorem.** Passing the Exit and replay tests
gives a computable sufficient return bound. The
checks impose no restriction on the written
solution.

## 3. What to remember

Use [descent with promises](ray.md#4-the-invariant-at-a-cut).
We retain a solution in the original, written
variables. In the new syntax physical variables
implement their promised values or improve them.
Inside rows retain their old assignments on descent.
A projection we promise at a branching variable
will have one additional property.

> For each older written branching variable x
> designate a particular physical variable at
> the same arity, or a fixed projection, denoted
> by D(x). Whenever the promise for x is a
> projection, D(x) is **that very projection** on
> the row. Include quiet assignments and their
> shifts. At hits and misses there is no demand
> on D(x).

This property concerns the chosen test data,
not unspecified improvements after filling in
operations. Use itself for a raw slot, and the
fixed direction for a literal or fixed restart
proxy. At a call of section 4 we will designate
the slot of its **first** block of the record,
even if the current implementation uses a later
one. For a unary put D(x) = I. For a ground slot
put D(x) = b. The notation D(x) for a term is
distinct from the constant miss D.

Within an interval without a class loss or a
new raw placement, use the [ordinary and reserved
groups](first_child.md#4-recovering-the-earlier-choices-at-one-input).
An ordinary group has one dark t and comes only
from descendants of its members on entry. At each
written variable all its projections agree. There
is a reserved group per class including its quiet
assignment in this agreement. New shifts join
that group. Ordinary groups can shrink but do
not acquire new members from other groups.

### Two substitutions

At an ordinary group specialize the globals of
the written callback M at t and normalize with
its written variables and formal slots free.
Replace each older written variable with some
projection in the group by that unique projection,
and all the others by constant b. Reduce repeated
formal slots. This gives C₀. The actual c of a
member is a pruning, since a differing entry at
an old variable always cuts at a constant. Keep
track of which older projections are passed
in producing each edge and node of C₀. This is
done in the normalized tree **before** contracting
the older variables. These paths can be long.

For a *term* shared between all groups and classes
instead use

```text
M* = M with each older x replaced by D(x).
```

Keep the actual globals and formal slots. This
is an expression. It does not distinguish group
numbers or read the syntax of M. Where the older
choices required along a path in C₀ are correct,
M* follows it. In particular, if the last
specified slot has a hit, no conditions after
that slot matter. Repeated formal slots cause
no change, since the earlier directions have
been followed.

### Earlier choices needed to length k

For each ordinary group form sets A(k) as follows.
For each stop of V(k) departing at a **required**
pair, take the part of its path *after* its first
departure, up to the stopped slot. Include all
the older branching choices passed on this part,
including on entering the stopped slot. Record
each as the fact that a designated variable D(x)
has the indicated projection. Literal facts can
be dropped. Take the union over these stops.
Unary projections need no fact.

The sets A(k) increase by inclusion. The lists
increase in their stops, even though their final
endpoints change. We have A(k₀) empty. A fact
is true only at the indicated projection. For
example a physical hit need not make it true.
On an ordinary member let d be the largest k
with A(k) true there. Use V(d) for the saved
block, with the permitted extensions. Thus two
members can have different lengths d.

**Why this is long enough.** If the first visit
to `wₖ` occurs on the actual c, all earlier
visited slot positions used in A(k) are present
in c. Indeed its visits are a prefix of those
on C₀, cut at the first changed constant that
is visited. A cut at a slot removes that slot,
but its position could then only be the *last*
visit, at p. In particular this cannot happen
strictly before the visit to `wₖ`. On reaching
each of the earlier slots all the relevant older
variables projected. Their D(x) give exactly
those choices, so d ≥ k. This also works when
`wₖ` itself is the cut.

**Why M* can answer.** Suppose a saved stop has
a required departure at w. We need its answer
only if the actual c reaches the slot at w on
the common path. Every older variable along
that initial path therefore projected. From the
departing branch up to the stop all the further
choices are given by A(d). Hence M* on this
saved test gives p. The same conclusion on an
actual shift from a quiet before assignment
uses no A(d) at all. To reach its stopped slot
in the erasure of the before callback every
older variable on that path had to project.
This proves the two uses of M* with one term,
even when the actual c misses on the saved stop.

These facts concern the current call. The number
d is computed using only designations for
**earlier written variables**. There is no use
of a new fact to justify its own creation.

## 4. Two kinds of reuse

A record contains the head, the before data,
and for each numbered ordinary group its dark
input and C₀, or absence. Include the finite
choices of section 2. The older paths erased
in producing C₀ and the sets A(k) do **not**
enter the record. A key adds all the A(k)
per group. Work within one interval.

* For the first use of a key place a full block F.
  At another use of the key use that same block.
  Earlier physical facts keep their values on
  descent. On a later ordinary member the saved
  entries are therefore still from V(d) with the
  correct d for this key.
* For the first use of a record call its placed
  F the reference O. At **all** other uses of
  the record replay O as below. This includes
  the first use of another key with that record.
  With a change of key O could have paid for a
  shorter or longer path. Its length was at
  least k₀. This is all we need of it.

Take E to be a common inside solution for the
existing rows of the current parent. The written
parent with its implementations witnesses this.
In particular E has no requirement on a **new**
shift from before. Use

```text
first use of key       y (λF. y (λf. main X))
later use                     y (λf. main X) .
```

Here X is a vector. For slot s of arity n put

```text
Xₛ(z₁,…,zₙ) = fₛ a … a
a           = Fₛ (v₁ z₁) … (vₙ zₙ)
vᵢ z        = fₛ Gᵢ₁ … (Rₛᵢ z) … Gᵢₙ                at i
Rₛᵢ z       = Oₛ E … z … E                          at i .
```

Take Rₛᵢ to be I at the first use of a record
and at slots outside P. A unary replay is
just `Oₛ z`. Thus a fresh constant wins, then
a saved constant. Different projections use a
reply. Agreement passes through the replay if
present. Only unary interfaces are needed from
the fresh block. The previous O and the current
F are physical slots in scope.

For a disagreement, with saved i and fresh l,
use the [single-position probe](first_child.md#marking-one-position-with-the-callback-still-free)
on the actual M, that is, with its older
implementations and with F for the earlier
address. In formulas

```text
Gᵢₗ = Pₛ(F,M,z)
zᵢ  = M f
zⱼ  = M* F    if j ≠ i, the key is new and (s,i,j) is required
      E       otherwise, for j ≠ i .
```

Recall that the probe changes just the children
of the position in M reached with F at slot s.
It reverts to the whole unmodified callback
on an earlier disagreement in its own trial.
It selects the first visited child there, or
returns p if none is visited on an inside
success. Along ρ with the before globals
erased it selects the prescribed direction.
These uses with the older **promised** entries
suffice by monotonicity on implementing them.
The displays for G and E specify witnesses
to inside synthesis. They need not be stored
as large subterms in this form.

### Existing ordinary rows

Start with the [comparison at the first different
choice](first_child.md#existing-rows-in-an-ordinary-group).
We give details because the length has changed.
Let α be the saved member from V(d) and c the
actual callback, initially ignoring any extra
assigned slots in α. Use the following sufficient
fresh lists.

* If α stops on γ or is the endpoint, use all
  actual visited tests of c. No such test can
  continue by a projection at `w_d` on the path
  through that position. Otherwise some child
  there was visited. Its first visited child
  in C₀ would also have been visited on c,
  contradicting either termination of γ or
  the length assertion of section 3.
* If α departs at w against the first direction
  h, use the visits of c through its first
  visit to that child of w and cut there to p.
  If that child is unvisited take the actual
  list of c. At w any fresh projection after
  following the path has direction h. No
  earlier fresh disagreement comes from the
  possibly added endpoint. It lies on γ.

Common directions pass, subject to the replay.
A fresh H wins. If a saved stop on the path
is reached the fresh test either hits or projects
there, unless c already gave p. A fresh departure
while F still takes the first child gets `M f`,
a hit on its actual test, or the probe already
returns p. At a saved departure against fresh h
we get p from the probe, from E, or from `M* F`
by section 3. A saved departure is never needed
past a cut at p on the way to it. At a repeat
of a key no new saved shift needs an answer
and E suffices in all these last cases.

Now include the extra replays. The only common
projections passed were successive directions
of γ. In order, the replays on them are exactly
an initial segment of the checks on the old
O in section 2. Its first hit or disagreement
ends with p since E hits on this existing row.
Until then every replay passes. Promise just
the transmitted directions followed by H at
a winning slot, or through to p in c, with D
elsewhere. The written M meets these tests.
In particular a synthetic endpoint in the
fresh list was used only up to the disagreement
at w, before the changed child.

A promised branching projection now has the
same projection in O. On the first record use
this follows from the agreement with F itself.
An extension of the underlying list member
did not change that projection. On later uses
it follows from the replay, **even for a new
key**. This establishes the designation property
for ordinary descendants and the common direction
property follows from γ.

## 5. Quiet and reserved rows

At placement take the saved δ and the sufficient
shifts of section 1, with any allowed extensions.
At repeat of a key the saved quiet assignment
has the same δ. For an earlier O the quiet values
also agree. Use the fresh quiet δ. All required
projections pass, including those needed only
under g. Earlier replays there transmit. These
comparisons hold on shifting the old quiet
values too. We are working with y dark during
this calculation.

With F quiet use the actual fresh shifts
(just those on ρ at Path). Along ρ the
first stop wins. At a fresh departure the
probe selects the direction on ρ by alignment
and `M f` hits at the actual shift.

At a new placement with F a shifted stop
on ρ take V⁺ as the fresh list. It suffices
by cutting at the visited leaf, or directly
by the path test at Path. Its earlier stops
are actual shifts. Fresh departures still
get `M f`. A fresh endpoint projects through
the outer stop. When F first departs at w
take the fresh list through the first
visit in the erasure to the chosen child
of w, cutting there to p. This is possible
even when the departure itself was under
g in the result. Any earlier fresh departure
gets `M f`. At w a fresh projection must
follow ρ. The probe selects that child
and `M* F` hits by section 3. The pair is
required by definition. There is no use
of E on either type of immediate shift.
On a later use the old O has its shifted
quiet assignment, so no replay on the
passed part of ρ can miss, disagree or stop.

### Existing reserved rows

For a new placement take V⁺ on F. At a
reuse the saved F, and at a replay O, can
also have the old shifted assignments
or δ, according to when this row arose.
It is important that a reserved callback
c need no longer reach p **on** ρ. It
may have reached p in a side arm first.

The visits on such a c stop by the leaf
of ρ in the erasure, with the last position
possibly changed to a leaf earlier. To prove
this, normalize with the older variables
free before specializing. At every position
visited in the erasure up to its terminal
leaf, every older variable needed to reach
that position projected in the quiet
assignment. A miss at such a variable
would already have ended the visits. At
the leaf itself we head into the erased
g, not into a missing older variable.
Equivalently take the group's common
tree as for an ordinary group including
the quiet assignment. The erasure does
not cut that tree at any earlier visited
position and has the same terminal b from
g. Now c is a pruning of this tree. It
must end on a cut to p no later than
that terminal visit, since it is required
to hit. This argument includes changes
off ρ in an aligned Exit.

Use the [ordinary comparison](#existing-ordinary-rows)
with this visit prefix and the entire path
ρ in place of γ. If F follows ρ use the
actual fresh tests. They cannot require
an agreement beyond ρ. At a first fresh
departure `M f` hits or the probe already
hits. When F first departs at w use the
fresh list through the first visit to the
chosen child of w if visited, otherwise
the actual fresh tests. At a disagreement
against that chosen child E suffices since
this is an existing inside row. In both
cases all transmitted projections are
on ρ. At a replay the earlier O passes
the initial checks there, or a hit or
disagreement ends the test at p. These
are exactly the lists checked in section
2. This proves compatibility in the
reserved groups. Thus the designation
argument applies here as well. All new
projections in a reserved group are among
the choices of δ. The before classes use
their common moves. The sparse rule and
restoration of the other supplies by
monotonicity give the required successes.

## 6. Counting the blocks

Write nᵧ for the arity of f in Exit option 3.
Use

```text
P₀ = sum of (1+nᵧ)^q over the globals using option 3
L  = q + (q+1) P₀ .
```

There are at most L changes of interval along a
syntax path, by strict class loss or by placing
a raw block for a new early pattern. A split
has finitely many holes and charges just one
block **per child**, as in the [raw count](previous_arm.md#6-a-computable-bound).
Each recursive body is a proper written argument
body. At a raw step refine the groups by actual
entries of that block. For B at least one bounding
the number of assignments to such a block, take

```text
c₀ = 0                 cᵢ₊₁ = B (cᵢ + 2q) .
```

Use c_L numbers for ordinary groups and at most
q reserved groups. This counts old ordinary
groups, old reserved groups and new shifts.
An old designation remains valid even when
a group is split. A local step sends a request
to its chosen child or ends at a hit. At other
globals ordinary unary and ground interfaces
suffice and introduce no new branching choices.

Let N bound the number of records in section 4
on these group numbers, including absences. Use
m ≥ 1 bounding any block length and n ≥ 1
bounding the slot arities, including at splits.
Per interval at most N distinct reference
blocks are used for designations. All earlier
ones may still be in scope. A fact therefore
has at most H names, where we can use

```text
H = m n (L + (L+1) N) .
```

This includes the raw variables and uses no
count of **nonreference** placements. The sets
A(k) are subsets of this fixed pool of facts.
Hence the total budget of full blocks can be

```text
D₀ = L + (L+1) N 2^(c_L (m+1) H) .
```

The first block of a key includes its reference
if it is also the first of a record. When an
older x is implemented using a later F, future
A(k)'s still use O. Outside the sets A(k)
no old name is added to a key. This proves
finiteness before any search for the solution.

Apply [bounded promotion](promote.md#6-termination-and-scope).
At most D₀ full blocks are treated as additional
globals on a path. Auxiliary inside problems have
fixed globals, those blocks, the current fresh
slots and possibly many old unary names. Use
[inside synthesis](cuts.md#2-a-finite-obstruction)
and its [bounded syntax apart from unary words](colours.md#3-a-finite-list-of-operations-for-the-syntax).
This uses the project's [projection decision
via Padovani](../../../research/observations.md#projection-targets-at-every-order).
The word procedure handles the remaining unaries.
The new diagonal, each v and each replay are
unary uses in that finite syntax. The witnesses
for the auxiliary replies use the original
written argument only to show existence in the
positive tests, never as a recursive prerequisite
of deciding those tests. All operations expand
to terms using only the given data.

On rejection take zero. On acceptance take a
printed witness, expand, undo padding and use
the spare convention. For its long ground-head
height a and a maximum M ≥ 1 of the total child
tests from one row in the original [single-source
moves](tokens.md), use

```text
q M^a .
```

This bounds all rows at any cut of this witness,
including its simultaneous local returns. Take
maxima over finite preparation choices and add
bounds for lists held together. This is a
sufficient bound obtained through decision.

## 7. Two possible lengths

Let `P₂ = o → o → o` with projections L,R.
Write K for unary constant formation and D
for constant b at the needed arity. Use

```text
z : (P₂ → S → o) → o
y : (P₂ → S → S → S → o) → o
d : S → o
m : P₂ → S → o → P₂ → S → S → S → o .
```

The orders are 4,4,3,3. Test the order-five
body `d (λt.z (λx u.y (m x u t)))` after
abstraction over its parameters. These are
six before requests. The formal parameters
in the headings are bound in each entry.

| Input | d k | z a | y c | m x u t f r s v |
|---|---|---|---|---|
| N | `g k` | `a D (K (a R I))` | `c L (K (c R D (K (c L I D D)) D)) D D` | `f (u (r t)) (x b (s b))` |
| T | `k b` | `a L D` | `c L D (λw.c R (K w) D D) D` | `f (g s) (x (r b) b)` |
| A | `k b` | `a L I` | `c L D D D` | `g (λw.f (x w b) b)` |
| B | `k b` | `a R I` | `c R D D D` | `g (λw.f b (x b w))` |
| W | `k b` | `a L I` | `c D D D (K (c L D D I))` | `v (f (g I) b)` |
| E | `k b` | `a L I` | `c L (K (c R I D D)) D D` | `r (f b (g I))` |

The body works. On N, d supplies g and inside
it the pin goes through the second use in z
and the third in y. On T the first call in y
puts the captured w in r of a second call.
This sends it back from the other arm. A,B
need opposite choices first under g. W uses
v before f, E uses r before f. On E the probe
`y (λf r s v.f l h)` gives l and the probe
with `r (f l h)` gives h.

The simple case in the introduction applies
to **all** callback choices. For y take V to
contain just v, treating W as one-direction.
For z take V to contain u, treating all
its supplies as one-direction. A probe at
one fixed prefix need not serve the different
choices on E.

### A required change and an earlier choice

On T the first f chooses L. Keeping only
the arm to g loses w. The saved shift on
the right is `(R,H,D,D)`. It needs an answer
against `(L,D,D,D)`. This makes (f,R,L)
required. On N take the ordinary common tree

```text
C₀ = f (r b) (s b) .
```

Along γ take f left then r through its one
child. The word of positions is

```text
ε, 1, ε, 2, ε, 1, 11 .
```

V(1) needs just the f stop and the left endpoint.
V(2) also asks for a stop on r and one on s,
with its endpoint at 11 instead of 1. The
stop on s is `(R,D,H,D)`. A(1) is empty.
A(2) requires that the reference at the
earlier x be R.

In fact, the ordinary group at N can have
`x=R,u=I,t=p` giving `f (r p) (s b)` and
`x=D,u=H,t=p` giving `f p b`. The latter misses
on the right stop. It can arise in two ways
at a double z.

* When the saved x is R but the fresh one is
  D, the prior fact holds. Take V(2). The
  saved reply on this stop uses `m R I b` and
  is p. The same term on T with the reference
  L and its saved r hit is also p.
* When the saved x is D the fact fails. The
  reply `m D I b` at N now misses on that
  stop. Take V(1) instead. It suffices without
  the stop. At another placement of this record
  a different fact may pay for V(2). Replaying
  the first f is safe, since it either hits
  or takes the first direction at V(1).
  Reusing the full short block against the
  longer endpoint would miss at r.

N and T enter the exceptional set of
[first_child.md](first_child.md#1-exact-test-and-theorem).
They cannot be separated on the erased globals.
Relate ground names if they agree or one is b.
At arrows require preservation on related inputs.
For y the first applications both give L,
with D on opposite unary slots and v missed.
For z one gives D at the binary and the other
D at u. For d the first erases to constant b.
In m the left branches are related because the
second erases to b. The two arguments of x
are related componentwise since b occurs on
opposite sides. Thus the tuples are related,
and induction on terms excludes a query
selecting distinct names. In particular the
early choice at z on N after u and on T with
no prefix cannot be recovered simultaneously
by a query on the erased globals alone.

There is also an impossibility on the shorter
assignment with the saved x **missed**.
Try to impose the long right stop anyway. Take
the pair of inside obligations with saved blocks

```text
N     (R,D,H,D)        T     (R,H,D,D)
```

and fresh `(L,D,D,D)` on both. At N give both
earlier z blocks `(D,H)`, and at T give both
`(L,D)`. The earlier ground t is p and b
respectively. These are the data for a first
use of y with a double z. In the inside
calculation the two right stops cannot be
answered together by **any expression** on
these data and the globals.

Indeed use the ground relation consisting of
pairs with at least one b on the two-element
interpretation with values b,p. Lift it at
arrows by preservation on related arguments.
The same comparison of globals works for this
relation too, with the g in m erased. The
two saved blocks are related since the H
positions differ, each facing D. Identical
projections preserve the relation. The earlier
blocks and t are related as well. Every term
on these variables gives related ground values
by induction, ruling out (p,p). The same holds
if given any additional parameters built from
these. The argument is about imposing these
two stops simultaneously. The actual shorter
list avoids this obstruction.

## 8. Checks and a limit

Run `python3 -B paid_path.py`. The [checker](paid_path.py)
uses the local typed term constructors and
compares long forms, the finite observer and
head reduction on the six rows for the given
body and two terms with extra calls. It checks
all three products at J and the four stated
reply cases. The extra replay term tests the
operation on a repeated y. It is a direct typed
control, not a derivation of a whole transformed
witness tree from the procedure.

For the six y supplies and all 1,476 reduced
inside trees it compares 8,856 words with
typed normalization. It checks 9,106 sufficient
lists and 17,686 replay entries. In 100 cases
the check without extending a missing f would
fail. It compares 260 pairs of current saved
and fresh tests with different earlier entries
at N. Ten use a stop missed by the short
callback and recovered by M*. Fourteen encounter
an earlier disagreement at the replay. These
counts include repetitions. The checks also
include the following failure.

**A single change of order.** Give W the
different supply

```text
y c = c D (K (c L I D D)) D D .
```

Consider its ordinary tree `r (f b b)` and
the N tree in section 7 in the same record,
with T's required pair. The replay set must
contain f. If it omits r then no sufficient
list with safe replay exists on this W tree.
Every safe test would have f nonmissing.
The callback `f p p` passes them all but fails
at the displayed supply.

If replay includes r, V(1) on the N tree
has no sufficient family of permitted safe
extensions. Every such extension passes on
`f (r p) b`, which fails on N. A minimum length
of two is disallowed by the required departure
before 11. Thus the test can fail. This is a
failure on the tested **record**. There is
no assertion that every solution needs this
record. At present the outstanding issue in
this method is how to obtain the earlier
projection when different inputs need to
replay the same slot on opposite sides of a
change of branch.
