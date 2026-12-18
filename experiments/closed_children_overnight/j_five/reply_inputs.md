# Which inputs need the same reply?

**A computable sufficient bound at J, for [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).**
A choice first needed under g can make it hard to
reuse an earlier call. We need its value only on
the inputs asking for the **same reply to a change
of arm**. This removes the [five-input cycle](choice_order.md#why-a-cycle-is-possible).
The new test allows arbitrarily many inputs and
arbitrary orders inside.

One simple case uses a single global that binds a
branching slot f, of any arity. It takes one callback
with f and any number of unary slots. On each erased
input require that the arguments given to f's place
in calls of the callback are

* all literal projections, or
* constants and projections in at most one direction
  for that input.

A constant can depend on the enclosing call, as long
as it ignores its own ground arguments. Here D is
the constant at b, and I is identity.

Allow an exception at any number of inputs. When f
is always literal and **each** unary at the outer
call is I, D or constant at a terminal call with
literal f and only I,D unaries, impose no further
test on that input. There is no capture of the
unary's ground argument at a terminal call.
On the remaining inputs offering **more than
one** literal direction, apply that global to

```text
λf r. U (f z₁ … zₙ)
```

with a word U on the unary slots r. Require the
**same** z whenever it selects one. Compare
different U at a given input. The index may vary
between inputs. The empty word is included. A word
never needs to repeat a slot.

Then there is a computable sufficient bound on
simultaneous local returns. There is no requirement to
distinguish all the inputs. In particular several different
inputs can require a change of arm under g, in
opposite directions and at different times.
Section 4 checks the example and gives a
six-input limit of the more general test.
**Correction.** The records include [aligned
Exits](paid_path.md#exits) as well as Late
successes. The proof uses the first visits
for both. The five-input calculation below
already checks all such records.

These are ordinary arguments for review. No Lean
check or unrestricted decision is claimed.

## 1. Setting

Use the [prepared lists](rows.md#3-removing-nesting-from-the-input)
for one atom o of order one, with
`ord(A → B) = max(1+ord(A),ord(B))`. Use long
forms, αβη equality and simultaneous capture-free
substitution. Write

```text
S = o → o       I = λv:o.v       g : S → o       J = λg.g I
Bₙ = oⁿ → o     C = Bₙ₁ → … → Bₙₘ → o          y : C → o .
```

A power lists ground arguments. Use one callback
C at each global y binding a branching slot
(n ≥ 2). After [padding](diagonal.md#1-conventions-and-the-two-tests)
assume n ≥ 1 in C. We may have many branching
slots. Other globals through order four can
take several callbacks. At such a branching y,
C and g have order three, y and J four.
Abstracting a ground body on the globals gives
order five. As usual one can test this representation
after [packing](uniform.md).

Allow repeated and nested unknowns before preparation.
For each list seek a common ground body in the globals
and spare b. It may not mention g or the pin p.
Use the [open and pure conventions](uniform.md#1-scope-and-the-spare).
Replace p in initial inside data by `g I` to get
q before requests, asking for `g I`. At an inside
shift ask for p and use the dark input t, obtained
by erasing g to `λv.b`. Group identical erased tuples
into one class. Use [positive tests including
shift](rows.md#1-terms-and-levels).

We specify the changes to [the saved path proof](paid_path.md)
and [the order proof](choice_order.md). Recall the
following facts used there.

* A written solution is retained with promised values
  of its older local variables. Inside they are
  projections or D (constant b) or H (constant p).
  Physical implementations dominate the promises.
  Each continuing before class has one quiet vector
  δ of projections and D. Follow the written
  callback down to g by ρ and from there to its
  bound variable. Trim to all required projections
  in the class, reducing repeated tests on a path.
* Keep [the Exit condition](paid_path.md#exits)
  exactly as stated there. Use its splits, raw
  placements or restart, also allowing restart on
  other calls when all first uses under g agree.
  Where a class is lost we can keep a full block
  in each child. In an interval without class loss
  or new raw placement, use ordinary inside groups
  of common dark input with agreeing written
  projections. A separate reserved group for
  each continuing class admits its new shifts.
  The number of groups has the [earlier bound](paid_path.md#6-counting-the-blocks).
* At the remaining calls let Y be the current dark
  y. On each path ρ all first visits to a
  child agree with ρ. There may be departures
  before the final arrival at g. Use as
  saved shifts the
  [visited stops](first_child.md#what-a-list-of-visits-gives),
  taking the union within a class. At Path use
  just the stops of ρ. A stop projects down to
  its position and gives H there, D elsewhere.
* In each ordinary group make a common tree C₀
  of formal slots with leaves b by taking the
  common older projections in the written M and
  b when none exists. Actual callbacks c on
  members are prunings at b or p. Tag the nodes
  including leaves by distinct unaries. Y on
  C₀ gives a word of visits ending in b. Follow
  the first child visited at each position until
  none, giving a path γ of length a. For k from
  0 to a, let V(k) be the stops strictly before
  the first visit to position k on γ, together
  with its endpoint test. The latter projects
  to the position and gives D elsewhere. This
  suffices by cutting to p at that visit.
* A **record** includes the head y, the continuing
  data and shifts, the numbered ordinary groups
  with C₀ and the choices of [replay](paid_path.md#replay).
  Include absences. Replay a set P of slots against
  the first block O of this record. We allow any P
  passing that check from the chosen minimum lengths
  k₀, with no compulsory slot. In particular P empty
  with k₀ zero always works. All record choices are
  finite. Use one choice for each case. One may
  overestimate by all reduced trees on the slots.
  The records do not include past written paths,
  the eventual lengths or their tables.

## 2. Which earlier choices to recover

A stop departing from its path for the first time
at slot s takes arm i instead of h. Call this
a departure at e = (s,i,h). At each record R
consider each such e occurring on a saved shift
off ρ. Form two lists, called its support.

1. Take **only** the before classes with such
   a shift at e.
2. Take **only** the ordinary groups with such
   a stop off γ in V(a).

The lists use the same s, i and h. If list 2
is empty, omit e. If one expression over the
globals, b and a saved block F hits at all
these saved stops on both lists, one may
use it directly and omit e as well. This is
an [inside test](cuts.md#1-a-fixed-finite-family-of-global-tests).
The remaining pairs (R,e) will each have
their own calculation.

### A finite graph on records

Use the same numbering of the ordinary groups
through an interval. Ignore two records as
predecessor and successor if they cannot share
an interval, for instance if the continuing
classes differ. An ordinary group required
later must have existed earlier at the same
dark input. It can lose members but cannot
gain any.

Consider an earlier record R′, a slot x that
branches there and a later pair (R,e). This
includes R′ = R. We may ignore x if it is
replayed at R′. Otherwise form these requests
for a direction of x using the support at R.

* For each before class on list 1 use its
  **quiet** direction at R′ when specified.
* For each group on list 2 use its direction
  along γ **at R′** if the path takes an
  edge at x.

Any of the following suffices to remove this
dependency.

1. No requested before direction was first
   needed under g at R′.
2. One query on the globals with holes for
   the arms of x selects all the requested
   directions at their dark inputs. This
   includes a common literal choice.
3. A query on those inputs partitions them
   into parts, each satisfying 1 or 2 or
   consisting of a single dark input. A
   partition query selects the name of the
   intended part. Thus two roles with the
   same dark input cannot be separated by it.

These queries are [positive hole tests](first_child.md#1-exact-test-and-theorem).
There are only finitely many partitions to try.
In case 3 the single-input alternative is useful
when that input has several ordinary groups.
One can always omit this alternative.

Put an edge R′ → R if a dependency remains for
**any** (R,e) and x. Test for acyclicity.
We may choose the indicated records and their
replay data to get a passing test. Include every
possible continuing case not handled by the
earlier alternatives. Use fixed choices consistently.

**Claim.** If the graph is acyclic, the list has
a computable sufficient return bound. This covers
[the earlier ordering test](choice_order.md#more-generally).
Indeed at R give it the old level j. A dependency
left by rule 1 must concern some class needing
the earlier x first under g. Its level is at most
the current j. Since that x was not replayed at
R′, this class has level strictly above the j
of R′. All new graph edges thus increase the old
level. The levels in the new test need not come
from levels on the before classes.

## 3. Proof

Number the records by levels in strictly increasing
order along the edges. Fix a later pair (R,e)
and let j be the level of R. For **each** earlier
written branching variable x we need a term
Dᵣₑ(x) giving exactly its projection whenever it
projects on the support. On list 1 evaluate on
the dark quiet assignment. On list 2 require
this on all surviving members. There is no
condition at hits and misses. Use only

* globals and b,
* full blocks from before the interval,
* the first blocks O of records in this interval,
* other placed blocks of levels strictly below j.

No old unary variable is needed. Use I for all
older unary choices and b at ground. These are
replacement terms for an existence argument,
not extra parameters of a witness.

### Obtaining the terms

Construct them in the order of the earlier written
variables. The evidence established at a previous
call R′ by the [two-call comparison](paid_path.md#4-two-kinds-of-reuse)
is as follows.

* On every projection the slot of its physical
  block for that key gives that projection.
  This includes the quiet assignments. At a
  replayed slot O does too.
* In an ordinary group a promised projection of
  that slot uses an edge of γ whose child was
  **actually visited on c**. This applies also
  when using a fresh list cut at a different
  visit. Only the common part before the
  disagreement was transmitted.

Thus for x replayed or of lower level we can
take the appropriate physical slot. An incoming
variable uses its own slot from the previous
interval, or its fixed choice. Use a fixed choice
at a restart too. This includes any within a
single-class calculation. For another x the
graph condition supplies a rule of section 2.

For rule 1 use the [walk to the slot](choice_order.md#2-a-uniform-query-on-early-readings)
on the earlier written callback, with each still
earlier variable replaced by its Dᵣₑ term.
On a required ordinary member its c is a pruning
of the resulting tree. A child visited on c
along the first-child path is still the first
child visited there. On a required before class
the path ρ is present in the erasure and at x
the walk selects that direction. Before visits
up to that child are unchanged since all the
older variables used in them projected. The walk
does not require any projection on classes
or groups outside this support. Thus the
smaller induction hypothesis suffices.

Rule 2 gives the expression outright. In rule 3
use the partition query with the corresponding
answers. The single-input case uses [the marked
copy at a fixed input](first_child.md#the-direction-lemma).
For clarity, replace the globals throughout the
earlier callback by that dark tuple. Use the
already constructed designations at this fixed
input, leaving the full blocks from before the
interval free. These fixed-input designations
can be constructed independently all along the
interval. Normalize, then follow the earlier
block heads by applying them to the expressions
for their children. At a formal slot use Y of
the whole tree marked at this syntactic node
to select the first visited child. At the b
leaf of an erased g, mark it instead with x
applied to the holes. This selects the direction
first needed under g by the cited lemma.
For its earlier steps on ρ use the actual
first visits, as for rule 1. The marking at
the final leaf uses the quiet direction and
the unchanged shifts. An
ordinary projection is used only at an actual
visited child, so a cut at an older constant
outside this path does not invalidate the
calculation. The fixed-input expression uses
just the inherited blocks and b. The same
one works for all groups at that input.
This proves the designation claim, provided
we maintain the two facts from the comparison.

### Choosing a length and answering a departure

At R let Mₑ be its written callback with these
substitutions for each earlier local. Include
the actual globals, still as variables. Compute
for each ordinary group a finite table over
the allowed blocks of this level. Supply the
group's dark tuple. Take

```text
d = greatest k ≤ a for which every remaining e
    and every stop α of V(k) departing at e
    satisfy Mₑ α = p .
```

An e omitted by a direct reply has that reply
instead. If its second list was empty no such
stop exists. A pair never required by a saved
shift needs no test. The old minimum k₀ still
works since it had no required departure. Use
all these tables in the key and V(d) on each
member at placement, with any chosen replay
extensions.

If a position k on γ is actually visited on
c, every stop in question before its first
visit was reached at a slot on c. All older
choices on that path projected. The group is
in list 2 for **that** e, so Mₑ has the same
path and the stop gives p. This proves d ≥ k.
At a new placement Mₑ on a saved before shift
departing at e hits too. The class is in
list 1 and every older choice up to its
visited stop projected. The same is true
for the original M on the shift. Thus when
list 2 was empty simply use M, with its
actual implementations, on that saved test.

Here is where these replies go. Use the
[comparison and single-position probe](paid_path.md#4-two-kinds-of-reuse)
with a saved F and fresh f. Fresh constants
win, then saved constants. At a disagreement
of saved i against fresh l, mark the children
at that slot, following F up to it. Give
the i-th child `M f`. At another child h
give the reply on F for (s,i,h) on a new
placement if that triple was required.
Otherwise use a solution of the parent
inside rows. This is one expression, with
one hole per h. The probe selects the
first visited child or hits already.

For an ordinary row, at a saved departure
use the fresh tests through the first visit
to the prescribed child on γ, if visited.
The new endpoint then never passes the
departure. Without such a visit use the
actual fresh tests. If F does not depart,
use the actual fresh tests too. A fresh
departure gets the actual `M f`. A saved
departure against the prescribed direction
gets the reply just proved. An endpoint at
d cannot cause a miss by running short
since d covers the actually visited path.
On a repeated key the same d still applies
to the descendant with unchanged block
assignments. There is no new saved shift
then. On the continuing classes use the
[quiet and reserved calculation](paid_path.md#5-quiet-and-reserved-rows).
Its only need of a new saved reply is on
the indicated shift against the direction
of ρ, already covered by list 1.

All other tests, including the replay against
the first block from k₀ on, are unchanged.
In particular the two comparison facts above
hold at R for use at every later pair. This
is induction over the actual steps, not an
assumption that the solution has bounded
height. No designation needs its own placement.

### Counting

Use B ≥ 1 for the bound on the assignment
alphabet of a block (include type tags),
m ≥ 1 for its maximum slot count, c for the
ordinary group bound and L for the bound on
changes of interval, [as before](paid_path.md#6-counting-the-blocks).
Take N ≥ 1 bounding the number of records
without the d tables. Use levels 1 through N.
If p₀ bounds full blocks already present, put

```text
Hⱼ = p₀ + N + sum of Kᵢ for 1 ≤ i < j
Kⱼ = N · 2^(Hⱼ) · (m+1)^(c · B^(Hⱼ)) .
```

Number the earlier blocks, one reference per
record and the nonreference placements per
level. Use disjoint numbering with padding.
The subset factor permits recording exactly
the numbers available for this table.
One length per group and assignment suffices,
even though its tests can use a different
term per e. Hence Kⱼ bounds placements at j.
Iterate `p₀ ← p₀ + 1 + sum of Kⱼ` from zero
L+1 times. This pays also for the separate
raw steps.

Use [bounded promotion](promote.md#6-termination-and-scope),
[inside synthesis](cuts.md#2-a-finite-obstruction)
and the [word calculation](colours.md#6-the-finite-calculation).
This uses the project's [application of Padovani's
result](../../../research/observations.md#projection-targets-at-every-order).
Mₑ witnesses auxiliary inside tests on bounded
blocks and unary parameters. There is no
unbounded syntax to guess in those tests.
The search prints actual terms and covers
any original success by the preceding proof.
After rejection use zero. On acceptance expand
a witness, undo padding and apply the spare
convention. At long ground-head height a and
a bound m′ ≥ 1 on the child tests of one row
take `q (m′)^a` in the [single-source rules](tokens.md).
Take maxima over the finite preparations and
add the bounds of lists needed simultaneously.
This is a computable sufficient return bound.

## 4. One branch, a cycle removed and a cycle left

Take y as in the introduction, writing r for
the unaries. At an input using at most one
direction, no two different children of f can
be visited. Each is entered by a call supplying
the projection for that child. An argument
ignoring its binders cannot enter one. Hence
such inputs occur on neither list of any
remaining pair, even though they can still
prevent replay. The Exit condition holds by
[option 3](paid_path.md#exits).

The case with no further exception is already
the [single-global common tree result](common_arm.md#one-test-for-all-the-earlier-choices).
Here is why we can allow the extra supplies
in the introduction. At such an input, the
outer call reads a path of the callback. It
may jump into a terminal call from a unary.
That unary ignores its argument, so there
is no way back to the outer path. All other
slots used on either path are literal projections.
This applies to the tagged calculation too.

* A jump before g to a different arm loses g
  when cut to the single path. This is Exit.
  A jump begun under g cannot pass its x,
  since a terminal call has no access to that x.
  If g survives the cut, every slot first used
  under that g on the successful reading must
  have transmitted directly. Hence the single
  path also keeps x. There is no Late case.
* Inside, a departure from γ at f requires
  reaching both arms there. The jump has
  then been made and no visit to a further
  position of γ can follow it. Indeed with
  one branching slot the two paths after f
  have different first arm indices. So by
  the first visit to the end of γ no off-arm
  stop has been used. There is no contribution
  to list 2.

Consequently these inputs too may be dropped
from the direction test. For any input that
can occur on a list,
every request for f at an earlier record is
a successful reading of

```text
P(U) = Y (λf r. U (f z₁ … zₙ)) .
```

Indeed an ordinary edge comes after a unary
prefix U. Replacing the arms by the z's
selects the first child visited. A before
edge on ρ works by the first visit at f,
even if a departure occurs later. For
first use under g, the callback
with that U then `g (λw.f b … w … b)` still
passes, with w in the required arm. Its quiet
test and shifted stops up to g are unchanged.
Substitute `λv.v p` for g. This gives precisely
the test putting p in that arm and b elsewhere.
Thus P(U) selects this index. The assumption
on P implies that the **one expression P(empty)**
selects every requested index. It always
selects some hole on these inputs since the
first supply of f is literal. Use rule 2.
All dependencies disappear.

### Five inputs

Use [the two T inputs](choice_order.md#why-a-cycle-is-possible)
and B,N,W from there. The successful P tests are

| Input | Prefix | Arm |
|---|---|---|
| T₀,T₁,N | empty | L |
| B | empty | R |
| W | r | R |

Here r is the first of the three unary slots
r,s,v. All other prefixes fail. For example
at N the first r forces a new call whose r
misses. At T the first s calls with s missed.
Each other possible first unary on these rows
is already missed. Only T₀,T₁,N can supply
two directions. Thus P(empty) gives L on the
entire support while W would miss. Both
arrows of the earlier cycle disappear. This
is a condition on **all** records for this
list. We did not infer a bound just from
the displayed solution.

Now **add** a sixth input V with

```text
d k = k b             y c = c L (K (c R I D D)) D D
mᵢ t f r s v = r (f b (g I)) .
```

Both bodies still work. P(empty) here selects
L but P(r) selects R. Thus the earlier common
tree condition also fails. The extra input is
one of the terminal-call exceptions. It can
reach a second arm but cannot then return
to the first. The calculation just given
still proves the bound on this augmented list.

### Six inputs

A different list illustrates the limit of the graph test
as stated with the enumeration of all ordinary
trees. Let L,R be binary projections, K form
a unary constant and D be the constant b of
the indicated arity. Write `P = B₂` here.
Use the parameters

```text
d : S → o                  z : (P → S → o) → o
y : (P → S → S → S → o) → o
m₀,m₁ : P → S → o → P → S → S → S → o .
```

The orders are 3,4,4,3,3. For each i in {0,1}
the following body solves all six before tests.

```text
d (λt.z (λx u.y (mᵢ x u t)))
```

Use `d k = g k` on U,E,W and `d k = k b` on
A₀,A₁,B. Use `z a = a L D` except on B where
it is `a R D` and on U where it is
`a D (K (a R I))`. Here are y and the two m's.

| Input | y c |
|---|---|
| A₀,A₁ | `c L (K (c R I D (λw.c L I (K w) D))) D D` |
| B | `c R D D D` |
| U | `c L (K (c R I (K (c L I D (K (c R I I D)))) D)) D D` |
| E | `c R (K (c L D (K (c R I D D)) D)) D D` |
| W | `c D (K (c R I D D)) D D` |

| Input | mᵢ x u t f r s v |
|---|---|
| Aᵢ | `r (f (x (s b) b) (g v))` |
| other A | `g (λw.x (f w b) b)` |
| B | `g (λw.x b (f b w))` |
| U | `r (f (x b (v b)) (u (s t)))` |
| E | `f (s b) (r t)` |
| W | `r (f b t)` |

On Aᵢ, r takes us to the R call. Under g
the v supplied there passes its w through
the L call, x and s. On the other A and B
the first f needed is under g and the arms
oppose. On U the first call of z reaches u
then the second call has x = R. At y, r
takes us to R, s to L, v back to R, where
s transmits t. E likewise reads R,L,R
and W reaches R through r. Thus every
needed t passes.

Consider the two records for y with A₀,A₁,B
continuing. For each i use mᵢ with the
indicated before assignments. At the three
ordinary inputs include the trees

```text
U   r (f (v b) (s b))
E   f (s b) (r b)
W   r (f b b) .
```

Use the second z test at U. All the trees
are in the finite check. At Aᵢ cutting to
the single path keeps g but loses w. The
required pair is e = (f,L,R). With F in
slot order f,r,s,v a saved shift has
`(L,I,H,D)`. Both U and E have a stop
departing at e before the full endpoint.
At U it has `(L,I,D,H)`.

**No direct reply.** Relate ground values
b,p if at least one is b, and lift at
arrows by preservation on related arguments.
The erased tuples at Aᵢ and U are related.

* The first d erases to b. At z the supplies
  to the argument have D on opposite slots.
* At y the outer calls agree on L. Compare
  the inner R calls with I at r. At s,v
  there is a constant miss on opposite sides.
  This works also for the captured w.
* At mᵢ compare the left arms of f by giving
  related x arguments with a b on opposite
  sides. On the right the first g erases
  to b. The other m erases to b on Aᵢ.

The two indicated saved blocks are related
too, so no expression of the direct test
can give p,p. By the same relation on the
globals alone no query can separate Aᵢ
from U. Give the two output holes p,b and
b,p respectively.

**No replay including f.** If r is absent
from P, safety along W needs f nonmissing
on every entry. The callback `f p p` would
then pass them all but misses on W. If r
is included, E has the required departure
before length 2. Thus the minimum is at
most 1. At length 1 an extension meeting
the check must hit at f, or project to R
and have r nonmissing. Such a family would
let `f b (r p)` pass but it misses on E.
Extra replays at s and v do not change
these two paths.

**Both arrows remain.** At the record for
the other subscript, Aᵢ needs L first under
g. U needs R after r. Both requests come
from the support of e in the record for i.
No partition query can put them apart,
and no common direction query can serve
them. This holds in both directions, so
the two records force a cycle in this test.
Both have opposing first uses under g,
with no Exit. At these records we use
the stated visited stops at the Late
input. Even the quiet tuple alone would
let the single path pass and so is not
sufficient.

This is a limitation of testing the possible
earlier choices by **all** these records.
For the actual two terms just the z choice
x is needed in the reply. On the indicated
assignments the one expression `mᵢ x I b F`
returns p for x = L on Aᵢ and x = R on U.
The graph does not use the identity of
the variable written at that place. Thus
it can report dependencies on other y
calls unnecessarily.

## 5. Local checks

Run `python3 -B reply_inputs.py`. The [checker](reply_inputs.py)
tests the first example with and without V
on both bodies, then the last example on both bodies
with one and two applications of y. It checks
all eight products against J. It tests the
reply on six assignments to x including
misses and reversed choices.

Over eight dark supplies and all 16 unary
prefixes it computes 128 open readings, with
256 corresponding tests under g. On all 377
reduced dark trees per supply it normalizes
the typed expression with position tags
and computes the departures before the final
first-child position. Among 3,016 readings
there are 1,892 paths projecting at f. All
agree with the corresponding prefix probe.
The two-vertex graphs use the indicated
classes and relations in the proof. The
program does not infer logical relations,
build the general graph or decide arbitrary
order-five lists.
