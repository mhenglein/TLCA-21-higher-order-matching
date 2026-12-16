# Following one required hit through repeated stops

**Draft ordinary decision argument for review.** Work at
`J = λg.g (λx.x)`. Suppose the before inputs have one common
erasure. Of the inside inputs all but at most one have no
unary implementation that can give them a hit while passing
at that erasure. The other input can require a hit at an
unknown position in a long word.

For two indices and one new name per step, with the precise
conditions in section 1, this gives a computable bound on
simultaneous returns. The orders can matter on **every**
input. An operation can emit the new name as it stops. The
other inputs can put it at different positions. No test of
compatibility of their orders with the exceptional input is
needed. In particular we do not demand the
[permutation test](marks.md#2-what-a-single-input-has-to-remember)
or the [local reproduction of all positions](gates.md#3-test-one-application-on-all-layouts).

Here is the main difficulty. The last position we need on
the exceptional input can move into a new name on a stop.
There can be unboundedly many such moves. The position can
also give us extra copies **just before** it, used by later
operations. It would be wrong simply to discard those copies.

We track one selected point, called the cursor. A single
finite closure supplies positions for use throughout the
calculation, including the older copies. A step moving the
cursor can then be checked by just a finite order comparison.
The key to completeness is in section 5. When the new name
appears late, it is possible to move the cursor **earlier**.
A separate use of the operation can supply copies on the
other inputs without exposing these copies too early on
the exceptional input.

## 1. Scope and exact search

Use [the two levels](rows.md#1-terms-and-levels) and
[the insertion reduction](insertion.md). The atom o has
order 1. Use arrow order `max(1+domain order,range order)`,
αβη equality in long form and capture-free simultaneous
substitution. J has order four. The unknown has order
at most five, with leading parameters called globals.
For one prepared list we have q ≥ 1 before requests
wanting `g I` and r inside requests wanting p. Erase g
to `λv.b` and normalize before. Require one common
resulting tuple d. Here b is a spare, p the fresh ground
name inside, `S = o → o`, `I = λx.x`, `H = λx.p` and
`Z = λx.b`. Neither g nor p is available in the answer.
After solving the inside requirements alone, allow the
ground h given b at d and p inside, implementing h by
that answer at the end.

Use the [unary library](insertion.md#free-unary-operations)
Γ with composition and the identity. It contains witnesses
giving I at d and realizing or improving every feasible
positive prescription on the r inside inputs. Write P for
a set of inputs on which **no** member can give H. This
condition is effective by testing for H on each input
separately. Require at most one other inside input t.

Here are the detailed rules for one of the
[finitely many starts](source.md#2-bound-the-argument-trees-independently-of-k).
Use actual supplies throughout. We need no limit on live
steps in this proof.

* Each inside input has a word, its track, with an endpoint
  b or p. A letter is a unary gap name. Only its first
  occurrence on a track matters. A name has one filling
  across all tracks. At every stage permit a fresh common
  front name. Splitting a name into adjacent copies in
  the same order everywhere, deleting a name by giving
  it I, and identifying several by one common filling
  are permitted.
* A step has two indices 1,2 and one fresh name w.
  It transmits `C I I` at d with w given I, where
  `C : S → S → o` is the continuation. A probe at ρ
  uses `C = λu v.ρ(u,v) z`, composition outside first,
  with z a fresh ground variable and ρ any word of
  distinct indices. The answer is a word on w ending
  at z (pass), b or p (stop). As usual use just the first w.
* Place indices in chosen gap names. Use separate copies
  for individual placements, replacing each such copy
  by its index. Unselected copies remain. Scan the
  result separately on each track. Emit the empty probe.
  Then copy unselected letters and at each first reading
  of an index emit the probe for the extended prefix.
  Only first emissions count. On a stop take its endpoint
  and drop the suffix. Otherwise keep the old endpoint.
  This is exact even with re-entry, by the
  [probe argument](insertion.md#correctness-with-re-entry).
* At termination use Γ fillings. The first nonidentity
  on each track must be H. With none, require endpoint p.
  Any finite run of these rules has common syntax, by
  [reconstruction](insertion.md#4-the-step-only-splits-a-bounded-number-of-gaps).
  Using separate copies implements an index word by unary
  composition. Only the first use of each index on each
  track is needed.

Apply the theorem to a list of operations proved sufficient
for the prepared problem. We require three more conditions.

1. The empty probe always gives z.
2. At d there is a nonempty set D ⊆ {1,2} for each operation.
   A probe always passes there and emits w exactly when
   its index word meets D.
3. On t a stop giving p, if possible, must be at the first
   index. A stop giving b may be anywhere, with or without
   an emission. In particular t can use arbitrary dark
   supplies with the indicated empty probe.

For example in the [one-side-argument reduction](dense.md#9-a-family-of-order-five-inputs)
take any number of globals

```text
y : S → (S → S → o) → o
y f c = c (f^a) (f^b′)                   at d
```

where a,b′ are nonnegative and at least one is positive.
Use D consisting of the positive slots. Allow also globals
of order at most three and globals constantly b at d
through order four. The only steps needing the tests are
`y w C`. Indeed with the side argument giving I at d,
the unary word construction there suffices. With Z at d
one can replace the argument and the affected slots by
`λx.h`, leaving at most one index. Use the
[two probes](probes.md#3-the-two-probes)
and the [word construction](blocks.md#zero-new-inputs)
to remove all steps with at most one index on actual
supplies. Their words use Γ, earlier variables and the
front gap. In reverse search we may keep each piece of
such a word in a separate gap until its filling is
needed. The reduction covers arbitrary uses of all the
globals in the side arguments. Abstracting over such a y
gives order exactly five.

### Facts about the other inputs

Every s in P is [protected](protect.md#3-inputs-forced-to-transmit).
On a successful run it starts at p, has no stops and
reads only identities in the final filling. A p stop
would give a unary implementation by the probe with w
given I. A b stop or a b start would require a later
p stop or final H. Reject starts failing this test.
With no exceptional input, or with a p start on t,
the remaining starts already work with identity fillings.

On any s in P a passing probe has **exactly** the
emissions of d. This is [agreement at d](labels.md#reducing-the-initial-outputs).
Indeed, to distinguish z and `w z`, put the unary
argument of a query in the place selected at d and
h in the other place, using a constant function for w.
The resulting query would give I at d and H on s.
Consequently whenever the scan passes on s, w appears
precisely at the earliest placement on that track of
any index in D, if present. Call this taking a minimum.
We must still check pass on s in its **actual order**.

Henceforth t starts at b. A successful run can finish
at its first p stop there. Otherwise there is a final
name on t whose filling gives H. It is enough to keep
this one filling. All its readers in P see I. Our aim
in this case is to obtain a point occurring on t whose
readers in P allow such a filling.

## 2. Reserve a place on t

Use at the start one common first name. Because the
empty probes pass without emission, all later fresh common
front names can use reserved copies of this one. Reserve
them in reverse order of introduction. A copy further
left than any earlier placement survives, including on a
scan that stops. Unused names can wait untouched.

Take one starting name read on t as the cursor. We
will allow any number of copies before and after the
selected copy. Use one line per starting name, ordered
as in the starting words. Points on a line have rational
numbers strictly between 0 and 1. Reserve the middle
number c of the chosen line, on every track reading it.
Use only positions **strictly before** c in the t order
for the ordinary diagram. A position on t of a later
starting name is thus omitted. Keep the entire order
on each s in P, leaving the reserved number out.

A point represents one name. It has at most one
coordinate per track, a line and a number. Use the
[finite diagram convention](dense.md#3-finite-diagrams-of-positions).

* The type gives the support, the lines and the weak
  orders of numbers on each line, including comparisons
  with c on its line. The same point can have ties.
* Ordinary points cannot use c on the chosen line.
  Two points are disjoint when no number on any one
  line is used by both, even on different tracks.
* Use a point with a t coordinate for a position in
  the prefix before the cursor. A point **without**
  a t coordinate can be used off this prefix and off
  the cursor, even if the concrete name has a t
  occurrence **later**. We can ignore the whole t
  suffix strictly after the cursor. An ordinary point
  must have at least one coordinate.
* The cursor itself has no ordinary t coordinate. It
  is read on t after all the retained positions there.
  It has zero or more P coordinates which may use c.
  Initially these are exactly c on the readers of the
  chosen name in P.

At entry use the ordinary types of arbitrary copies of
the starting names. A copy uses one tied number on all
its readers, omitting the t coordinate as just described.
Do not retain a point with no coordinates at all. The
copies at either side of c give ordinary points, while
the copy at c is the cursor.

### A fixed supply of ordinary points

Saturate the ordinary types by the following rules. Never
select the cursor in these rules. Require disjoint input
points. Each added point has an ordinary type.

1. **Identification.** Take the first coordinate from a
   selection on each track reading any of it. At most r
   points suffice.
2. **Passing step.** Choose up to 2r points with one index
   each. Scan in their actual orders on all tracks, on t
   using just their ordinary t coordinates. Require these
   scans to pass. Add the point of w, using in each track
   the position of its first emission, if any. Discard
   an output with no coordinates.

Rule 2 on t does not inspect any suffix after the cursor.
It cannot affect the cursor. Indices placed only after
the cursor on t may make a concrete scan stop there,
which has no effect on the retained calculation.
We do not impose any convention about the order of
unseen occurrences in this suffix.

**Simultaneous realization.** With the cursor in its
initial location, every finite disjoint family of
available ordinary points can be obtained together.
Specify the positions of the points, and only their
order on each track needs to be realized.

At the start split the names, retaining the reserved
copy at c. For a new point take a separate witness
step for that point. Fix the inherited coordinates
of the selected points according to the output.
The remaining coordinates can be chosen respecting
all comparisons, disjointly from all other witnesses
and retained points, by density. In particular the
choice never needs to use c. A tie of the output
comes from one point of this witness. Induct on rounds
to realize the whole family of older points, then
perform these witness steps separately. Each uses
only its own selection. Every other required point
survives because no prefix scan stops. This is the
[simultaneous lifting proof](dense.md#why-several-points-are-available-together)
with one reserved position and one ignored suffix.
For identification use just the selected copies.
If none has a t coordinate, the new name has no
reading in the retained t prefix either.

## 3. A finite graph for the cursor

The ordinary supply is now fixed. A vertex is **one**
cursor type on P, including the possibility of empty
support. A cursor with empty support still has its
required reading on t. Start at the type at c. Use
the following transitions.

* **Merge.** Take the minimum of the cursor and a
  selection of ordinary points without t coordinates.
  This gives the new cursor. At most |P| extra points
  are needed. It is just identification, including
  the old cursor, which gives the first reading on t.
* **Move.** Put one index i at the cursor. All other
  selected placements use ordinary points without t
  coordinates. Require i outside D and a first
  emission of w on the single index i on t, whether
  it passes or stops. Require every scan on P to
  pass. The new cursor has the P coordinates of w,
  the minimum of the placements with indices in D.
  There is no contribution from the old cursor.
  We can keep the old prefix on t and forget the
  suffix after w. Use at most 2|P| other placements.

Require disjointness between all ordinary points
selected at a transition, and from the cursor. Check
acceptance by either test.

* A γ in Γ gives H on t and I on all the cursor's
  readers in P.
* Use the placements of a move, allowing any i,
  with no requirement on emitting w. Require pass
  on P and a stop at p on t at i.

In the second test use identities everywhere in the
result. In both placement rules the bound follows
from retaining just the first two possible index
events per P track in addition to the cursor.
Removing a redundant placement changes no first
reading. In particular a t suffix is never needed
to force a second event in these rules.

Every comparison in a rule is finite. Try the
point types and the joint weak orders on each
line with c marked. There are only finitely
many types on the original lines. Thus both
the saturation and the graph search terminate.

### Realization of a path

Fix a finite accepting path. Choose actual numbers
for its selections going forward from the fixed
initial point. At each step the current cursor
already has the prescribed type. Extend the weak
orders, respecting its actual positions and c.
Use numbers disjoint from **all** earlier ordinary
selections as well. This is possible since the
constraint on each new number relative to the old
cursor and c is an open interval. Even after a
merge a given coordinate may simply have kept
its old value. This forces no equality between
the old cursor and a fresh selection.

Prepare all these ordinary points together at the
start, by section 2. Use each selection just once.
Each merge preserves the first t reading on the
cursor. Each move encounters the cursor index first
on t, placing w at that event even on a stop. Other
reserved ordinary points have no coordinates on t.
They survive on P and remain absent on t up to
the new cursor. The same demand holds for each
unselected member of a later selection. The last
test therefore works. On t an earlier unselected
name is given I in the terminal filling. All real
suffixes are harmless. No extra variables or new
semantic operations are needed by the common term.
This proves soundness.

## 4. Trace a cursor backwards

For completeness take one successful finite insertion
run. Use the original rules without any extra
identifications between names of a state. Section 1
gives such a run. The identifications we use to find
a shorter run have a separate justification.

If the first p stop on t occurs, disregard all later
steps and take as final cursor the placement receiving
its first index, just before that step. There is no
earlier placement on t in this step. If there is no
p stop choose a name of the final filling giving H
on t. There must be one by the b endpoint. All P tracks
pass and have p endpoints throughout.

For clarity separate out splits. Before an operation,
make one distinct copy for each individual placement
and each old piece. Apply the operation to the
placements, consuming those copies entirely, one
index per copy. Each other name survives until a
stop on its track. The new name w, if present, is
initially a single copy. Subsequent splitting may
give many copies, all in the same order. We can
keep unused names with identity fillings and
perform deletions just by ignoring them.

Choose a cursor on t at each earlier stage, as follows.

* Through a split take the parent. If the cursor is
  an unselected old name surviving a step on t, keep
  that name as the preceding cursor.
* Suppose the cursor is the new w. Inspect t up to
  and including its first emission. If a placement
  with index in D occurs in this part, choose the
  **earliest** such placement as preceding cursor.
  Call this case supported. The placement can be
  at the emission or strictly earlier.
* If there is no such placement, the first emission
  must be at the very first index i on t. Indeed
  there are only two indices, D is nonempty and a
  repeated index has no effect. Take that placement
  as preceding cursor. Call this case unsupported.

The trace ends at a starting name, possibly a copy of
the common front name. Make the choice of section 2 at
this name. The rest of the proof goes **forward** along
the chosen trace. A supported move will use a merge.
An unsupported one will use a move.

### Layout invariant

At each stage assign the concrete names the following
positions. On P represent their entire incidence and
orders. On t represent a prefix strictly before the
chosen cursor, possibly empty, then the cursor. We
may omit a final portion of the names **between** this
prefix and the actual cursor. Always omit the suffix
after it. Use a flag for the following two modes.

* Attached means the entire portion before the cursor
  on t is represented.
* Detached allows the omitted portion. Its names on
  P have to use ordinary points **without** t coordinates,
  exactly as for the suffix.

Every noncursor name so represented has an available
ordinary type. Ignore a name with no remaining
coordinates. The cursor has a reachable graph type.
All positions of different points are disjoint in
the sense of section 2. The numerical choices are for
proving existence of types, not permanent registers
for the graph search.

Use two further requirements. We state them with
arbitrarily small distances. Take a **left** copy of
the cursor's P coordinates by moving each number
slightly to its left on its line. For a **right**
copy move each to its right. Keep all its ties within
each line. Keep strict comparisons, including those
with c except where the old number is c, when the
indicated side decides. Other points keep their
relative positions against either copy.

1. Right copies are available as ordinary points
   without a t coordinate.
2. In attached mode left copies are available with
   a t coordinate just below c on the chosen line,
   after every other retained position of t. Tie
   it to the left copy of c if c is used on P.
   In detached mode left copies are available
   **without** a t coordinate.

For a copy without any coordinates there is nothing
to show. All these statements concern finite types.
A sufficiently small change has the same type, and
the copies can be chosen disjointly in any finite
number, in order. For an ordinary point a sufficiently
small shift to either side, keeping ties, gives its
very same type. We will repeatedly use the following
fact.

**Minimum and copies.** Suppose we take a minimum of
several disjoint points. A small left copy of the
minimum can be made by taking the minimum of small
left copies of the contributors. Likewise on the
right. The winning contributor on each track remains
the same by the strict comparisons. When taking the
P minimum, the copies need not have any t coordinates.
If just one left copy has a t coordinate, that
coordinate is retained as well. Apply the ordinary
identification rule. If there are many contributors
choose just one winner per track. This also applies
to a single contributor or an empty P minimum.

The invariant holds at entry by the definition of
the split line. It permits any split of the cursor,
with the chosen copy keeping its number. Use the
left copies for all earlier siblings, and the right
copies for later siblings. Thus even in detached mode
the retained part of t is a prefix followed by the
cursor, with a possible omitted portion in between.
Other names can be split in their ordinary types.

## 5. Prove the invariant for a step

### Cursor unchanged

Use the ordinary selected points, omitting those
with no coordinates. Their P scans are exactly
as in the real step. The ordinary t scan is a
prefix of that on t **before** the cursor. It
passes, since that old cursor survives. Keep the
visible part up to the same division, including
any new w first emitted there. In particular
if w occurs only later on t, its point has no
t coordinate. These are precisely the results
of the passing-step rule on ordinary points.

Retain the previous flag. Unselected positions and
the cursor stay fixed. The point of w inherits
its numbers from selected points that were consumed.
No surviving point had those numbers. The active
t positions are still strictly before c. This
establishes the invariant even if the concrete step
stops on t after the cursor. The number of placements
needed in the rule can always be reduced to the
first reading of each index per represented track.

### Supported, at the same event

The preceding cursor received the first index from
D seen on t, right where the new cursor w appears.
Every other placement with index in D is after the
preceding cursor on t or absent there. Those points
have no ordinary t coordinates. By agreement at d,
the new P positions of w are the minimum of these
points and the preceding cursor. Use the merge
transition, omitting a contributor with no P
coordinate. The ability to merge does not itself
require a passing probe. The actual P scans are
what justify the indicated order in the example
run we are tracing.

Remove the consumed ordinary positions. The t
prefix up to its old division, less any consumed
positions, is still a prefix. No other new name
can occur there. Use the same flag and the fact
about minimum and copies. This deals in particular
with the case where t stops as w appears.

### Supported, at a later event

The preceding cursor received an index i in D.
The actual w is emitted **later** on t. Thus i was
the first index on t, the probe at i passes without
w, and the other index causes the emission. All
other placements in the step are after the old
cursor on t or absent there. In particular these
are ordinary points without t coordinates, when
represented. The same P minimum and the same
merge as above work. For t retain just the old
represented prefix, omitting any intervening names
up to w. Set the mode to detached.

Right copies are still available by the minimum
rule. If previously detached, the left copies
without t follow in the same way. If previously
attached we owe a proof for these left copies.
A left copy of the old cursor **with** a t position
does not by itself suffice.

Use one separate ordinary passing step. For the
cursor placement take a sufficiently close left
copy of the old cursor and give it i. Give the
other placements the indicated indices at left
copies of their ordinary points. Omit those with
no coordinates. Choose the copies so as to
preserve all the comparisons on P. There the same
scans pass and give the left copy of the required
minimum. On t the **only** placement is i. It
passes without emitting w. Thus the output is a
left copy without any t coordinate, exactly the
type we need in the ordinary supply. This argument
adds a type to the closure and imposes no additional
transition on the graph path.

### Unsupported

Here the old cursor receives the first index i on
t and i is outside D. All remaining placements have
no represented t coordinate. The actual scans on P
supply the pass check for a move. The new P minimum
uses only ordinary points without t coordinates.
Both its left and right copies are available without
t by the minimum rule. Keep the earlier represented
prefix and set the mode to detached. There was
no earlier placement on t that had to remain visible
for this emission.

This completes the induction. In particular no
point that has to be used on a P track was
discarded by shortening t. A later step on ordinary
points may cease to see **some suffix** of the
concrete t events. It need only compute its own
visible prefix. At a move the required index is
first in the whole concrete t word of placements.
A merge has no t guard.

At the end the chosen γ passes the first accepting
test, or the last p stop passes the second. All
placements other than that last cursor are invisible
in the represented t prefix in the second case.
This proves completeness.

## 6. Effective bound

For each start and each choice of the initial cursor perform
the two finite calculations of sections 2 and 3. If U and V
are the numbers of possible ordinary and cursor types, the
former needs at most U strict rounds and the latter needs
at most V−1 edges before acceptance. For example, with
L starting lines one can count types by choosing a line or
absence on each track, then giving each used coordinate and
c one of r+1 ranks. This gives the crude upper bound
`(L+1)^r (r+1)^(r+1)` on either count. Discard impossible
orders. Use the finite weak orders on the bounded selections
to test transitions. Store witnesses for first appearances.

Put B = max(2,2r). At most `B V` ordinary selections
(counting points with multiplicity) suffice on a simple path,
including the final test. A point in round a can be prepared
with at most `1+B+...+B^a` nodes of its derivation. Hence

```text
V + B V (1+B+...+B^U)
```

bounds operations in the reproduced insertion run for
that choice. This count includes room for identifications.
The initial splitting and leaving unused copies at I need
no operation. P-only projections do not require any guess
at how much hidden syntax precedes the suffix.

For a bound in the original rules, use zero on failure.
On success reconstruct the finite answer. Expand the
operations, implement h, use the actual supplies and
normalize. If its ground head depth is d₀ use

```text
(q+r) M^d₀
```

where M ≥ 1 bounds the number of tests from one row
to a single child in the [original rules](tokens.md#2-a-smaller-kind-of-move).
This bounds the number of simultaneous local returns for
some answer. Apply the [closing and pure inhabitation
test](source.md#bound-in-the-original-rules), and for
nested equations use [finite preparation](rows.md#3-removing-nesting-from-the-input)
when all required lists are covered. Failure of any
sufficient hypothesis leaves the result undecided by
this test.

## 7. Exactly n−1 moves may be needed

This family distinguishes existence of a bound from
any small constant bound on the number of moves. We
count before-path calls through their continuations,
and separately cursor moves. Neither count measures
peak simultaneous returns.

Take n ≥ 1. Use one before input q, inside inputs t and
s₁,...,sₙ, and the following globals. The ground h is
now itself a parameter.

```text
C = S → S → o       yⱼ : S → C → o        1 ≤ j ≤ n
e : S^(n+1) → o     h : o .
```

For yⱼ take D on q, A on t, L on sⱼ, and G on all
other sᵢ. These are supplies with one free side argument f
and continuation c.

```text
D f c = c I f                  A f c = c (K (f b)) Z
L f c = c I Z                  G f c = c Z (λx.f (c I I)) .
```

Take h = b on q, p inside. Supply e as follows.

```text
e a k₁ ... kₙ = g (λx.a (k₁ (... (kₙ x))))     q
                a b                             t
                kᵢ (a p)                        sᵢ .
```

Here `K v = λx.v` with x fresh. Under erasure e is
constantly b. The orders of C,e are three, the y's have
order four, and the unknown abstracting over them has
order five. J has order four. All uses are pure, with one
atom. The b in the supplies is an input variable, removed
by the [product at J](../../../research/fixed_target/child.md#many-tests-one-equation).
The table on a fresh side argument w is

```text
        ∅    1    2    12   21
D       z    z    wz   wz   wz
A       z    wb   b    wb   b
L       z    z    b    b    b
G       z    b    wz   b    wz .
```

Thus D uses the set {2}. G passes 21 and fails 12.
The A emission on 1 is a stop. The starting words at
the displayed application of e are `a b` on t and
`kᵢ a p` on sᵢ, in addition to the common front gap.

### Protection and the last filling

No unary expression giving I at d can give H on any sᵢ.
First observe that L and G are below D in the inside
order b ≤ p. Indeed a denotable c is a word on two letters
ending at b or p. For G, if its word starts with 1 the
answer is b. If it starts with 2 the answer is `f (c I I)`,
which is D since the first occurrence of 2 suffices.
An empty word gives the same answer. For L use Z ≤ f.
These comparisons are on all denotable arguments.

If the expression gave H, replacing the y's by D there
would preserve H by monotonicity. Now erase p to b in
that improved supply, retaining the unary input as a
fresh hit. The result of the unary expression on this
input would be b, by substitution. Yet this erased
supply is at least d. The y's are D, e at d is bottom,
and h is b. So it must return the fresh hit, a
contradiction. Take P to consist of every sᵢ.

For any distinct sᵢ,sₗ, take the relation on
`(d,t,sᵢ,sₗ)` excluding just the four simultaneous hits
on ground values. Lift through arrows by preservation
on denotable arguments, as in the [three-input
argument](joint.md#3-a-relation-excluding-every-first-order-split).
A tuple of unary functions with one Z preserves this
relation. Every yⱼ preserves it. In applying the related
callbacks, the first argument tuple has Z on at least one
of the two s inputs, since at most one of them uses L.
The second has Z on t. These facts are independent of
the other entries, even when G uses the callback again.
The parameters e and h and the spare preserve it by
their b at d. Application and abstraction preserve it
by the defining clauses.

Consequently a unary expression giving I at d and H
on t can give I on **at most one** s input. Otherwise
apply it to the related ground tuple `(p,b,p,p)`,
using p also as a fresh test input at d. Conversely

```text
γⱼ z = yⱼ (K h) (λu v.u z)
```

gives I at d, H on t, I on sⱼ and Z on all other sᵢ.

### Each useful move loses at most one reader from the obligation

In the insertion search start at the displayed e. Keep a set
R of indices such that each position read on t must
also be read by every sᵢ with i in R. At the start
take all n indices. Splitting leaves this property unchanged,
identification preserves it, and a common front has
all the readers. On the t track there is no p stop.

If a fresh w of yⱼ occurs on t it comes from index 1
at some old position x read there. Each sᵢ reading x
with i ≠ j must pass G. It therefore has to read 2
**before** that 1 and hence reads w. Thus we may drop
j from R, and no other index needs to be dropped.
Unselected surviving positions keep their readers on P.
After using any list of operations, all t positions
are therefore still read on every s whose index has
not been used. The final H allows at most one such
reader by the relation. At least n−1 distinct y's are
necessary as steps. In the cursor graph, merges only
add readers and the same argument applies at each
move. So it also needs at least n−1 moves.


### Why another starting syntax cannot evade the count

We give the reduction explicitly. Take any successful
long answer, marking the written site supplying the
surviving g as in [transmission](transmission.md#3-preparing-one-before-path).
This must be an e. Use d at every other site before,
and the actual inside supplies everywhere. We show
that the answer gives a run from the displayed start.
Every retained operation is a written ancestor yⱼ of
this e, with the e in its **callback** argument. This
statement counts sites after taking long normal form,
before substituting the inputs.

Descend the path in the syntax. At q keep older unary
locals I and older ground locals b. Inside, compare on
all assignments to those unary locals. Older ground
locals on this descent can use h. A unary side term
with I before and no marked site can always be replaced
by a word in the older unary locals and Γ, preserving
the before test and improving or preserving every inside
value. Apply the [zero-index argument](blocks.md#zero-new-inputs)
to its application to a fresh ground hole. This also
applies to a ground context transmitting that hole.
A head which is an older local unary transmits its
argument before and just adds a letter. A ground leaf
cannot supply g.

* At the marked e, all its unary arguments at d have
  to be I. With b and the fresh x the only possible
  ground answers, even one Z would prevent the return
  of x. Apply the word replacement to each argument.
  This gives precisely the displayed start with words
  in the old variables and Γ in its gaps.
* At `yⱼ f c` with the mark in c, the value of f
  before is I or Z. For I replace f by its word and
  descend into the body of c with both new locals I
  before. Keep this operation. For Z replace f and
  the second local of c by `K h`. This agrees before
  and only improves inside. The remaining wrapper
  `E[C′] = yⱼ (K h) (λu v.C′ u)` transmits `C′ I`
  before. By the [one-index argument](probes.md#3-the-two-probes)
  and the word replacement on its two probes, use
  just unary words in the remaining body and in front
  of it. There is no retained operation in this case.
* If the mark is in f, the unmarked c at q is a
  word on its two arguments ending at b. With its
  first argument I, it must use the second, since
  only f can supply g. Moreover `f b` itself returns
  `g I` at this input. To see this, normalize f at
  its fresh ground argument z. Iterating the result
  on b can only produce `g I` if its head is g.
  Its body under g must be the fresh bound variable.
  An occurrence there of the external z cannot become
  that variable by substituting a ground argument
  from outside its binder. Any other head stays
  different. Thus one application suffices.
  Replace f by `K (f h)`. Before, the result still
  works. Inside it can only improve by monotonicity
  since h is p. The wrapper `yⱼ (K z) c` transmits z
  before, by the second-letter use just proved. Use
  the ground-hole replacement on this wrapper and
  descend to the original body of f at h. Again
  there is no retained operation.
* An unmarked e on the path would give b before,
  which is impossible on this descent. All other
  sites off the path are allowed in the unary
  implementations, without a length restriction.

Read these replacements from the source back to the
root. A unary word in earlier variables is expressed
by placing the indices for those variables when their
own operation is reached, leaving the rest in the split
pieces. This is exactly [reverse insertion](insertion.md#4-the-step-only-splits-a-bounded-number-of-gaps).
All improvements are simultaneous on the relevant
assignments, so duplication does not require choosing
different fillings. The reduction proves the same
lower bound for written callback ancestors of the
selected e. It also applies after the [closing
reduction](rows.md#1-terms-and-levels) of extra free
names and extra atoms. No fresh unknown is required.

### Attaining the count

In the following display Bⱼ is a syntax template with
unary arguments. Use each binder fresh. Write `k v` in
the definition of l for composition `λx.k (v x)`.

```text
B₀(a,k₁,...,kₙ) = e a k₁ ... kₙ
Bⱼ(a,k₁,...,kₙ) = yⱼ a (λu v.B_{j−1}(u,l₁,...,lₙ))       1 ≤ j < n
                 lᵢ = kᵢ v  if i > j,   kᵢ otherwise

answer = B_{n−1}(γₙ,I,...,I) .
```

At q with identity assignments to the displayed arguments
we get `g I`. On t, Bⱼ gives `a b`. On sᵢ it gives
`kᵢ p` for i ≤ j and `kᵢ (a p)` for i > j. For the
induction, the case i < j ignores u,v. At i = j, L
gives the identity as u. At i > j, G gives
`kᵢ (a (kᵢ p))`, equal to `kᵢ (a p)` for each of the
three unary values of kᵢ. This proves the formulas and
success, including n = 1.

The reverse insertions use index 1 at a and index 2
in the kᵢ for i > j, keeping the earlier portions of
those kᵢ. Each step is a cursor move. Their n−1
ancestors suffice. The final γₙ itself uses yₙ in a
side argument. That extra use is counted in neither
of the two lower bounds. The example makes no claim
of single occurrence in a packed matching equation.


## 8. Checks and limits

Run [cursor.py](cursor.py) with `python3 -B cursor.py`.
For n from 1 through 6, the full witness works and
omitting any one of its j steps fails exactly at sⱼ.
Two evaluators check 133 rows. Long normalization also
checks 21 packed equations. The script checks 30 open
probes, 66 related unary quadruples, 243 callback argument
pairs, and both supply comparisons at all 30 choices of
callback and side value. On a restricted set of placements
using just the kᵢ for earlier guards, 4,010 passing reader
transitions give minimum move counts 0 through 5.

One further check uses t supply
`R f c = c (λx.c I (K (f b))) Z` and a protected
`F f c = c f I`, with F also at d. The 12 scan with a
letter between the events puts the new name **after**
that letter on t and **before** it on the other track.
The single event 1 passes without emission on t and
emits on F. This supplies the left copy in section 5.
At a subsequent A,G step, place 2 in that copy and 1
at the cursor. This works. Making the copy visible on
t, or moving it to the right on G, fails. The checks
do not implement the whole saturation or verify the
proof in Lean.

This argument uses one exceptional input. It needs
a single new name, and when the step moves to a new
position without support, it uses the fact that no
earlier index on t is needed. With several exceptional
inputs even the positions needed for one last filling
can differ. They need not have the same history. No
unrestricted return bound follows from this result.
