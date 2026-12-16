# First appearances at a stop

**Ordinary theorem for review.** A call in the
[reverse search](insertion.md) can cut off a word and still
emit a name at the cut. The same name might be needed in
the middle of another word. Here are two ways to handle
this in the [finite calculation with positions](dense.md).

* Insert a unary operation just before the new name. It
  can finish some tracks at p while letting others continue.
  An earlier finish can protect against a later miss. We
  need remember at most **one last such step per track**
  in a fixed interval.
* Use old positions immediately before some chosen events
  to supply the new name. Use other calls, or the original
  call with fewer active positions, for the other tracks.
  Identify the resulting copies. The first reading of the
  name can now come from **different operations** on
  different tracks.

We give a finite local test allowing both methods. It
implies a computable sufficient bound on simultaneous
local returns. In particular [section 6](#6-input-families)
combines the opposite readings with several kinds of
delayed stops. No restriction on the number of calls of
a continuation within a supply is needed. A failed test
does not decide the input. Section 7 gives an exact limit
of this test.

## 1. Setting

Use the [conventions](rows.md#1-terms-and-levels) and
[finite preparation](source.md#1-setting-and-route) for
one list at `J = λg.g (λx.x)`. Work over one atom o of
order one. Arrow order is the maximum of one plus domain
order and range order. Use αβη equality, long normal forms
and simultaneous substitution avoiding capture. The target
has order four and the unknown has order at most five.
Its leading parameters are the globals.

The q ≥ 1 before requests want `g I`. They have one
common tuple d of global supplies after erasing g to
`λu.b` and normalizing. The r inside inputs t in T want
the fresh pin p. Both levels have the spare b. Use
h, b at d and p on T, implemented by a solution of the
inside requests alone. Reject if none exists. The actual
answer cannot name g or p. At the unary type `S = o → o`
write I for identity, H for constant p and Z for constant
b. We use the [finite library Γ](insertion.md#free-unary-operations)
of unary expressions in globals, h and b that are identity
at d. This includes I and one witness for every feasible
positive prescription on T. Compute the closure of their
inside vectors under composition, retaining witnesses.
There are at most `3^r` vectors. We call these words gates.

Here is the input to the stopping argument.

1. A state has one track per required input, a reduced
   word of unary gap names ending in b or p. Keep only
   the first occurrence of each name on each track.
   This is exact on every assignment of I,H,Z. The same
   name stands for the same syntax across all tracks.
   Each initial item of the [last-call list](source.md)
   has a before witness when its gaps are I.
2. For an earlier operation E, choose places for indices
   `1,...,k` in the old gaps. We use separate copies,
   one occurrence of an index per chosen copy. Preserve a
   fresh piece on either side of that occurrence. The
   same choice is made on all tracks reading the copy.
   There are at most rk selected copies since other
   readings can be suppressed. The number k is bounded
   by the input. Operations have boundedly many new gap
   names w. Use the [finite tables](insertion.md#3-read-an-operation-by-a-finite-table).
   An initial probe can emit names. Then the scan copies
   pieces, updating the probe on the first occurrence of
   each index. A probe can emit further names. If it ends
   at z the scan continues. Otherwise it stops with the
   specified endpoint. With no stop take the old endpoint.
3. In a live operation use t. In a dark one use
   `t° = t[p:=b]` and h=b in E only. Then a stop gives b.
   Marking the surviving pins needs at most r live steps.
   Every operation at d with its own gaps I transmits the
   continuation with its index variables I. The
   [factorization](insertion.md#2-a-finite-set-of-operations)
   and the [pin argument](insertion.md#mark-at-most-r-steps)
   give both directions with these conventions. Re-entry
   in the supplied terms is allowed.
4. Use the [empty-probe preparation](dense.md#prepare-the-empty-probes).
   Each dark sequence between live steps, also before
   the first and after the last, has at most r special
   steps introducing omitted tracks. Between them we
   work on a fixed set A. All its empty probes pass with
   the same initial word. Those names stand for common
   front copies and still count as already seen by later
   probes. We call the resulting interval ordinary.
   Each state may always have a fresh common front gap.
   Omitted tracks do not constrain a step until introduced.

One further necessary test will be useful.

**No rescue.** If no gate gives H on t, a state with
endpoint b on t cannot have a successful continuation.
In particular any raw stop on t in an ordinary interval
of a successful calculation requires such a gate.

Indeed put a variable in place of the entire current
description abstracted over its gaps. Specialize that
variable to `λa₁ ... aₗ.Wₜ(a) z` with the given track's
word and fresh ground z. Implement the rest of a successful
calculation, restoring any dark operations to actual
inputs. On t with z=b the result hits. On d with z
free it gives z, by transmission and the identity of the
before gaps. It is therefore a unary expression of the
required kind. This uses the [prefix probe argument](source.md#necessary)
for a single track, including through the later live steps.
All gates used in the continuation have implementations.
A future prefix weakening can be lifted by monotonicity
before taking this probe.

## 2. A closure using only one new name at a time

Allow the following changes on a fixed A.

* Split, delete and prepend as in [the position
  argument](dense.md#1-setup). A split gives adjacent
  copies in the same order. Also allow arbitrary prefix
  cuts on individual tracks ending at b. This last
  change is a weakening, sound for finding a witness.
* Use any available dark table with common passing initial
  word here. Require the indices to scan **without any
  stop** on A. Keep at most **one** of the noninitial
  new names. Give every other new name I, including the
  initial ones. Keep all surviving old pieces.
* Choose copies of old names and give all chosen copies
  one fresh common name. It occurs at the earliest chosen
  position on each track reading any chosen copy. Call
  this identification. At most |A| chosen copies suffice.
  It is literal simultaneous substitution, with a separate
  unused copy of each old gap available on either side.
  We can equally give the new name to each old copy by
  inserting it in the middle of its split.

For the third rule it is enough to retain one first copy
per track, deleting the other selected copies. This
explains the bound. A single new name at a time does
**not** mean that only one index or one old name is
used. It also puts no bound on repeated use of the answer.

**Lemma.** The reachable tuples under these changes can
be represented by a finite union of the
[diagrams of positions](dense.md#3-finite-diagrams-of-positions).
Start with any such diagram, including a single tuple.
Allow a common front line. Choose cuts at entry, split
the ordered lines and saturate the point types as in
[sections 4–5](dense.md#4-choose-one-cut-per-track).
Use the rule there for a single retained output, with
arbitrary dark tables on which the selected indices pass.
Add the identification rule on at most |A| disjoint
points, taking their first coordinate along each track.
No consistency test on the order of **discarded**
outputs is required.

Here and below a point has a position on each track
using it. A position is a line in the track's list and
a scalar strictly between zero and one on that line.
The type keeps lines and weak scalar orders on each
line. Two different points cannot share a scalar on
one line. A point can have ties of its own. Use rational
scalars. The finite tests only compare their orders.

**Proof.** The simultaneous lifting proof of
[section 5](dense.md#why-several-points-are-available-together)
applies verbatim to an identification. Use a separate
collection of old points for each requested new point.
The inherited coordinates prescribe some old coordinates.
All other choices can be made disjointly, avoiding the
finite set of reserved scalars and respecting the chosen
orders. Apply the identifications one by one, leaving all
other reserved points unchanged. This proves realizability
of arbitrary disjoint finite choices for both rules.

For completeness, assign nested open intervals to the
positions of a given finite run as in
[section 6](dense.md#6-why-no-run-is-lost-by-cutting-early).
At an identification use the interval of the first
selected copy on each track. At a dark step there is
at most one new name at an event. The nesting is
therefore possible even when the unedited output lists
have incompatible orders. A cut may occur between any
two successive positions, or before or after all of
them. Reserve the common front gap, always keeping
a first piece there. Even when the required prefix is
empty we can keep an unused common gap before cutting.
A common front insertion can subdivide that piece.
In this representation every later surviving interval
on a cut track lies to the left of the discarded
suffix. Choose one cut in the original lines on that
track beyond all final intervals and before everything
discarded by cuts there. Use no cut if there was none.
This includes a cut after the whole word just changing
the endpoint. Use margins inside the lines throughout.

Project through these cuts. In an identification, the
first selected position on a track survives exactly if
at least one selected position survives there, and then
it stays first. More precisely, for a requested point
of that new name choose the selected scalars giving its
coordinates, with one scalar for a tie. Any selected
position earlier in the old order would already have
given the first occurrence. Later ones cannot appear
if this first one is past the cut. For the ordinary
scan a visible prefix of the index events still passes.
The argument with inherited scalars for a single new
name in [section 6](dense.md#trace-positions-through-the-cuts)
therefore gives the claim for both rules. Final points
all survive. This proves the lemma.

As throughout, a run on a prefix weakened to b only
licenses reconstruction from the original by the
substitution order. It need not produce exactly that
weakened open word as a lambda term.

## 3. Test one application on all layouts

For each A and dark operation eligible for an ordinary
interval on A, try every pattern of at most |A|k selected
copies. Each has one index and its nonempty support in A.
Choose their orders on each track. Use formal places on
each track before, between and after its selected copies.
A place represents a possibly empty interval of unselected
names, with no chosen indices. Give the different places
different symbols, even on different tracks. The real
unselected names can be shared across tracks. We never
write in a place. Use a formal old endpoint on each track.

Perform the full scan including every new name. Each
selected copy x gives separate pieces x⁻, x⁺ on the two
sides of its index, shared across tracks until a stop.
A place stays intact until a stop. We can omit from the
test a pattern with a stop on a track having no rescue.
No successful continuation could have used it. This is
independent of the formal old endpoints.

### Choose gates

Optionally put a gate immediately before each **noninitial**
new name w in the output. Use one choice per name. The
first nonidentity on a track, if any, must give H. In
that case cut the track **before** that w and give it
endpoint p. As in [the block argument](blocks.md#optional-simultaneous-stops),
this is sound and only improves the result on arbitrary
gap assignments. In particular an earlier H can make a
later Z immaterial. With no nonidentity keep the raw
word and endpoint.

Call the resulting display the protected output. For
the next check change the endpoint at each of these
gate cuts to **b**. Call this the temporary output.

### Reproduce the temporary output

Try to obtain exactly this temporary display with the
changes of section 2. Here is a finite sufficient test
that fixes all issues about the unselected names.

1. Start with one tied line per selected copy on its
   given tracks. Put in one common front line. Insert
   the formal places on the lists in their given order,
   as barriers with no available positions. Put the
   front line before even the first place. At a barrier
   no activation, identification or cut is allowed.
2. Choose no cut, or a cut in a line, on each track.
   Keep the appropriate places and the corresponding
   formal endpoint or b. Run the finite closure of
   section 2 in this layout. The barriers just retain
   their locations. In particular a point appearing
   between two barriers must do so in an available
   line between them.
3. Seek one disjoint point per distinct non-place name
   in the temporary output. This includes the pieces,
   the retained initial names and the other new names.
   Check the exact support of each point, every order
   including the places, and the endpoints. All
   comparisons are finite weak-order tests. Delete
   everything unused and assign the required names
   simultaneously to the points.

The barriers in this test need not be variables or
operations in a solution. Given a real tuple put back
each untouched interval at its place. All old names in
these intervals are disjoint from the selected copies,
by the convention of splitting first. They have received
no index or other edit. Their sharing therefore has no
effect on any first event, and their surviving occurrences
are exactly those required. This proves that a passing
test supplies a derivation of the temporary output, with
any real contents of the places. It is enough to use
the sound direction of the lemma for this application.

**Condition.** For every pattern not omitted there must
be a gate choice and a successful reproduction. The
condition is computable from the prepared inputs. It is
also permissible to use it on a reduced operation list
proved sufficient for those inputs.

## 4. Why last gates suffice

**Theorem.** Under this condition there is a decision on
the list and a computable bound on simultaneous returns.

Start with a successful run and the bounded live and
special steps. In an ordinary interval on A keep the
unweakened states for now. At each dark step use the
passing gates of section 3. Make the choice on the
**current** words. Proceed from the start of the run
towards its terminal test. Each edit is a substitution
of the form `w ↦ gate ∘ w` at its gap. On A the
result dominates the old one for every filling, so
the remaining syntax can still succeed. The reason is
the substitution order under each abstraction over
index variables and application of the next operation.
Ignored tracks still have to be introduced independently
before they are required. Recompute first index choices
if necessary, joining the two surrounding fillings of
a redundant occurrence. The operation's empty probe is
independent of the word, so this does not change the
division into intervals. A common initial word can
always be restored by front copies. No step of a
successful continuation needs an omitted pattern.

This gives a successful finite run with protected
outputs. At a gate step only the **word prefix** survives
to the first H. In one ordinary interval mark for each
track its last step cut by a gate, if there is one.
Mark the whole step including all its gates. There are
at most |A| marked steps. Replace every other protected
output in that interval by its temporary output.

The resulting run, for the moment on word displays,
has the very same words at every stage. Indeed changing
the endpoint cannot change an index event, a first
occurrence or a gate cut. The endpoints at the end
of the interval also agree. For each gate hit changed
to b on a track there is a later marked gate hit there.
That later hit forgets the old endpoint. A raw stop in
between forgets it as well. This proves the claim on
all tracks, even if several gates in one step were
needed to protect one another. In particular we did
not delete all but the last **individual operations in
a word of gates**.

Replace each unmarked step by its reproduction. The
result is a finite run of the elementary changes on
each interval between marked steps. This proves
completeness of the following finite search.

* Use the same finite starting, terminal, live and
  special choices as in [the diagram decision](dense.md#8-decision-and-a-computable-bound).
  In each ordinary interval allow up to |A| additional
  individual dark steps with gates as above.
* Use the closure of section 2 between all individual
  steps. It uses only one entry cut per track for that
  whole interval, regardless of how many cuts were
  made in the concrete reproductions.
* At an individual step [split the lines](dense.md#7-bounded-individual-steps-between-intervals)
  at selected points. At a step with gates simply use
  the protected output to locate the surviving lines
  and endpoints. A gate can cut in the middle of the
  fresh names at one event. Take the indicated initial
  portion of that list there, with no following old
  piece. The other tracks still have the corresponding
  old pieces and fresh lines as appropriate. Each new
  name gets one line on exactly its surviving tracks.
  A prior hit makes a later gate on that track irrelevant.

Each individual step therefore remains effective and
admits the same simultaneous lifting. Reconstruct a
common syntax from a success, lifting every weakening
and restoring actual supplies. This proves soundness.
There are at most r live steps, at most r special steps
in each intervening dark sequence, and at most r marked
steps in each of the resulting ordinary intervals. With
fixed lists, each saturation has finitely many point
types. The search terminates.

For the numerical bound return zero on failure. On
success print one witness and take its long ground head
depth D, expanding all implementations. For closed pure
answers require pure inhabitation and fill b as in the
[closing convention](source.md#bound-in-the-original-rules).
An unrestricted substitution needs only a spare even
with additional atoms or free variables. If K′ ≥ 1
bounds the tests sent by one original row to one child
in [the single-source rules](tokens.md), then
`(q+r) (K′)^D` bounds all simultaneous returns in some
derivation of the original list. Use the finite
[alternatives](rows.md#3-removing-nesting-from-the-input)
for nested inputs. A negative decision for the equation
requires covering all alternatives.


## 5. Convenient sufficient tests

The following are direct ways of passing section 3. They
use the number of **distinct names** in an operation,
not the number of times a name occurs in normalization.

### Remove all first appearances on stops

Suppose one can choose the gates so that

* on each track reaching a raw stop, no name first
  emitted there is retained in the temporary display,
  and
* at each single index occurrence the new names of
  the continuing event lists can be put in a common
  order, putting all retained names at that event
  before all removed ones on each track, and preserving
  each retained list in order.

At a stop the first condition includes the case of a
cut at that same event's first new name. Put one small
subinterval inside each selected copy for the event,
around it two subintervals for the old pieces. Allocate
spaces to the possible continuing outputs at the event
in the common order. Use common front copies for the
initial names. Choose a cut before an excluded stopping
event, or in an event before the removed part if a
gate cut occurs earlier. If the stop has no first
emissions and there is no gate cut, cut just before
the stop as well. No other cut is necessary.

Obtain each desired new point separately by the same
operation. In the places reserved for the selected
events choose positions using that new point's desired
scalars on its first emissions. Use a scalar in its
removed space for an occurrence that would have been
removed at a continuing event. If the same physical
event also stops on another track, **all** its reserved
scalars there lie after the cut. They still lie before
any post-event piece. This works for the whole family
of choices because a tied scalar of the single new
name uses one subinterval on this line. For an unused
choice in an event choose any available scalar in its
reservation, before or after the cut according to its
position. Every track now sees a prefix of the events,
without a stop. The first emission of the desired
name survives exactly where required. This is the
single-step version of [the clipping proof](dense.md#trace-positions-through-the-cuts).
The old pieces lift separately and all desired points
are disjoint by the allocation. This proves the test,
including its use without gates in the original
compatible case.

For a single possible noninitial w the order requirement
is empty. It suffices, for example, to have one gate
that gives H wherever w can first occur on a stop,
and I or H wherever w can otherwise first occur.
There is no condition on inputs where the name is
unread. The choice can depend on the placement and
active inputs. In particular a stop-only name private
to a single track can always be handled. If no gate
hits that track, the no-rescue argument omits the
pattern.

### Supply a name before a stop

Assume there is only one possible noninitial new name w.
Choose any legal gate at it. For each selected copy x
at which some track still needs w **on a stop**, require
the following on every track reading x.

> If the event at x is passed and the track is still
> retained there, it has already read w by the end of
> this event.

Here a repeated index counts as passed. Ignore a track
cut by the gate at w at or before this event. A raw
stop before x or at x is allowed, even if that track
does not read w. This is a condition on positions in
the layout. A simpler condition without gates is that
at every index capable of first emitting w on a stop,
every first passing occurrence on any track has
already emitted w by then.

**Construction.** In the old line for each indicated x
reserve a position for a copy of w just **before**
the index. Reserve the two ordinary pieces further out,
one at each side. On each stopping track keep the
pre-index copy if w is required there. Cut between
that copy and the index. If w is not required, cut
before the copy but after the preceding piece. For
a gate cutting at a passing emission do the same as
for a stop not requiring w. Where a stop needs no
such copy, cut before that index in the usual way.
Keep all other positions.

The remaining indices pass. In particular a track
where we omitted the index of a passing emission cut
there by the gate never needed any later position.
Produce the w of the projected passing scan if present.
Identify it with all the reserved copies, keeping first
readings. A retained passing track meeting a copy has
already read w or is meant to read w at that event.
So an extra copy either has no effect or moves the
first occurrence just before the index with no intervening
output. On stopping tracks precisely the required w
survives. The old pieces have their required incidences
and no place was touched. The two rounds of section 2
therefore give the temporary display.

## 6. Input families

Take the [family with a unary side argument](dense.md#9-a-family-of-order-five-inputs).
Thus y has type `S → (Sᵐ → o) → o` and at d gives c the
m indicated iterates of f. Its only table with a
noninitial new name needed for the dark test comes
from `E = y w C`. The other possible reductions in
that proof have no such name or can be removed. Its
reasoning to get this list uses no condition on the
inside y supplies. Use any number of such parameters
with independent choices of supplies, as well as
globals of order at most three and globals constantly
b on d.

Here are examples for m=2 with `D f c = c I f` at d.
As usual `K x = λz.x`.

```text
P f c = c (λx.c I f) Z                L f c = c I Z
Q f c = c Z (λx.c f I)                R f c = c Z I
A f c = c (λx.c I (K (f b))) Z        U f c = c I f
```

All empty probes give z. The only first emission for
A is a stop with `w b` on 12. For P it is `w z` on
12 and for Q it is `w z` on 21. U emits at the first
2. L and R never emit w.

* **Without a supplied gate**, allow any choices from
  A,P,U,L at a parameter. At index 2, L stops if
  reached. P either stops or has just emitted w. A
  stops and U emits w. Thus the second test of section 5
  applies, even with P and A using w at the very same
  old position. Other parameters in this list can
  independently allow P,Q, the full opposite orders.
* **With a gate**, allow A,P,Q,U,L,R at a single
  parameter. Require an available unary operation
  identity at d that gives H on A and I or H on
  P,Q,U. Its values on L,R are unrestricted. The first
  test of section 5 applies. For instance add a global
  v of type S with exactly these entries and Z on L,R.
  Placing v at the very beginning would lose L,R.
  At w it never reaches those tracks.

The order of the unknown abstracting over y is exactly
five. For a concrete use of the second case, take an
additional `e : S → S → o`. Give it
`λu v.g (λx.u (v x))` before. Read `u (v b)` on A,
`u (v p)` on P, `v (u p)` on Q, `u p` on L and `v p`
on R. Give the unary global v entries I before, H on
A, I on P,Q and Z on L,R. Then `λy e v.y v e` works.
It puts the gate at w in the calculation with E. All
three of A,P,Q first see w late, in two different old
positions. Replacing the call by `e I I` fails on A.
Adding v just outside `e I I` fails on L and R.
The sublist before,A,L,R is the
[dark-head example](joint.md#5-four-requests-with-a-dark-higher-head),
which proves that no source-first answer works even
with arbitrary first-order queries.

## 7. A limit of the local test

Use just y,e,v at the types above, with the following
supplies. The two inside inputs are t,s.

| Input | y f c | e u v′ | v |
|---|---|---|---|
| before | `c f I` | `g (λx.u (v′ x))` | I |
| t | `A f c` | `u (v′ p)` | H |
| s | `Q f c` | `v′ (u p)` | Z |

Use the reduced operation list of section 6, with
exponents (1,0) instead of (0,1). At the step `y w C`
select a,c with orders ac on t and ca on s. Put 1 at a
and 2 at c. The t probe gives `w b` at c. The s probe
gives `w z` at a. Thus the layout with old pieces and
places requires

```text
t    · a⁻ a⁺ · c⁻ w            b
s    · c⁻ c⁺ · a⁻ w a⁺ ·      old endpoint .
```

The dots mean separate places. The no-rescue rejection
cannot be used since v hits t.

No gate can give H on either track and avoid Z on the
other. Use the [relation excluding (p,p,p)](joint.md#3-a-relation-excluding-every-first-order-split)
on d,t,s. The first triple of arguments passed to the
callbacks always has Z at s and the second Z at t.
So y preserves the relation for arbitrary related
arguments. The e entry at d is constantly b. The v and
h triples are related. As in the linked proof, an
identity on d giving H on t and not Z on s would send
(p,b,p) to (p,p,p), and interchange t and s for the
other case. Thus both tracks must pass the gate at w.

The display cannot be obtained by section 3. No cut
is possible on s because its formal endpoint must be
preserved. On the two current tracks every point whose
t coordinate lies in the c line has its s coordinate
in or before the c line. This holds at entry, also
after the possible cut on t. It is preserved under
identification since a contribution supplying that t
coordinate already has such an s coordinate. On t a
passing A scan never emits a noninitial name. The
other earlier dark operations are either removed or
have no noninitial new names, as in section 6. Thus
the invariant holds through the entire closure. But
the required w is after the middle place on **both**
tracks. This contradicts the invariant.

This is a failure of the local reproduction with
untouched places. It is not a claim about the need
for this step. In fact `e I I` solves this particular
input.

## 8. Bounded checks

Run `python3 -B gates.py`. The [program](gates.py) reads
the operation tables from normalized typed terms. It
compares the projected scans and identification with the
temporary displays on 83,928 two-track layouts through
three selected copies. These include 3,294 uses of
pre-index copies and 5,160 gate cuts at A emissions.
It checks the obstruction's y on 7,180 related pairs
of argument triples. It verifies 21 rows by two evaluators
and four packed J products by normalization.

A separate test isolates the endpoint argument on 180
sequences of ten word updates. It includes 249 shielded
misses. Changing 970 earlier hits changed the intermediate
states at 899 stages but preserved every final display.
These updates test the assertion that the old endpoint
only matters on a scan without a stop. They are not all
claimed to be operation tables of typed terms.

These checks do not implement the full layout decision
or prove the general lemmas in Lean. A remaining issue
is how to handle the dependence on earlier positions
when a name both terminates a track and appears later
on another than its old triggering position. Section 7
shows why the present *local* test can be too strong.
