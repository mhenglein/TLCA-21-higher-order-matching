# Paying for a shared choice in time

**Order five at J, draft for [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).**
A slot used on both before inputs may itself call a
link to find out which arm to take, **on either input**.
Even a unary slot that transmits on both can do this.
The [earlier proof](branch_sites.md#8-scope-of-the-checks)
needed a fixed choice on A for such slots.

**Result.** For the family in section 1 there is a
computable sufficient bound on simultaneous local returns.
The tests include several links per call, with at most
one distinct link read to obtain **one** A projection.
The final arguments and links here are first order.
The proof allows arbitrary witnesses, including repeated
parameters and nested calls. This is an ordinary proof
for review with [small tests](link_deadlines.py).
No unrestricted bound, independent review or Lean proof
is claimed.

Here is the route. In the [example](#7-two-calls-are-needed)
one must run a unary test before a choice, but that test
would fail on B. Another call makes a place for the test
on A alone. We record where a call can put such a test
and how early another choice has to be available. The
orders of these positions and the order of the calls are
different. The [finite order calculation](ordered_events.md)
handles both. To print a term, make separate copies of
a call for separate uses of its available places. One
must still pay for the choices of **all** the copies.
Section 5 shows why shifting a copy in one direction
suffices.

## 1. Precise input family

Use [prepared lists](rows.md#1-terms-and-levels) with one
atom o of order one. Arrow order is the maximum of one
plus domain order and range order. Use long forms up
to αβη and simultaneous capture-free substitution. At

```text
I = λv:o.v        g : (o → o) → o         J = λg.g I
```

the target order is four. The body of an order-five
unknown may use any of its leading parameters and a
spare b. It cannot write g or the inside pin p. Use
the [usual closing argument](uniform.md#1-scope-and-the-spare)
for extra names and atoms or pure substitutions.
One can include b as a leading parameter. The two
before inputs A,B require `g I`. A finite nonempty
set T of inside inputs t requires p.

Use the setting of [the tree argument](branch_sites.md#1-supplies-and-a-finite-test)
with the following specifications in place of the X,U
division. Write `Bₙ = oⁿ → o` for n ≥ 0. D and H are
constant b and p, at the type needed. Take finitely
many parameters of the next two kinds, at least one
of each. At least one continuing callback takes a
positive-arity slot for exact order five.

* A final F takes first-order arguments of types Bₙ
  and returns o. On A and B it starts `g (λv.… )`,
  with an arbitrary tree on the arguments, b and v
  under the binder. At t it is a tree on the arguments,
  b and p. For each pair of successful before paths
  to v require that every argument used on B is used
  on A. Test this on all assignments of projections
  and D, independently on each side. Zero-arity
  arguments can never convey v. This restriction
  avoids the problem of an argument needed on B alone.
* A continuing Y takes a callback c with slots s of
  types Bₙ, and any number of links d of types Bₙ,
  and returns o. Thus c has order at most three and
  Y at most four. The two before supplies are

```text
Y_A(c,d) = c (W₁(c,d)) … (Wₕ(c,d))
Y_B(c,d) = c (V₁(c,d)) … (Vₕ(c,d)) .
```

  The W,V use just c, d, b and the indicated binders.
  On t allow arbitrary supplies over b,p. Impose the
  comparison and main-chain conditions below.

For a tuple a of projections or D at the links write
`Aₛ(a) = Wₛ(D,a)` and similarly `Bₛ(a) = Vₛ(D,a)`.
If Aₛ(a) projects, the path to its selected hole can
read at most **one distinct link number**. This is
our last form restriction. Calling that link several
times is allowed. For B there is no such restriction.
One may compute these paths by writing each projection
with its own unary guard above its result, normalizing,
then reading the word on the selected hole. The inner
D and b cannot be read along that path.

For every t and Y require

```text
Yₜ(c,d) hits   implies   Y_A⁺(c,d) hits,                         (1)
```

where ⁺ changes only the b's of the supply to p.
Test all denotable inside arguments. At each slot s
require either Vₛ literally constant b, or some t such
that **every** hit of Yₜ has a hit of c with D at s
and some values at the other slots. These are finite
tests. For c use the trees over its slots with b,p
leaves, cutting repeated slots along a path to the
arm taken earlier. A constant already stops at the
first read. For a first-order argument use just the
projections, D and H. As in [the level comparison](rows.md#1-terms-and-levels),
these denotable comparisons respect substitution.

### Initial decisions and the chain

Check for a solution P₀ on T alone. Reject if none.
A⁰,B⁰ denote erasure of g to constant b. A set V of
inside inputs is **free** if a global query on two
holes, using no local slots, selects the first hole
on A⁰ and V and the second on B⁰. These questions use
[inside synthesis](cuts.md#1-a-fixed-finite-family-of-global-tests)
from the projection decision based on Padovani's
cellularization. Positive tests suffice. Indeed (1)
gives [disjointness](slot_graph.md#2-a-single-comparison)
on A⁰,t. At bits forbid two hits, and at functions
use all related denotable inputs. The globals respect
this relation by (1) and the before erasure of F.
Thus a query choosing a hole on A⁰ cannot choose
a different hole or give p on t. If T is free use
the [common-erasure bound](common.md) for A with T
and for B alone and combine by the query. Below
suppose T is not free.

Follow a successful body's main c arguments to the
first F. At t a hit gives a passing c test by (1).
At B the supply starts at c. For each older slot
the required D persists along at least one such
reading, so no slot can head this chain. The spare
fails too. Thus the chain is forced. On erasing g,
each continuing callback on A and B is constant b
even with all its own slots left arbitrary, by
induction backwards from F. The successive before
assignments are exactly Aₛ(a), Bₛ(b′) on the actual
erased links. A projection survives restoration of g.
Conversely nothing closed before the final binder
can supply its fresh v. At the final test only the
projections in the erased arguments can transmit it.

## 2. The exact effect of one call on a word

The following strengthening of the
[prefix calculation](branch_sites.md#2-a-test-through-a-part-of-a-link)
allows choices that depend on other choices. Use it
only on A and on the inside inputs. A word of unary
tests on p stops at its first constant. Deleting
all but the first occurrence of a letter preserves
its answer. The order of these first occurrences
is determined by assignments of I,D,H, by testing
D at one letter and opposite constants at pairs.

Fix a block, meaning a call of Y on the main chain.
Fix a dark link tuple a. For slots s with Aₛ(a)
projecting let ℓ(s) be the link read in producing
that projection, or absent for a literal projection.
Consider a word w on p, with two kinds of letter.

* A current slot s is a test of its A direction.
  Use the continuation there and b elsewhere.
* An old letter is a free unary guard.

Write π for the first occurrences of the current
slots in w. Write Pπ for just these tests to p and
a|π for a at their links, D elsewhere. Suppose

```text
Yₜ(Pπ,a|π) hits.                                               (2)
```

Take the callback given by w and the links a|π with
a fresh unary guard on each retained projection.
Then Yₜ gives **exactly** the following word in
the old and link guards, up to first occurrences.
Keep the old letters. Replace each s by the guard
of ℓ(s), or the empty word if absent.

**Proof.** Raise Yₜ first by (1) and then to

```text
Y*(c,d) = c (W₁⁺(H,d)) … (Wₕ⁺(H,d)) .
```

On the displayed arguments this upper expression
gives exactly the proposed word. Indeed putting
the guards I, the A paths transmit the indicated
holes. No W path uses b, the inner callback D
or an omitted link. Changing these to p,H or
arbitrary terms respectively cannot affect it.
With the guards free it reads exactly the
indicated link guards, possibly with repetitions.

The actual expression with free guards normalizes
to a word too. Its endpoint is p by (2) on putting
the guards I. Its value on all I,D,H assignments
is bounded above by the proposed word. It must
therefore begin with the upper list of first
occurrences. For a missing letter put D there
and I elsewhere. For a reversal put H on the
letter read first below and D at the earlier
letter above. Either would violate the comparison.
Every available guard occurs in the upper list.
There can be no extra first occurrences. This proves
the assertion. Substituting any words for the link
guards now works, including words using old letters
already in w. It is enough to give all guards
concrete values to see this.

**Lower bounds.** Suppose an actual continuation,
on the older assignments in question, dominates w
whenever each current slot has its A projection,
D or H. Then it dominates the displayed callback
on all denotable inputs. At the first different
projection the test in w goes to b. A hit of w
has an initial segment of the prescribed projections,
then a stop at H or a hit without any further
current read. Give D to all unused slots and apply
monotonicity. This argument also works when the hit
is at an old letter. Thus it suffices that the actual
links dominate the indicated guarded projections.
The word calculation gives the substituted word
as a lower bound. In particular a **hit inside an
older check of a link** is allowed. One need not
first prove that the whole link transmits.

## 3. Finite event descriptions

Choose F and a successful path to v in each before
tree, with consistent directions at repeated
arguments. This gives partial directions α on A and
β on B with `dom β ⊆ dom α`. Positions j are the
arguments in dom α. On each t follow α to p in the
inside tree, ending immediately with success at an
argument outside dom α, where we will use P₀. Reject
a path ending at b. Write wₜ for the sequence of
positions visited. For a set S of positions let T(S)
be the t whose wₜ contains any j in S.

At each position choose a plan. Think of two successive
open intervals on its own line, N and A, with a cut
between. Use only the intervals specified by the plan.

* For α alone use only A.
* For α and β one can keep a common direction if
  they agree, using only N. Otherwise split. Splitting
  is also permitted at equal directions. Use N before
  the cut, and A after it. At the cut select the A
  arm against the B arm. For a free T({j}) use a
  global query. Otherwise make a request for payment.

In N both sides have to transmit. In A only A needs
to transmit. For instance one can test a choice in
N by giving it the continuation on **both** of its
used arms. Even if it will select different arms
at a later split, this first use is a common test.

### One event type

Time increases **outwards**, from the final test
towards the root. Each event represents one block.
Choose Y and two dark tuples a,b′ for its links, on
A and B. These may impose extra requirements. Write
`aₛ = Aₛ(a)` and `bₛ = Bₛ(b′)`. A placement names a
slot with aₛ projecting, a nonempty set of positions
called its support, and a choice of available interval
on each of them. It has one place on each line of
its support. Order all the places of this event on
each line, respecting the two intervals.

There are two ways to place a test.

1. Directly, with one position. In N require bₛ to
   project too. In A there is no such condition.
2. In an A part of a link of an event earlier in
   time. This makes a request for an **opening**.
   It puts the same test on every position of the
   indicated support, possibly in N on some and A
   on others. An N placement of this kind can have
   bₛ = D. The surrounding link protects it on B.

Use at most mh placements for m positions and h slots
of the block. Let Lⱼ be the slot list at j in the
given order. Repetitions do no harm. For every t take
the first occurrences π in the concatenation of Lⱼ
along wₜ. Require (2).

For a link e, mark every placement of s with ℓ(s) = e.
Write S(e) for the union of their supports. If this
set is empty no action at e is needed. Otherwise on
each j in S(e) mark the **first** such place as the
location of e there. In particular the location may
come from a different slot on a different line.
The required a at e is a projection. Choose a link plan.

* If b′ at e is D, use an A part alone. This gives
  an opening with support S(e).
* If b′ there projects, one can keep a common
  projection when equal, with no opening. Or split,
  even at equal projections. A split gives an opening
  with support S(e). If T(S(e)) is free use the
  global query, otherwise make a request for payment.

The requests and openings are specifications on a
finite type. No owner, payer, or coordinate value is
part of the type.

### Matching requests

Use one time line and the m position lines of the
[finite model lemma](ordered_events.md#1-input-and-result).
Within a line use the interval tags to decide comparisons
between different intervals, and use strict inequalities
for comparisons in one interval. Equivalently use separate
lines for N and A at every position, placing the entire
N line before the A line.

* A terminal payment at j needs an event with one
  divergent slot x, meaning aₓ,bₓ are different
  projections, with a placement in N at j.
* A payment at e needs one event strictly **later**
  in time with one divergent slot x. At every j in
  S(e) some placement of x must be strictly **before**
  the location of e on that line. It may be a different
  placement at each j.
* A placement asking for an opening needs one event
  strictly **earlier** in time with a link giving
  that opening. Require exactly the same support
  and intervals as the placement. On each such line
  the location of the link must be strictly **before**
  the placement.

All alternatives are finite. Use a start type with
just the terminal requests. It has no places and
cannot be a reply. Strict time comparisons between
events are independent of position comparisons.
Empty plans and a chain of length zero are allowed.

## 4. Extracting a model from unrestricted syntax

Use the actual erased link values and final directions
of a successful term. Specialize a final argument on A⁰,
leaving all the main slots free. For a link do the same,
leaving the slots of the strictly outer blocks free.
With the chosen projections a path through this open
term to its selected formal hole is a word of **direct**
reads, each labelled by block and slot. Every slot read
projects. A repeated read uses the same direction.

At a position j expand its word as follows. With a
read of s include a mark for s. If ℓ(s) is present
also include the link's word, recursively expanded.
This terminates because links mention only outer
blocks. Several calls to the same link by one W can
be treated as one as far as first reads are concerned.
A mark may go anywhere inside its own expansion since
all other marks there are from strictly outer blocks.
The order of the marks of any **one** block at j,
up to first occurrences, is independent of this choice.

### Why the finite probes pass

Fix t. In the inside calculation raise all main calls
to Y* from section 2. Keep the real globals in links
and final arguments. The earlier assignments and links
on A⁰ and on this upper calculation are disjoint by
successive substitution, using D against H for inner
callbacks. Thus an A projection at a final argument
forces that direction or D on t. Since the upper result
hits, wₜ is defined, and all visited positions project
as on A. It is safe to end at the first argument with
no A requirement. There the eventual construction can
use P₀.

Here are the details for a given block i. Keep earlier
assignments, leave its slots free, and recompute all
inner assignments. At a visited j the A⁰ and upper t
paths to their common hole read the same first slots
of i in the same order with the same directions.
Indeed the two expressions preserve disjointness on
related assignments to these free slots. For a read
on just one path put constant 1 there and D opposite,
giving all holes 0 on the reading side and 1 on the
other. For a reversal put constant 1 at the earlier
read on each side and D opposite, with all holes 0.
Both would give two hits. The directions agree for
projecting slots by disjointness. On A⁰ these first
reads are just the marks of i in the expansion.
One verification is to guard each slot of i with
a formal unary test on its result and recompute the
inner assignments. A projected direct read contributes
its guard if in i. At an inner block it contributes
the word of its projecting link, if any, since the
only route to the selected hole is the W path.
This argument accounts for recomputation and copying,
including use of an old variable in several links.

Consequently, looking only at the marks of i along wₜ
gives a prefix of the projecting first reads of its
callback on the upper assignment. In particular these
slots project both on A and on that assignment. Now
keep Yₜ actual at i and use Y* elsewhere. This still
hits by monotonicity. Its incoming links are the same
as in the upper calculation. Apply the
[prefix test](branch_sites.md#2-a-test-through-a-part-of-a-link)
to the indicated prefix. In this first-order case
the retained nodes are precisely the links ℓ(s) of
the prefix. One can see the test directly. Raise the
callback to the prefix with p at the end and on all
side arms and raise unused links to H. Used links
already have their required projections by disjointness
and the upper W path. Changing just the endpoint to b
now loses even the upper hit. The successful actual
call must therefore have selected that very endpoint.
Give all p sources distinct names to see this. Setting
the side arms and unused links to b or D still works.
This proves (2). The same comparisons imply that
each link with a mark along wₜ projects on this t
as on A.

### Finding the splits

At a terminal position required also on B, compare
the two direct paths with all old slots free. Do
the same for every link used by the expansions and
projecting on B. Take V = T({j}) or T(S(e)) as
appropriate. The t paths under discussion project
on V. The given old slot assignments are all
independent inputs for this comparison.

If the first heads on A⁰ and B⁰ differ, V is free.
Replace free slots by constants at distinct fresh
ground names. Keep distinct names for formal holes
too. Every t in V now selects the A name. It cannot
give b since it projected, and disjointness with A⁰
excludes every other choice and p. Send the B name
to the second hole and all others to the first.
This is a global query. Use the split plan with A's
remaining direct word in its A part.

If the common first head is a formal hole, keep the
common projection. If a common slot projects the
same way on both sides, it also projects that way
on V. Fix that projection and continue. Keep these
common reads in the part before any split. If the
common slot x projects differently, split here,
using the mark of x to pay if necessary. All
following direct reads on A go in its A part.
Fixing a projection can suppress later repetitions
of that very slot. Leave their marks in their
original order if needed. This search terminates
since each fixing removes a variable. When there
is no B projection the entire word is an A part.
In particular **every direct read outside an A
part has a B projection**, even in an auxiliary
argument whose own two directions agree.

### Placing the marks

Use the terminal intervals as indicated by the
direct path plan. Include the paying mark, when
there is one, in N. Put the whole expansion of a
direct terminal read in its interval. There is no
restriction on the number of points of an interval.

Within the expansion of one read s, put its mark
at the cut in the direct word of ℓ(s), after any
common reads and the paying read and before any
A part. Put whole expansions of those other reads
on their own side of the mark. If the link is
kept use the end. If A alone uses it take the
beginning. If there is no link there is just the
mark. This is where the one-link condition is
used. Give this finite order distinct rational
coordinates on each line.

For each block retain the first mark of every
slot on each line. A mark in a terminal word
or in the common or paying part of a link can
be placed directly on that line. For an A-part
mark in a link e take one placement of that
direct read on **all** the lines of S(e), at
the corresponding point of the first expansion
of e on each line. Do this once per such direct
read which is first somewhere. There are at
most mh placements per block. A suppressed
duplicate cannot have been needed as a first
occurrence. In detail, every occurrence of the
same e expands to the same list. A first slot
mark from that direct list must be from its
first expansion on the line. The first read
of each triggering slot is retained. Hence
S(e) and its earliest triggers are unchanged
by thinning, and adding back the other copies
of a selected direct read on S(e) changes no
first occurrences. This justifies using the
same S(e) throughout.

All requests are met. At a non-free terminal
split the divergent mark is in N or has already
occurred there. At a non-free link split its
paying mark precedes the first trigger mark on
**each** relevant line, with one and the same
divergent slot. Its block is strictly outer.
An A-part placement from a link follows the
first trigger mark on every relevant line and
uses exactly its support and intervals. Its
block is again strictly outer. This gives the
required model and preserves the tested lists
of first reads.

## 5. Giving each use a private opening

Suppose we have a finite model. A placement may ask
for an opening in a link. Several placements could
ask for the same one. Putting them all in that link
would impose a common order on all its readers.
The abstract solution has no such condition.

Keep the model events as originals, with fixed answers
to all their requests. Give them distinct times and
give all places on each line distinct coordinates,
preserving every strict comparison. Identify each
available interval with an open rational interval.
We now add **copies** of events. An event after copying
keeps all its local lists and interval tags. Its time
class is that of its original. Every copy moves each
of the original places weakly **later** within its
interval. The lines may move independently.

For each placement needing an opening, including in
a newly added copy, take a private new copy of its
original answering event. In this copy put the chosen
opening's location **exactly at the requesting place**
on every line of its support. This can always be done.
The answering event's original location was strictly
earlier than the original request, and the request
has only moved later. On a given line only one place
is prescribed. One may leave preceding places before
it, and move the following places sufficiently far
right within the same open interval. Avoid all other
coincidences with the finitely many coordinates already
chosen, except the required identifications. An empty
or unused interval causes no condition. Apply this
construction recursively. Each step strictly decreases
the original time class. Thus it ends.

The reason for retaining the originals is that **every
payment can still use its original answering event**.
The deadline in the requesting copy has moved only
later. The original paying slot is still strictly
before it, and its block is in a strictly later time
class. The terminal payments also stay valid. Order
all events by time, breaking ties arbitrarily. No
strict time requirement used a tie.

Only a placement requiring an opening is attached to
a copy. Each such copy has one designated use of one
link. A coincidence of places on one line after the
construction can only extend along a chain of these
attachments. Indeed each new copy makes at most one
prescribed match on any one line, creates fresh other
coordinates, and has only one use. A placement asks
for at most one opening. This accounts also for an
opening used at a placement which itself needs an
opening.

## 6. Printing and checking the term

Put one call per event around F, first event innermost.
Use a fresh slot variable for every slot of every call.
Each link of a block can refer to the variables of
strictly later events, which are outer binders. In
particular the payment and the private attachment, if
any, are in scope. All constructions use capture-free
substitution, including when a continuation is copied.

**Terminal arguments.** At each position put the direct
placements in their order within each interval. In N
test a slot by putting the continuation in its two
required directions, which may coincide. In A use just
the A direction. Put b in the remaining arms. At a split
use the indicated global query or the chosen paying x
to select between the A continuation and the literal
B projection's result. A kept direction just uses its
formal hole. At an unused argument use constant P₀.

**Links.** At an unmarked link supply the B direction
if needed, D otherwise. At a marked link implement the
A direction and, if required, the B direction using
its plan. Use the indicated selector at a split.
In a designated opening wrap the A result in the one
test assigned to it, using that slot's A direction.
A link not designated for any use needs no such test.
No other probes in the links are necessary.

**Before.** On erasure the required projections hold
by induction from the outermost event. The actual
links retain the indicated A projections wherever
marked and the required B projections throughout.
At D positions they may increase. Selected A paths
read only the indicated links, and B paths that
project stay projections. The final arguments and
both before results therefore meet their requirements
by section 1, also on restoring g.

### Order of the expanded tests

At a position j, look at the tests on its A route,
including a paying x at the cut when used. Expand from
the innermost block outwards. When removing a slot s
write the A tests of its link ℓ(s) in its place, or
nothing if there is none. A marked link contributes
the paying x if used and the private placement if
present, in this order. Global queries do not add
marks. At a given stage we only need the order of
**first** occurrences of each remaining slot. Dropping
later copies is legitimate even before expansion since
they would insert identical lists.

Here is a precise way to keep track of this expansion.
Start on the line at the direct placements. A placement
in a private opening is represented by the triggering
placement at its coordinate until the trigger is
expanded. On this line the trigger for the first use
of the link is the earliest of its marked placements.
All later uses give copies of the same list. Two facts
make the induction work.

* Ignoring payments, replacing the trigger at its
  coordinate by the attached test puts that test
  exactly at its promised coordinate. The ties of
  section 5 just repeat this operation in time order.
  A placement hosted in another opening is therefore
  reached there before it has to be expanded itself.
* A payment written at a cut is redundant in this
  calculation. There is a placement of the same
  paying slot strictly earlier on this line, possibly
  itself still represented by a trigger. The placement
  will be exposed by the time its own block is
  processed. To see this without removing a payment
  prematurely, keep all written payments until their
  own block is reached. Earlier blocks replace only
  their own marks. A payment of the current block
  is now preceded by its promised placement, so it
  cannot give an earlier trigger. The same holds
  for copies at later occurrences of a link.

Induction on event order proves that at the time of
removing any block, its first reads on j are precisely
those of Lⱼ. In this induction one can retain even
repeated placements of the current slot until it
is removed. When the same link is reached again,
discard the whole repeated insertion. Its first
insertion already has every letter of it. These
observations avoid any assumption about a common
order of separately requested placements.

### Inside and the return bound

For each t start from wₜ with its positions replaced
by the printed terminal tests, using the A route
and including all payments. This word on p is a
lower bound on older assignments of A projections,
D and H. The applicable global selectors transmit.
Each assigned slot behaves there as its unary guard.
An unused final argument supplies p. Any unvisited
arm may be decreased to b.

At each block the lists just proved give (2). At
links used on t the global selectors transmit because
t belongs to T(S(e)). A local selector gives just
its guard on the A continuation, also when it stops
at D or H. Thus the indicated link words give lower
bounds on the retained projections. Ignore unvisited
links by D. Section 2 proves the new lower word by
substitution, on all remaining older assignments.
This is the expansion just analysed. Finally no
guards remain and every t hits.

The two constructions prove equivalence. Apply the
finite model lemma and take the finite choices of
final plans. If n events suffice before copying and
k bounds placements per event, at most

```text
n (1 + k + … + k^n)
```

calls suffice on the constructed chain. This is a
coarse bound, not a minimum. For a simultaneous
return bound print a witness after a positive
decision, using enumeration if needed, and normalize.
For ground-head height h and M ≥ 1 bounding the
number of tests produced per row in one move across
all children, `(2 + |T|) M^h` bounds all rows at any
node by the [single-source rules](tokens.md). In
particular it bounds simultaneous local returns.
Use zero on rejection.


## 7. Two calls are needed

Write S for `o → o`, P for `o → o → o`, L,R for the
binary projections, K and K₂ for unary and binary
constant formation. Use

```text
Y : (P → S → o) → o
Z : (S → S → o) → S → o
F : S → P → o .
```

The parameters have orders 4,4,3. The unknown also
takes b and has order five.

| Row | Y c | Z e a | F h X |
|---|---|---|---|
| A | `c L I` | `e a I` | `g (λv.h (X v b))` |
| B | `c R D` | `e I D` | `g (λv.X b v)` |
| 0 | `c D (K (c L I))` | `e a D` | `X p b` |
| 1 | `c (K₂ (c L I)) D` | `e D (K (e a I))` | `h (X p b)` |

The comparison and main-chain tests hold directly.
For example when the inner call on row 1 for Z
misses, the outer call has D,D and must miss by
monotonicity. When it hits the outer call itself
witnesses the D test at the first slot. The other
slot is D on B. The same reasoning applies at Y,
with the first slot D on row 0. Use `F I L` inside.

Take this answer.

```text
Y (λx u.
  Z (λz k. F (λv.k (x v b)) (λl r.z (x l r))) u)
```

On A and B the final projections are correct. The
k test in h is unused on B. Inside, row 0 needs
the Y tests in order u,x. Row 1 needs x first
and sees it in h. In X the u test cannot stand
directly before x since it would fail on B.
The z test transmits there on B and uses u on
A. Thus Z gives an opening for u in N at X.
On row 1 the required k before z is in h.

Here is the lower bound for **all** solutions.
The full set {0,1} is not free. As in
[the agreement argument](distance.md#4-comparing-uses-on-a-and-on-the-inside-inputs)
use full function spaces over a ground set with
at least b,p and two other elements. On A⁰,B⁰,0,1
require the first two results to agree when all
four differ from b. Lift this relation to functions
on related arguments. It holds at F by erasure.
At Y and Z each tuple of outer slot values has
a constant b somewhere and therefore respects
the relation, regardless of the inner calls.
All terms preserve it. Giving the holes different
non-b elements constant across all four rows
excludes a global separator.

X needs a split on both inside inputs together.
Only a Y can give the different local projections.
If all blocks were Y's, no unilateral opening
would be available. On line X consider the block
paying that split. Its u is D on B. Its first
test on X must be x, as no other slot can be
placed before x in N. Row 0 visits just X and
the x-first probe fails. The equivalence above
excludes every such answer. Thus one needs both
Y and Z. In particular one cannot simply force
the choice to be the first test written in X.

### An additional deadline

To see both types of request at once add
`W : (P → S → o) → P → o`. For link a put
`fₐ = λl r.a l b`. Its four supplies, in order,
are

```text
c fₐ I
c (λl r.a b r) D
c fₐ D
c D (K (c fₐ I)) .
```

Use the following three calls. Here x tests both
arms identically at X before the split at f.

```text
Y (λx u.
  Z (λz k.
    W (λf v.
      F (λq.v (k (x q b))) (λl r.z (x (f l r) (f l r)))) x) u)
```

W's link requires L on A and R on B. In the model
the X line has the order `z < u < x < f`. In time
both Z and W precede Y. Z provides the opening for
u. Y pays W's request with x. The written f test
will see the same x again. This example concerns
the indicated use of W, with no minimality claim
for the three calls.

## 8. Checks and limit

Run `python3 -B link_deadlines.py` and
`python3 -B ordered_events.py`. The first
[program](link_deadlines.py) checks 1,296 typed
rows on 324 edits including both answers. Fifteen
terms pass all four rows. It compares direct slot
evaluation with long normalization, a finite
observer and a separate head calculation. The
local comparisons cover all 300 combinations
of a continuing symbol, its two inside cases and
its reduced arguments, with 68 hits. For the word
calculation at Z and W it considers 682 words
with an inside index through length four. Of 307
permitted cases, those with a link read give
11,160 checks with old guard assignments and
substituted words. It tests the indicated ordering
requests and an artificial cycle obtained by
requiring W itself to provide the opening. On each
repetition that would require a strictly earlier
f. This is a test of the ordering calculation,
not a negative matching instance. The
[second program](ordered_events.py) tests the
finite model lemma independently of the example.
The programs do not implement the full matching
decision.

Multiple different links may still be needed to
obtain **one** A projection outside this family.
In particular one of them may give an opening
and a later one require payment within the very
same slot test. Putting a single mark after the
payment and before the opening then has no
justification. More general before forms, B-only
final arguments, and inside supplies without (1)
also remain outside this argument.
