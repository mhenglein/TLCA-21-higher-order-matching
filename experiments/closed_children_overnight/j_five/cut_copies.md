# Copies through a stop

**Order lemma for the calculation at J.** A scan can
cut off the end of a word and keep some new positions
at the very place where it stops. We can still put
a second calculation there. The construction uses
a piece **before** the insertion. On words ending
earlier, omit the whole region in the second
calculation. On words ending inside the insertion,
let the second calculation replace the old ending.
Keep the calls of both calculations, including their
debts.

We prove the supply results here. [Counting with
these copies](cut_orders.md) bounds the first
payments. [The application](cut_bound.md) uses
them across the finite tree of intervals in the
order-five argument. This is an ordinary mathematical
draft for [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).
It uses [the earlier passing proof](copy_regions.md)
and the [prefix rules](end_calls.md#1-scope-and-word-operations).

## 1. Histories with cuts

As in the passing proof use a finite history H, any
finite disjoint demand on its unused output positions,
and all its marks. A mark is an occurrence requiring
a later slot, kept passively even after payment.
A gap can supply any finite common subdivision.
At a placement keep the whole list emitted there
and all its descendants in that insertion. Use the
first emission of a name on each word. New gaps
and marks have no readings on the empty probes.
Use a free front reserve at the entrance if supplied.

One track may be a piece of a word. All scans,
first placements, first emissions and payment
tests use **whole words**. A position can be present
on several pieces, at most once per piece. Use
separate tracks for the orders on the pieces.
A new mark of an ordinary call has just its first
emission on that word. Also keep any old saved
tracks, with no emissions. We use n for the total
number of tracks, including those used only for
orders. For an earlier prefix copy with no new debts
of that label use its own scan, as explained in
[the application](cut_bound.md).

Keep the set, bit and placement data of a name
even when it has no ordered readings. Only the
allowed words can shorten, with endpoint b. There
is no other use of a shortened word in computing
a table on a different word. In particular all
set tests on a full ordered word use a protected
word. We use the following facts.

1. On a shortened word every placement through
   the retained prefix has its former response,
   including any actual stop. All other words,
   memberships, bits and direction requirements
   are unchanged. A placement now lost on this
   word is still made, even if only to give
   an index a required cost or presence.
2. A mark still present at its payment has the
   former earlier placement of its paying slot.
   The same statement holds in a copy using the
   projected positions. Even if all readings
   disappear it must be paid.
3. A prefix ending between two positions can
   be imposed earlier. Follow the end backwards.
   Through a split use the old gap. Through
   an insertion keep the placement and then
   cut in its emitted list if the end lies in
   that list. At other steps just carry the
   end along. Each comparison uses a prefix
   on that word. Positions strictly after
   the end can be omitted there throughout.
   If the desired end lies before a placement
   that stopped, it is legal to omit that
   placement on this word too. This is where
   permission to shorten with b matters.

More explicitly for 3, one can trace the last
position to be kept, or use the empty prefix.
Include the requested unused pieces and all
surviving passive marks. A split at an end can
keep the entire required child and cut away its
later siblings. Through an insertion keep the
whole chosen new gap up to its next split, or
cut just after a chosen mark. The earlier prefix
is always an initial part of the calculation at
that time. The forward verification is by 1,
including preservation of all intervening
payments by 2. A right reservation that has to
survive must of course be included in the
request. We can put further cuts at the entry
or exit. These rules also apply when there
are no marks to be paid in the portion being
copied.

On a shortened word we can omit all pieces
strictly after the one containing the prescribed
end, from the outset. All earlier pieces pass.
Thus a cut track can always be taken to be the
last retained piece of its word. All later
omissions in this argument have the same
property. We never discard the end of one
piece to keep a later piece of that word.

## 2. What the copies keep

Use [the regions of the passing argument](copy_regions.md#1-input-in-regions).
A region occurs at most once per track. It can have
different lists on its readers. We can take finitely
many input blocks, each a copy of the input gaps,
ordered separately in each region, with a common
block order on the readers of that region. Gaps
can have additional readings in other regions on
other tracks. No marks from before the start
are copied as debts. Old obligations are handled
by the prefix tracks and demands.

Here is the version of a lift needed for cuts.

* All actual calls have an original identity in H.
  Every original call is represented. Within each
  identity keep the table, sites, directions, set
  and bit data, placement flags and first lists on
  protected words. On a word allowed to shorten,
  each new first list can be a **prefix** of the
  former one. Keep the same payment index and
  an occurrence of the original payer, later in
  the calculation, for each internal payment.
  Keep external payments assigned to their
  original later steps.
* On each track take first occurrences over all
  copies of each old mark and over the representing
  pieces of each demanded unused position. This
  gives exactly the old incidences and order at
  **exit**. In particular a mark with a surviving
  reading has at least one occurrence on that
  track. Individual copies can have fewer readings,
  never an extra one. Keep all actual marks
  individually. Each reading stays in the old
  region. A requested piece can be a common
  filling with the original set and bit data.
* Keep cuts confined to the specified end
  regions. Other regions on that track precede
  the end region. It can be empty on output.
  We can require the word to be cut at the end
  of the desired part there, even if this is
  after all needed positions. Over the unrestricted
  **input** to a lift keep the initial region lists
  with their indicated expansions. Any removal
  of a terminal part starts with a permitted clip
  or stop in the calculation.

Here and below a list before a scan means the
first indices in its actual input, also beyond
any stop. Suppression can shorten that input.
For added payments we will need just the lists
at the [end reservations](end_calls.md#residual-lemma).
They too are prefixes of the original **input**
lists. We need not preserve their old length.
[The union argument](cut_bound.md) uses the
longest available prefix on each word.

Lifts compose. Project unused pieces and marks
by firsts twice. Every old comparison of first
positions is retained. In particular an old
position earlier than a mark is earlier, by
some representative, than **every** surviving
copy of the mark. Projecting a piece uses all
its constituents with the same subdivision.
As in [the minimum rule](end_calls.md#minima-and-unfilled-pieces),
a repeated placement on these constituents has
its first position at their minimum. Later
occurrences cannot change the scan. A cut losing
the first occurrence loses all its later ones
on that word. A common piece can be reserved
at all its constituents in advance. No use
selects a mark itself as a gap.

### Combining different end regions

Suppose the terminal regions are among a finite
list of regions, each with a given group of tracks
ending in it. These groups are disjoint. In the
following construction we can also include regions
in which no track ends.

For each region i to be given priority, including
every end region, take a calculation in which i
alone keeps its cuts. On a track ending in j ≠ i
omit the **whole j region** there. Otherwise use
the old inputs. Omitting j means omitting that
terminal part on that track only, by section 1.
Keep its full readings on the other tracks not
ending in j. This gives an actual projection
of H, passing on the tracks where a whole
terminal region was omitted. We may now take
a lift of this projection within its regions.
When i has no end tracks the projection passes
throughout.

Combine these calculations with their separate
input blocks. On each region i put its own
calculation first. Give the other regions any
block order. On a track ending in i clip at
entry just after the **whole input of i's
calculation** in that region. This removes
exactly the parts omitted there for the other
calculations. The original uncut input blocks
exist even for a projection with omitted
readings. Indeed any expansion of its other
lists uses copies of the original blocks, and
the omitted list can be put back in the block
until the entry clip. Calls inside the different
calculations can now run successively. Every
further cut on this track is within that first
part of i. The other calculations have no
placement there or beyond it on the track.

Each calculation sees its own orders and its
own internal payments. On every priority region
the first positions come from its leading
calculation. On another region the earliest
whole calculation supplies them. All exterior
regions on the track are still in order. This
proves the lift assertions simultaneously.
This construction works also when a region
is on the way to a different end on some
other track. The independence used here is
of the **orders of whole blocks per region**,
not of different readers of a shared position.

## 3. Inserting at a surviving piece

We now work with **one** end region B on tracks S.
It starts with one or more copies of a gap, read on
all S in common order, with identical placement
data and the same additional region per reader
outside S. Call this the starting signature. All
tracks in L ⊆ S can end in B. On them B is the
last region. Put F = S ∖ L. B passes on F. All
other regions pass. In this statement and in
the count, a purely passing problem is allowed
to have L empty.

A direct placement in a starting gap of B is a
top key. Its contents on a track are all the
emissions at that placement there and their
descendants. They can be empty. The top keys
have a common order on S, up to taking prefixes.
Include any unused pieces on this line. We may
reserve pieces immediately to the left and
right of any top key. No later action other
than loss at a cut affects those reservations.
If a placement is lost on a track before its
use, its whole insertion there is absent. If
an event cuts through its insertion the left
reservation can survive without the right one.

We use the [interleaving construction](copy_regions.md#interleaving-at-top-keys).
For clarity, all the positions needed directly
in B in any prescribed finite top order can be
supplied in a single extra initial gap, first
there and last on every other region. Give
each position also its own original place in
its own input block. In B the extra gap wins,
outside B the original place wins, since the
outside regions in the signature agree. The
actual subdivisions on extra readers need
not be in the order wanted inside their own
blocks. They are all later. At a clip in B
on L the later original places in B are also
lost, or they still lose to the intended
earlier occurrence. If a whole top placement
is to be absent after a clip on L, both its
pieces there are lost. Thus the construction
works with the indicated prefix restrictions
as well. It includes the case of an arbitrary
number of unused pieces. Only finite orders
are prescribed.

### The insertion rule

A cut position c is an unused piece in B
with the starting signature except for possible
loss of readings on L. On S write S₀ for its
surviving tracks, so F ⊆ S₀. It must have a
reading in B on exactly S₀, with the original
additional regions and the required data. On
a track where it has been lost classify every
remaining position in B as earlier. We use
such c at a top key's edges or at the edges
of a returning gap. On each track on which
c survives compare with its actual place.

Let A and D be two lifts of H. Include c
in the demands through A. We can keep A
and insert D into the **first c** in A on
S₀, omitting all of B in D on S ∖ S₀.

Put the input blocks for D last in B and
first on all outside regions. Run A. On each
track in L make the agreed final clip of
A in B. This removes D's own B positions on
that track. Now put all the direct top
positions of D in order in separate subdivisions
of **all** pieces representing c. Also give
them their original positions in D's input.
On S₀ the first c wins. On F this uses the
fact that D's input follows A in B. On a
missing track the placement in B has no
reading. On each extra reader D's own
position wins by the signature and the order
of the blocks. Every other initial position
of D uses its original block. There is room
to keep a further piece for c. New names
of D use their own original subdivisions
as that calculation runs.

On the missing tracks D sees just its
projection of section 2. On each remaining
track the order of D's own positions is
unchanged through all of its scans. A cut
of D in B here can now remove a suffix of A.
It cannot remove any position before the
first c. In particular this is permissible
on L ∩ S₀, where D can itself stop inside
the insertion. On F there is no such cut.
The payment rule of section 1 applies to
D. All internal payments in A have already
been made. Follow each copy's assignments
for external payment.

To check the output on a track in S₀, A
still has at least its prefix preceding the
insertion. D supplies the full projection
of H in B there. On a track where c is
absent A retains its old output. On the
outside regions take the leading block's
projection. Taking firsts in each case
gives exactly the former order, including
positions requested before old marks. For
example, on L a position in A after c may
be gone. It then has the occurrence from
D at the proper place relative to the
other firsts. In general the union of
several initial segments of the same
first order, one of them complete, has
that first order. This proves the rule.

In particular a later reuse of the rule
can ask for **the old c** among the other
positions. Its representative may now be
somewhere else in B. No coincidence of
the winning pieces on different tracks,
or preservation of the path to c, is
needed.

## 4. Isolating one top key

Fix a top key K with some surviving contents.
Let U be the sequence before K, Z the sequence
after K, on the input line. This includes all
other direct placements with their whole
insertions. Put the unused bounding pieces
of K on their respective sides. Let

```text
S₁ = tracks in S retaining the left piece,
L₁ = tracks in S₁ losing the right piece.
```

F ⊆ S₁ and L₁ ⊆ L. Every retained position
inside K is on S₁. On a track of L₁ no later
position can remain in B. If an end falls
at a boundary it suffices to choose the
subdivision and the end together. For example
a terminal stop emitting nothing can keep the
left piece and lose the right. One can use
an empty list inside K on that track.

Construct an auxiliary history P from H by
these restrictions of B.

| Track | U | K | Z |
| --- | --- | --- | --- |
| Outside S₁ in S | omit | omit | omit |
| In L₁ | keep | keep through the end | omit |
| In S₁ ∖ L₁ but in L | keep | keep | omit |
| In F | keep | keep | keep |

On all outside regions keep the orders and
readings. Split the top positions in advance,
using one input gap for the placement at K.
In particular if the same input gap had other
uses, put the earlier and later pieces on the
proper sides. At the additional readings
outside S make the corresponding subdivisions
in the original order there. Use U and Z
as separate regions in P, omitting empty
lists where appropriate. U is on S₁, Z on
F. Write V for K's own region on S₁. The
position selected there has the corresponding
outside readings. All the other positions
on those tracks keep their old regions.

These are prefixes of the old calculation.
Where K disappears the retained prefix ends
before B. Where K passes on the way to a
later end we have omitted Z entirely on
that track. Thus the only possible cuts
in P are at K or within its new contents
on L₁. An original placement on an absent
piece still takes place, with its data.
This constructs P by section 1. In the
case of a cut through K one can clip
right after its call to the last required
child at K. All later cuts on that track
are then inside that child. If the last
position is a mark, or there is no such
child, no further shortening there is
needed. In particular **no condition on
the first new gap** of the list is used.

### Putting a lift of P back in H

Keep a complete copy of H. Give it priority
in all old exterior regions. In B put all
the top U and V of the added calculation
just before the original K, in that order,
after the original U. Put all of its Z
**after the whole original B**. Use
section 3 to interleave these top positions.
In the exterior regions one can use
separate input copies for any required
blocks of P. For example the copies of
a subdivided gap of a P block use the
corresponding subdivisions of the original
gap in its own input block, preserving every
exterior order. In B the top positions have
the independently indicated order.

Run the original H first. At its ends
on L this leaves exactly the indicated
U,V,Z readings for the new input.

* If the left piece of K did not survive,
  none of the new input in B survives there.
* Where it did survive, U and V are
  available. On L all the extra Z positions
  are beyond the end of H, even on a track
  that ended **later** than K. This is why
  shortening the new Z on that track does
  not require cutting off the end of H.
* On F all three are available.

Use disjoint positions adjacent to the
left reservation, on its inner side. If
the prefix ends just there one can keep
the new positions in this very subdivision.
The terminal clip of H can always be made
before the added Z, including for an end
at the very end of B. No position is selected
in H merely on account of its later use.

Now execute the lift of P. On L₁ it may
delete the old contents of K. All earlier
positions of H on that track are safe.
Elsewhere it makes no cut. Carry the old
output demands also in P through its stated
restrictions. The firsts of H's U, Z where
present, and exterior positions are still
in the old order. Every position of K on
a track on which it was present now has
its first occurrence from the new V.
There is no old position of Z to retain
on L₁. Thus we have a lift of H. Positions
in U or Z added on a given track only
exist where the old positions were also
present. Costs, internal and external
payments are as in sections 1–3.

It remains to supply the lift of P used
in the counting argument.

## 5. The supply at K

In P choose the time immediately after the call
at K, including the indicated initial clip of
its output on L₁. Use the input of the
[one-key rule](copy_regions.md#3-starting-again-just-after-one-call)
for the remaining history P₀. At this new start
keep the current gaps in U, Z and in each old
exterior region, in their actual orders. There
can be arbitrarily many. Each gap first emitted
at K on some tracks gives one separate middle
region there. Other readings of that gap can
be in U, Z or an exterior region, even at a
different placement of this very same call.
Keep the actual order of these middle regions
on each track. Remove the earlier marks for
this new start only.

On each track with a remaining cut, one of
the middle regions is terminal. All others
there pass. On a track already through its
last required position, where no further
cut is needed, use the actual list after
the clip. The future positions in P₀ are
just further subdivisions or are formed by
its own calls. A position in a residual gap
at the selected placement has already been
assigned to U or Z. In particular a cut
just in a residual after K would have retained
the right piece and would not require a
middle cut.

**Supply assertion.** Any lift of P₀ based on
finite block expansions at this new start
can be installed in a lift of H. In each middle
region its positions precede all surviving
occurrences with that origin from the other
copies. This last comparison is within each
track on which that origin is present.

**Proof.** First install it in P. Use the
[one-key supply](copy_regions.md#4-proof-at-one-key)
with the following explicit orders and clips.

1. Make complete copies of P. Use copy 0 first
   in V. In each other region put a separate
   group first, with a leading guard copy
   left undisturbed, then one copy for each
   input block required there by the lift
   of P₀. Use copy 0 last in all these
   other regions. The block orders can be
   different in different regions. The same
   actual copies are ordered on all of them.
2. At entry on L₁ clip V immediately after
   the input of copy 0. The other copies
   use the projection of P omitting V on
   L₁. They still have all U readings on
   these tracks. The P input here already
   omits Z on L₁. Run all these calculations
   with their actual assignments. Only
   copy 0 has further cuts on L₁. This
   is the combination of section 2.
3. From the supplying copies keep a spare
   initial part in each gap present at the
   chosen time. In U, Z and the other exterior
   regions its readings there persist. These
   areas pass. At K₀ keep an initial part
   of every fresh middle gap, **before** any
   placements in it by the suffix. On an
   end track keep this part even if the
   original end will first stop at the very
   start of that gap. The position is available
   by the initial clip at the new start.
   All further cuts there can retain a first
   piece, since they are within that gap.
   Use arbitrary ordered subdivisions in
   each of these reserved middle parts.
4. For each new input copy of a gap, use the
   spare piece from its chosen supplying
   copy for every required nonmiddle region.
   In a middle region use its subdivision
   in copy 0. Use all these as a common
   filling. In a nonmiddle region the chosen
   group wins even over copy 0. In a middle
   region copy 0 wins over every later
   V block. Where those blocks have lost
   their readings on L₁, copy 0 already
   supplies the correct reading. A gap with
   no readings is retained with its data.

Here a spare can be used even if a later
placement consumes a chosen portion of the
old gap. Split in advance and leave it free.
For a reading of a gap at a middle site that
will end inside that gap, use its very first
subdivision. If the end is to cut away a
whole gap in the initial clip, do not put
that reading in the input at the new start.
Thus an extra reading never has to be
invented on a cut track. Unwanted readings
of the middle supplies on exterior tracks
still lose by the block order.

Execute the lift of P₀. Any end cut is in
the terminal middle region on its track.
It may cut away the old contents of that
region in copy 0. Earlier regions and all
births at K preceding this last gap are
unaffected. There is no later old position
to keep on that track. A direct mark of K
is left in its original place in the list
of copy 0. There is no such mark **inside**
a fresh gap. In each middle region the
added lift supplies the old first order
before any surviving old contents. All
other regions have their guards. This
proves the first-order and nonappearance
assertions for P, including the old unused
positions by giving the corresponding
requests to the added lift. The supplying
copies made their own payments, also for
earlier births which are not in P₀.
The actual copies of the suffix keep
their assignments.

Finally use section 4. Where an old
position of H inside K survives the added
calculation, it is after its entire copy
in V. This gives the asserted comparison
also against the original H.

## 6. The supply at an interior return

We give a separate rule for an arbitrarily
deep gap v born during H. We require the
following properties.

* The gap has the starting signature, with
  positions inside B on **all S** when made
  and the original additional regions elsewhere.
  It need not be reached by the same sequence
  of placements on the different tracks.
* On each member of L the end is in v.
  Equivalently in the prefix tracing of
  section 1 we use v on that track just
  after its birth. It has an available left
  piece there. We can discard everything
  to its right and put an extra right piece
  beyond all uses of v, absent on L. On F
  both bounding pieces remain.

For L empty this is the usual return.
Choose the time just after the birth. On L
cut through v at this time. On S use regions

```text
A   [M]   C
```

inside B, before v, the single gap v and
after v respectively. C occurs only on F.
Keep all outside regions. At this time use
all residual and fresh gaps with their
actual orders, omitting the marks for the
new input only. The new calculation H₀ has
only M as a possible end region. Every
reading in A and C passes thereafter.
This is a restart in time, not the removal
of earlier debts.

**Supply assertion.** Any lift of H₀ using
block expansions at this start can be
installed in a lift of H. On each track
of S its M positions precede all surviving
copies of positions with origin M in the
supplying calculations.

**Proof.** Here are the details modifying
the [nested construction](copy_regions.md#5-proof-at-a-return).
Run a copy 0 of H. Use the insertion rule
at the left edge of v in it, then at the
left edge of v in the inserted copy, and
so on, up to copy c. Each is a new complete
H. The left piece has all S readings and
thus accepts this insertion. The new end on
each track in L is supplied by the new
copy. Earlier copies retain their A's,
including all positions up to the left
piece. Keep enough copies 1 through c−1
for the required A blocks, with 0 the
guard. Copy c is the central copy.

From now on insert at the **right** edge
of v in copy c, then at the right edge in
the newly inserted calculation, up to copy
e. These copies use the projection of H
omitting B entirely on L. Their own right
pieces of v therefore have exactly the F
readings in B. This follows either from the
insertion rule at each application, or
directly by using the F insertion and new
exterior blocks earlier than all the old
ones in their respective regions. These
calculations make no cut in the earlier
L parts. Use enough copies c+1 through
e−1 for the C blocks, with e the guard.
If C is empty these insertions may be
omitted. Reserve room for the added M
lift just **before** the old contents of
v in copy c, on all S.

For example c = 2, e = 4 gives on F

```text
A₀ A₁ A₂ | M₂ | A₃ M₃ A₄ M₄ C₄ C₃ C₂ M₁ C₁ M₀ C₀ .
```

On L the order through the new end is

```text
A₀ A₁ A₂ | M₂ .
```

There need not be any C here. In general
on F the order starts with A₀ through A_c,
then M_c. It continues with Aᵢ Mᵢ from c+1
through e, Cᵢ from e down to c, then Mᵢ Cᵢ
from c−1 down to 0. The L order is its
initial part through M_c. These orders
follow by induction on the insertions.

For each outside region add its own further
group, with a guard and enough whole H
copies. Put its group first there, preserving
the order of the other copies used at the
insertions. Give these new groups B positions
**after** the entire nested calculation.
On L use their projection omitting B, by
a clip retaining only the nested input in
that region. All their outside readings
remain intact. Run them as actual calculations.

For the new input use spare pieces in the
indicated A, C and outside blocks, taking
A in increasing copy order and C in
decreasing copy order. Use subdivisions
of the space reserved in M_c for M.
Take the common filling for each requested
copy of each gap. The A blocks win over
the A's of all the right copies, the C
blocks over the C's of all the left copies.
They each win over copy c on their own
side. The middle gap v has **no** reading
in A or C on any member of S. Its outside
readings lose to the leading outside groups.
Those groups have their B readings late on
F and absent on L. All supplying orders
therefore hold together even for a gap
with a reading in A and one in C. In
particular an A reading on L is supplied
by a left copy, never required of a right
one. Data for gaps with no readings are
retained as in section 5.

Execute the new lift on these positions.
Clipping through its M on L can discard
the former M_c there. Its first occurrences
supply all the M orders. Leading guards
supply the old A, C and outside orders.
For example an old mark with one reading
in A and another in M can have an early
reading from each of two calculations.
No mark born by the restart time is inside
the gap M on S. Carry the output requests
through the supplying calculations and the
new lift, taking firsts as in section 5.
The old order results on every track.
The supplying calculations have run with
their payments, including every payment for
a mark born before the start of H₀. The
lift of H₀ has the original assignments
for its own births. This proves the claim.

### The role of the two pieces

A left piece that survived a stop can take
a copy that stops once more, losing an old
ending on that track. A right piece can give
a copy with no readings on *that* part of
the stopped word. Neither use requires a
placement at a deleted position. On another
word both pieces may survive. We keep the
whole call at each use. Copying just one
of its fresh gaps would not account for its
other placements or obligations.

## 7. Checks

Run `python3 -B cut_copies.py`. The
[program](cut_copies.py) executes scans
at preassigned subdivisions and checks
the results after actual stops. Repeated
placements of the same index have a
single first effect. It uses distinct
tables by reader, with the same table in
the original and all copies on that reader.

* Seed 210066 uses 500 one-key tests on
  seven words. They include ends before K,
  at K and after K, as well as passing
  words and a further exterior reading.
  A second stop can be inside the gap
  made at the first. The program checks
  154,812 first lists, 83,986 payment
  comparisons on words and 3,500 final
  orders. It encounters 8,404 stops.
* Seed 210067 uses 500 returns at depths
  one to five on six words. The two ends
  use the left insertions. The other B
  readings also use right insertions.
  Some gaps are on opposite sides on
  different tracks. The program checks
  200,712 first lists, 134,788 payment
  comparisons and 3,000 final orders.
  It encounters 22,820 stops.

There are 3,501 tests in which the first
new suffix mark must precede all remaining
stock marks with that origin on the word.
The comparison counts include repeated
use of the same table. These are finite
examples of the two supply constructions,
without costs, joins or implementation of
the general induction.
