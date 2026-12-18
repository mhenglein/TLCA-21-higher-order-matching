# Supplying copies outside a repeated gap

**A lemma for passing word calculations.** Two readings of
a mark may be inside one gap. A later gap can be inside
it on both those words but much earlier on a third one.
[Moving just that gap can spoil a call](suffix_copies.md#7-checks-and-an-extra-reader).
We use additional copies of **whole portions of the words**
to supply the other readings. The number of portions
needed at a return will not depend on the depth of the
return.

This note proves the construction. [Counting the
representatives](outside_words.md) applies it to a
computable sufficient bound on simultaneous local
returns at the order-four target J, with order-five
unknowns. These are ordinary arguments for
[issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).
The assumptions about passing, entry gaps and marks
are important.

## 1. Input in regions

Use a finite history H of passing
[ordinary calls](bounded_choices.md#5-scans-and-the-second-finite-test)
on fixed words, with no cutting and no emissions on the
empty probes. A free front reserve can be supplied at
entry. Sets, historical bits, types and directions are
as in the [first-payment test](payment_roots.md#1-setting-and-two-earlier-lemmas).
Keep a passive record of every mark, even after
payment. Its actual payment does not affect any
of the first lists.

A gap has a single position per ordered word on
which it occurs. Its label records its ordered
readers, set incidences, costs and any other finite
data for placement, excluding positions. A placement
acts on all its readings. The order of subdivision
of one gap is common on its readers. Only first
indices emit, with a separate list per reader.
A new gap or mark has only its first emission on
each word. We use physical placements, even if
several carry the same index. In these proofs we
can retain redundant placements and separate old
pieces. After a construction they can be thinned
by the [first and union rule](bounded_choices.md#placing-indices-and-paying-marks).

At a new start use a finite list of regions.
Each word is a concatenation of distinct regions,
in its own order. In one region each word there
has a fixed finite list of input gaps. A gap
can occur in different regions on different
words. A region can have different contents on
different readers, including different orders.
In this input we need just the gaps. We do not
duplicate debts born before the new start.

Allow the following expansion of this input.

* Take N complete copies, giving distinct identities
  to the gaps in the different copies.
* In each region concatenate the N copies in a
  chosen order, **the same on all readers of this
  region**. Different regions can choose different
  orders. Keep the copies' former contents and
  orders internally. Keep the label of each gap.
  Ordinary subdivisions remain available.

One can expand an expansion by taking its copies
as groups. There is always an unchanged input
as an ordered sublist. A new reading of any
site stays in the region of its triggering
placement on that reader. Old gaps do not change
region. At initial entry one may use one region
per gap. Any expansion is then possible by
ordinary subdivisions of those gaps. An interior
start with more than one gap in a region needs
the supply proof below.

### What a change of history must preserve

Call a new calculation on an expanded input a
lift of H with the following properties.

1. Each new ordinary occurrence is assigned to an
   occurrence of H of the same passing profile,
   including its sites, first lists, set and bit
   data. Every original occurrence is represented.
   A mark uses an occurrence of its actual later
   payer, with the original index. An external
   payment stays assigned to the same later
   step. For a suffix, only marks born in that
   suffix have to be paid in this way.
2. Keep any finite demand for separate unused
   positions of the old output gaps together
   with all the passive marks. An unused position
   may be represented by several separate pieces
   of its original label, with the same future
   filling. Use **all** occurrences of each old
   mark at the corresponding site of the new
   calls. Read the first for each identity on
   each word. The resulting order must be the
   old one on that word. Each representative
   reading stays in the original region.
   The marks themselves are kept individually for
   payment. An old position preceding a mark now
   has its first reading before **every** copy of
   that mark.

Demands can include extra pieces and be subdivided
as needed. Use one such simultaneous finite demand,
not separate realizations for different comparisons.
If a computation produces a family of lifts for
arbitrary demands, keep the same bounds independent
of those demands. In particular the later calculation
using these positions can be fixed in advance.

Lifts compose. Use the second property on all pieces
representing a previous demand, then take minima
again. The order of the first occurrences is
preserved. The same argument preserves a previously
chosen list of representatives for a group. For
each old mark y, one representative x on the list
had some occurrence no later on each required word.
On each such word the first new occurrence of that
witness is still no later than any image of y.
The witnesses may differ between words. The
**representative identity** x may not.

Independent lifts can be put together on a common
expansion by concatenating their supplies separately
in each region. Give each calculation its own
input copies. Its placements and new sites are
unaffected by the others. Run them successively.
Order of first occurrences is preserved on taking
minima over the calculations. On any one region
one can give the entire leading part to a specified
calculation.

For placing at a collection of pieces we use
[the common filling convention](move_copies.md#5-passing-on-the-old-calculation).
Use the same subdivision and indices at all
constituents. On each word the earliest constituent
wins. Later repetitions do not change a first
list or emit a new name there. Taking unions
of the same label preserves membership, bits
and the placement flag. Hence the projected
selected order and labels suffice to execute
an actual call. This is a statement about
positions of gaps, not permission to identify
different marks as a single physical site.

## 2. A central region

Choose a region B read on F. Throughout this note
F is nonempty. In B require just a list of copies
of a gap, read there on **all F** in common order.
They have the same label and the same region on
each of their additional readers outside F.
There is no other gap in B. Call this label
and the list of additional regions the signature.
Other regions are unrestricted.

In H the placements made directly in these
starting gaps in B are the top keys. They have
a common order on F. Include any desired unused
positions on that line as well. At each direct
placement keep the block of its emissions with
all their descendants, separately on each
reader. This block can be empty. The contents
inside a block need not have the same order, or
even the same sites, on different readers.

We use two elementary ways to realize copies
of H.

### Interleaving at top keys

Take any finite interleaving of the top keys of
several copies. The order in each copy is preserved.
In all the other regions take whole copies in any
specified order per region. These requirements
admit a lift, even when a top placement has
additional readings outside F.

Indeed give each copy an input block for all its
positions **outside B**. Put these blocks in the
requested orders and **after** an extra input block
in B. Put that extra block last in every other
region. In its B take a single gap and distribute
all the interleaved top positions in order.
For each such position also take its own place
in the copy's own input. On F the extra block
wins. On every additional reader the copy's own
place wins, since the additional regions agree.
Noncentral initial positions just use the copy's
own block. In particular they cannot have a reading
in B. This gives the requested first positions
even before taking firsts of repeated indices.

Execute each copy in its own chronological
order, using its own newly made gaps for its
later placements. The common filling convention
and induction over the calls give the original
profiles, the internal orders in all blocks and
all internal payments. A later call which used
a gap from an earlier call receives exactly its
old order relative to all the other positions
in its copy. Include any unused positions in
the same way. The two lift properties follow.
The order of interleaving need not be the order
in which the copies run.

### Inserting a whole calculation in a returning gap

Suppose there is a physical gap v in the current
output. It occurs inside B on **all F** and has
the same signature. In particular its additional
readings are in the same specified regions as
the additional readings of the starting gaps of B.
Use a fresh input block last in B and first in
every other region. Fit every top position of a
copy of H, in order, in any empty piece of v.
Also take each top position at its own place in
the fresh input block. On F the piece in v wins.
Elsewhere the fresh input wins, even over the old
v, since it is in a new earlier block of the
correct region. All other input positions use
that fresh block. Replay as before. A returned
gap at the same site of this copy is a **new**
gap.

These constructions work for the current full
calculation too, including copies already made.
Its expanded input still satisfies the central
condition. A site for this purpose is physical.
After the common placements there is only one
first emission of the new site on each reader.
It can therefore be used in another insertion.

The three-reader order change in
[the simple replay](suffix_copies.md#7-checks-and-an-extra-reader)
illustrates why we keep the additional regions.
If the third reading of v and the third reading
of the old gap lie in different regions, the
second construction is not justified just by
equality of the sets of readers.

## 3. Starting again just after one call

Use one of the following cuts. Here a time cut
only chooses where to start a new calculation.
No word is shortened.

* **One key.** Hold one top placement K and
  start immediately after the call that made
  it. On the readers F split B into the part L
  strictly before K, one region per fresh gap
  read at K on its readers there, and the part R
  strictly after K. Keep the actual orders of the
  fresh gaps on each word. Drop the marks for
  this new input only. The regions for the
  fresh gaps are called the middle regions.
* **One return.** Hold a gap v as in section 2
  made inside B and start immediately after
  its birth. On each reader in F split B into
  L before v, a middle region just for v and R
  after v. No bound on the path to v, and no
  agreement of those paths, is required.

In either case the input at the cut consists of
the actual residual pieces and fresh gaps then
present. Use the old regions elsewhere, with
their current contents. In L and R keep their
current gap lists as well, not just the old
top keys. Subdivisions at any earlier placements
have already separated these pieces. At a
single key no two new emissions of the call
contain one another. Thus on each reader each
residual piece has one region. On another
reader it can have an entirely different one.
L and R are each just one new region on F,
even at a deep return. There are no new regions
on readers outside F.

A chosen middle region is again a central one,
on the subset of F reading its gap there. The
other readings of this gap, if any, now belong
to its other specified regions. At one key,
a gap read by some other member of F at **another**
placement has that reading in L or R.

Let H₀ denote the suffix after the cut with
this input. Keep only its own births. In
particular a call paying an earlier mark
can still use the original placements, without
that payment.

**Supply lemma.** A lift of H₀, using any
finite expansion at this new start, can be
included in a lift of H. All its readings in
the middle regions use initial pieces of the
corresponding gaps in one central copy. On F
the L positions used by this lift precede every
one of these middle positions and the R
positions follow them. The following stronger
statements concern **marks**.

1. At one key there is a central top key K₀.
   Copies of marks originally read at K either
   occur there, or after its whole block on that
   word. Those at K₀ born after the cut come
   first in their respective middle gaps in
   the new lift of H₀, before the old contents.
   L remains strictly before K₀ and R strictly
   after, for all copies.
2. At a return there are two unused pieces in
   one copy of v, bounding a middle interval on
   all F. Each copy of a reading originally in
   the middle is there or later. Each copy of
   an R reading is later. An L reading can be
   before or later, never in the middle. The
   added lift of H₀ has its exact L, middle
   and R assignments relative to these two
   pieces, and in the middle it precedes all
   other copies there.

The assertions are about particular readings,
not about placing an entire mark on just one
side on every word. The leading L and R in
the added lift refer to the new region names
in H₀. Its outside regions can have arbitrarily
many gaps.

## 4. Proof at one key

Make a finite collection of copies of **the
whole H**, called the supplying copies. Run
them by interleaving as in section 2. As well
as making the actual calls and payments, keep
a spare piece of every gap that existed at the
cut, before any use of it in the suffix. Each
gap then was available throughout its empty
interior. For the spare piece one may simply
reserve the initial part. This includes unused
subdivisions for positions which appear on
several readers. A piece represented by a
common filling is reserved at all its
constituents.

Use the following orders. For this case the
independent parts are L, R, and the old regions
other than B.

* In B put all the L keys first. Next come
  the K keys, one per copy, starting with K₀.
  Then come all the R keys. In L order the
  copies as whole L blocks. Do so separately
  in R, and in each other independent part.
  The unused top pieces obey the same order.
* Give each independent part a disjoint group
  of copies. In that part place its group first.
  Use a complete guard copy at the start of
  that group and then one copy for each input
  block demanded there at the new start. The
  guard copy is left intact. Other groups come
  later there. Use a separate copy for K₀,
  last in **every** independent part.
* Give the input copies needed in each middle
  region disjoint initial subdivisions of the
  appropriate fresh gap at K₀, in their order
  for that region. Each such region has only
  this one gap. Use the actual fresh site
  of that copy, so all its readings on other
  words must be accounted for.

Take an input gap d at the cut and a requested
copy of it in the expansion for H₀. Use the
following common filling. For every independent
part in which it occurs, take d's spare piece
from the supplying copy for its required block
there. If d occurs in a middle region, include
the assigned subdivision there as well. On an
independent part the proper supplying copy wins
over all extraneous readings. On a middle
reader the piece at K₀ wins over all later K
keys. In particular if the gap was emitted
elsewhere on another reader, its reading
there from the K₀ copy is **late** in its
independent part. It cannot spoil a first
position there. The same reasoning works
when several gaps are in different orders
within an independent part. The copy order
there is common and the lists in a block are
copies of the actual lists at the cut.

All the pieces needed in different requests
can be disjoint. In a group there is one
supplying copy per requested block, with
different input gaps already separate. The
initial subdivisions at K₀ are private to each
input copy. If d has no ordered readings, keep
its label by using an unused piece from a
supplying copy. Use a further subdivision
if necessary. This proves that the entire
expanded input of H₀ is available by projections
in one physical calculation.

Execute the prescribed lift of H₀ on those
pieces. Placements and emissions are as required
by the common filling convention. No one
of these added calls has to produce a mark
from before the cut. The copies that supplied
the pieces have **already** executed all of H,
including every such birth and its actual
payment within H. The mark orders in assertion
1 of the supply lemma follow from the order
of K keys and the initial pieces at K₀.
Section 6 checks the final projection.

## 5. Proof at a return

Merely making copies with their B keys in
order need not separate the parts inside
a single key. We use the insertion into a
return instead.

Write the portion of H on a reader of F as

```text
L   [M]   R
```

inside B. Here M is the entire content of v,
including its subsequent placements. Reserve
spare pieces at the cut as above. Number the
copies of H in order of construction.

1. Start with copy 0. Insert copy 1 into v of
   copy 0 at the **left** edge, that is,
   before all the contents of M₀. Insert
   copy 2 at the left edge of v of copy 1,
   and continue to copy c. Keep enough copies
   1 through c−1 to supply all the L blocks.
   L₀ is the guard for L. Copy c will be
   central.
2. Insert copy c+1 at the **right** edge of
   v of copy c, after all the contents of M_c.
   Insert the next at the right edge of v of
   that last copy. Continue to e with enough
   copies c+1 through e−1 for the R blocks.
   R_e is the guard for R.
3. Use section 2 at every insertion, with
   each new input block first in all old
   regions other than B and last in B. These
   insertions are possible because of equality
   of signatures. Keep the copy c gap free
   just before M_c and just after M_c,
   **before** the right insertions. These
   are the two bounding pieces. Reserve room
   between them before the old M_c as well.

For example c = 2 and e = 4 give the following
order on every reader of F. The bars denote
the bounding pieces, excluding the new
room for the moment.

```text
L₀ L₁ L₂ | M₂ | L₃ M₃ L₄ M₄ R₄ R₃ R₂ M₁ R₁ M₀ R₀
```

In general the order starts with
`L₀ … L_c`, the central interval, then
`L_{c+1} M_{c+1} … L_e M_e`,
then `R_e … R_c`, then
`M_{c−1} R_{c−1} … M₀ R₀`.
This follows by one insertion at a time.
The old filling of a gap at the cut can be
left separate from these insertions.

Give each old region other than B its own
further group of copies as in section 4.
Their B blocks are wholly **after** this
entire arrangement. This uses disjoint input
copies with the appropriate orders on the
regions. On each old outside region put its
own group first, with a guard, before all
the other copies. Keep the previous relative
order used for the insertions.

Now use the requested order of input blocks
in each region.

* For L take the spare pieces in L₁ through
  L_{c−1}. For R use the corresponding
  R_{e−1} down to R_{c+1}.
* For the middle take ordered subdivisions
  of the space left just before M_c between
  the two bounding pieces, in the actual
  returning gap of copy c.
* For every old outside region use its own
  group, omitting the guard, just as for an
  independent part in section 4.

Use all the indicated physical pieces for
each requested input gap copy. Here are the
comparisons for unwanted readings.

* Every L supply is before the L of any
  right copy, the L of the centre and the
  later B blocks. Conversely every R supply
  is before the R of the centre or of any
  left copy and before the later B blocks.
* Every middle supply precedes all other
  copies of M. In this case the sole middle
  gap v occurs there on all F, with any
  additional readings only in old outside
  regions.
* On old outside regions the chosen group
  wins even over the extra readings in the
  nested insertions. All later B blocks are
  after the entire required part on F.

This verifies the joint input of H₀, including
the case of a gap in L on one reader and R on
another. The guard of each independent part
has its old contents before these supplies
on that part. Execute the specified lift of
H₀. Assertion 2 follows from the displayed
order. The two bounding pieces remain
available, with the same signature on the
original B and its old outside regions.

## 6. Final projection and use

We check the lift of **H**, including old
marks which had already been born at the cut.

Carry any requested unused final positions
through every supplying copy of H. At the
cut all old positions still available are
pieces of the cut gaps. A final position of
H is either such a further subdivision or
in a gap born in the suffix. Request the
same final positions in the lift of H₀.
Use common fillings for the union of the
representing pieces. The added calculation
uses only reserved space and has the
corresponding region of H₀ on each word.

On each old outside region, and in L and R,
the first readings of the final positions
and passive marks in that part come from
its guard copy, with the old order. This
is true also for positions in gaps born
after the cut, by inheritance from the
first trigger. At a return some L copies
can fall after the middle, but the first L
copy still lies before every middle and R
copy there. The first R copy is after the
central interval. At one key the first
readings of marks born at K are from K₀.
The middle gaps and those marks are still
in the old relative order on each word.

In each middle region the first readings of
the requested positions and the suffix marks
come from the added lift of H₀. All of its
middle positions precede the old contents
of that region, and every original demand
there is represented. There is no pre-cut
mark **in** that region. The lift property
for H₀ gives the old first order inside it.
Thus the merged first order is exactly that
of H. All constituents of a common position
have the right label. In particular this
projection need not assume a cut retained a
payment for an unused piece. The calculation
here is passing throughout.

The first property of section 1 follows
from the same property in each supplying
copy and the lift of H₀. Its new obligations
had their original payments in the suffix
or above the interval. Use the original
external payment of each new mark. Continuing
on the projected positions through actual
cuts and bounded joins is justified by the
[projection and expansion argument](move_copies.md#5-passing-on-the-old-calculation).
This proves the supply lemma.

The construction does not require an unbounded
supply of *starting* regions. With a bound a
on the fresh gaps in one call, a new start
adds at most a+2 regions on an affected word
at one key, or three at a return. On every
word outside F it adds none. The contents of
these regions can be arbitrarily long. The
[counting proof](outside_words.md#3-the-count)
uses just the number of regions on the words
outside the current centre.

A calculation on the expanded input by itself
is not asserted to be a solution. The supplies
for it have their own obligations. This is why
each supplying copy runs the entire calculation
and why the next proof must also bound the
representatives of those copies.

## 7. Checks

Run `python3 -B copy_regions.py`. The [program](copy_regions.py)
checks the insertion formula for 276 choices
of c,e. For each form of the supply lemma it
generates 1,000 layouts on three to seven words,
with up to six requested copies of the new
input. It chooses separate orders of the blocks
in each region. It constructs the unwanted
positions on each reader as well, takes the
first and checks the exact order of the
requested copies. It checks the final order
using the guard or the centre for an old suffix
site per gap. The tests use seeds 210060
and 210061.

| Supply | Input readings checked | Of these in gaps spanning L and R | Final firsts |
|---|---:|---:|---:|
| One key | 178,708 | 41,211 | 50,696 |
| One return | 152,140 | 39,747 | 44,085 |

These controls concern the ordering lemma. They
do not infer a word table from a lambda term.
See also the [checks for the count](outside_words.md#5-checks).
