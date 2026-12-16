# Restoring a shared position after a passing call

**Ordinary theorem for review.** The [passing closure](faces.md)
can be computed without an order test. This includes arbitrarily
many passing operations and repeated calls to a continuation
inside its own arguments. A name common to all readers of a
site may have readings at other sites. The earlier requirement
of a free name is removed.

At `J = λg.g (λx.x)` this gives a computable sufficient bound
on simultaneous local returns for prepared order-five inputs
with a common erasure before and no noninitial stops in the
remaining ordinary intervals. The finite exceptional steps
can still have arbitrary stops. Here we prove a closure
lemma for passing steps. Using it at repeated stops is a
further question.

### Idea

One old position can give two new positions on all the old
readers in opposite orders. If both positions can be restored
to the old one, take two copies. Each reader uses whichever
copy comes first. This splits the readers permanently into
two smaller groups. If the restorable positions all agree
in order, read the gaps between them. The other positions
either lose a reader or cannot yet restore the old one.
A finite directed graph counts how often the last case
can happen without losing a reader.

Restoration must work even if a call needs other positions
on opposite sides of the old one. We prepare that whole
comparison, including a copy just beyond the position
to be used. We prove the comparisons for any finite
number of restorations simultaneously.

## 1. Setting

Use [the conventions and operations](faces.md#1-the-test).
The one atom o has order one, arrows have order
`max(1+domain order, range order)`, and equality is αβη
conversion with capture-free substitution. J has order
four. The unknown has order at most five and can use
its parameters arbitrarily often. For q ≥ 1 requests
before for `g I`, assume a common tuple d on erasing
g to `λu.b`. The r inside requests want p. The solution
cannot write g or p. Use the auxiliary h only through the
[inside-only test and implementation](source.md).

Take n tracked words of distinct names with endpoints.
Each name is given one future filling on all its readers.
We may split a name into adjacent copies, delete by I
and identify several names by a common filling. The
last action keeps the first position per reader.
Use the [finite operation tables](insertion.md#3-read-an-operation-by-a-finite-table).
Select at most nk disjoint placements for a table with k
indices. In this lemma every track passes throughout.
Only first emissions matter, and the common initial
word is already accounted for by the front reserve.

Start with any finite diagram as in [the nested
description](faces.md#2-ordered-positions-with-bounded-nesting).
A slot is an ordered list of keys with the admitted
colours dense in each open interval. A bare key is
one position. A nonbare key gives a specified finite
group of child slots ordered separately on each
reader. The keys themselves increase on every reader.
An initial terminal line is called a root slot.
Slots made at or below those lines are generated
slots. A point has a single coordinate on each
reader of its support. Different points can use
the same nonbare key but never the same bare position.
A type records the finite paths, colours and weak
orders of the keys at each shared instance. The
input promises every finite disjoint family of
its point types. Use the same finite comparisons,
extensions and outside regions as in the nested
description.

**Conclusion of the lemma.** We can compute one
such diagram covering every finite passing run.
Every finite disjoint demand in the answer can be
realized by a single passing run from the input.
A tie may split in representing a run. No new tie
is required between formerly distinct sites.

## 2. Labels for whole groups

At a generated slot with readers S, a position
tied throughout S will be called full. For a
full point the only additional readings are
on tracks outside S. Record for each such track
either absence or the **outside region** containing
its reading. This is the label of the point.
It records neither the precise keys in these
regions nor their comparisons.

Recall the partition. Along the path to the
slot, at each fixed key take separately the
two open intervals of keys on its sides and
the other children there. Keep the other
top-level entries separate as well. These
regions all admit displacing a finite comparison
to the right within the region. If we descend
to another child with the **same S**, no new
regions on readers outside S appear. The finite
set of labels stays exactly the same. This
also holds if the order of two children on
the S tracks is reversed.

Give a generated slot a **seed label** t.
Its physical supply in a finite display has
a tie throughout S. It has one extra reading
on each outside track listed by t and no
other readings. Each extra reading must be
later than all the displayed positions of
the indicated region on that track. It need
not itself belong to the displayed region.
For example if a name is wanted in two gaps,
the physical copy used for the second gap
can have an unwanted reading just before
that gap on a reader of the first. The
label of this reading specifies the earlier
interval of keys in the parent. The required
inequality is precisely the one in [the
display proof](faces.md#4-why-the-promises-are-simultaneous).

Here are all the ways to assign a seed label.

* For an ordinary block the child for v
  takes its additional readings from the
  colour, using the indicated regions.
* For a gap block do the same, with each
  other gap's reading of v assigned to the
  earlier or later interval of the parent,
  according to the gap order.
* For a split, in addition to a specified
  common outside label, each child has
  the other child as its region on the
  readers of that child.

For a child with the same S, only the
first sort of additional reading is possible.
In particular its label belongs to the same
finite set as the parent's. A seed is an
input for the point proofs. Its unwanted
readings must still be dealt with. A label
alone grants **no** point.

## 3. Which calls can be replayed?

Maintain a graph on the labels for each
generated slot kind, including its path
of colours and child identifiers. A slot
starts with its inherited graph, empty at
a change of reader set or a new child of
a root. Use the following additional edges.

1. Whenever a proved point is full at a bare
   key of this slot and has label c, allow
   `t → c` from the seed.
2. Take a proved passing selection with its
   trigger full at a bare key in the slot,
   of label c. For each name first emitted
   there on **all S**, with other first
   readings of label d, allow `c → d`.

Both rules require genuine available points
before the addition. They make no assumption
that a hypothetical label is usable in a
comparison. Keep one earlier proof for an edge
when it is used in admitting a colour. Inherited
edges use their original proofs at the indicated
ancestor slots.

### Meaning of an edge

Suppose a call has just given a full position
of the source label, possibly **inside later
children on the same S**. We can use an edge
to obtain a full position at the very same
place on S of the destination label, with
the required outside readings sufficiently
late. The place on S can be inside a group
of several new outputs. We prove this in
section 5 with the precise ordering of the
outside readings. For now use graph reachability
only to define the finite calculation.

## 4. Adding the colours

Use the [point rules and the initial types](faces.md#3-colours-and-inferences).
In particular P allows minima and any one
individual output of a passing selection at
its inherited coordinates. At a root slot
always allow the ordinary block. At a
generated slot where the trigger is not full
use the ordinary block too. Every child
there has strictly fewer readers.

For a full trigger of label c at a generated
slot choose a subgraph G of the proved graph,
containing the inherited edges and the edges
`t → c` and `c → d` for all its full outputs.
Let U consist of the labels reachable from t
which also reach t, including t itself. Store
G in the colour. Call a name at this site
**returning** if it is full there and its
label belongs to U.

* If two returning names occur in opposite
  orders on two readers, allow a split by
  the first of the two names on each reader.
  Give the two groups the common outside
  label c. Indeed both names can return to c
  since `t → c` is present. In the [split
  point rule](faces.md#using-the-keys) require
  a shadow with precisely this outside label.
* Otherwise the returning names have one
  order on all S. Use them as the separators
  of the gap construction, including the
  possibility of none. Make a colour for
  each nonempty gap with its lists and
  outside regions. For the point rule
  crossing several gaps keep the same
  underlying gap description and G. In
  particular the name used in a child of
  one gap can occur in a different gap
  on another reader.
* A child of a gap on **all S** has a
  label d outside U. Give it seed label d
  and inherited graph G. Every other child
  strictly decreases the number of readers
  and starts a new graph.

The data of a returning name outside S
are still needed when we represent actual
outputs. They will come from a passing
point inference at a bare key, just as for
a single individual output.

### Finite height

Between two losses of readers let m be
the number of possible labels, including
absence everywhere. Suppose the current
inherited graph is H. Use the positive
integer

```text
(m² − |H|) m + |Reach_H(t)| ,
```

where the first cardinality counts edges
and reachability includes a path of length
zero. At a descent keeping S the new graph
G contains H. If it strictly increases, the
first summand decreases by at least m and
the second can increase by at most m−1.
Otherwise d is reachable from t and t
is not reachable from d. The new reachable
set is a proper subset. Thus there are at
most `m(m²+1)` slots on this stretch.

At a strict loss of readers compute the
new finite label set from the bounded
path already constructed. Branching is
bounded by the tables. There are at most
n−1 losses on a nonempty path. Equivalently
enumerate potential slot kinds from the
top down, allowing the finite choices of
labels, graphs and lists with these strict
decreases. This tree is finite. Inside it
compute the least closure of colours, point
types and edges, taking premises from the
preceding stage. Use a slot kind only after
its ancestors have been admitted. Choosing
a proved subgraph G avoids a negative
premise about edges still to be found.
All tests are finite.

## 5. Proof of the simultaneous assertion

Use the [backwards construction of displays](faces.md#building-the-display-backwards).
A finite display requests input points at bare
root keys and copies of physical supplies at
bare generated keys. For a generated copy
count its position on all the readers of its
slot. Include the ancestors of all positions.
The assertion is that every such disjoint
display can be supplied, with all the late
inequalities of section 2. From such a display
the point proofs go through by taking minima
with the indicated shadows and performing the
passing inferences. In particular the shadow
of a split must carry c so that it can win
on exactly the listed outside tracks.

The induction measure is the finite multiset
of first admission stages of the new nonbare
keys. At each step take a key x with no
nonbare descendants and no later new nonbare
key of its own slot. Remove x and the demands
in its children. All new keys requested for
the following comparisons have strictly
smaller stages than x. For the main activation
at x this is the choice of its first witnessing
selection. For the edges in G this follows
from the earlier proofs required at admission.
An inherited proof dates from before the
ancestor colour which recorded that edge.

Only two new tasks arise.

* At a split return each of the two chosen
  full outputs to c, taking a path in G.
  An empty path is allowed.
* At gap j with a following separator return
  that separator to **t**, the current seed
  label. We must supply the later bare copies
  of the slot. With no following separator
  leave them alone.

Fix the paths and a sequential order for
all their edges, keeping the order on each
path. In a split either path can go first.

### Reserving comparisons

Use the original proof of each edge at the
slot where it was proved. Call this the old
slot. It is either the current slot or an
ancestor on the same S. Its proof has a
distinguished bare position r. For the
first edge rule this is the position of the
conclusion point. For the second it is the
trigger of its selection. Expand the point
proofs to a finite display, with r identified.

Insert these demands in the smaller display.
Keep the path to the old slot fixed. The
following choices can all be made together.

1. Within that slot identify the location
   of the main activation. It is a bare
   trigger if the slots agree. Otherwise
   it is inside one held key of the old
   slot. Put the old proof's keys earlier
   than r before that location, and its
   keys later than r after it. Put r just
   beyond the location, before the later
   keys of its proof. When the location is
   a held key, the **whole** key lies
   between the two groups. Use fresh keys
   apart from the held path. Every other
   reading on S of this proof retains its
   order relative to the distinguished
   place if r moves to a full position
   inside the main activation.
2. In every region on the outside tracks
   choose disjoint open portions **after**
   all the remaining original demands.
   From left to right give them to the
   edge proofs in **reverse order of use**,
   then to the main activation. In each
   portion realize that comparison's keys,
   colours and orders. These are the very
   same outside regions for all the edges.
   A region also read on S is wholly to
   one side of the old slot on each such
   track. Moving keys in it does not
   change their order relative to r.
3. For the main activation maintain the
   earlier and later inequalities of the
   [basic construction](faces.md#building-the-display-backwards).
   In particular any additional reading
   in the earlier interval of its own
   slot must follow all the original
   displayed positions there. Extra
   positions of the edge proofs are
   private. Their order relative to
   that reading is immaterial.

The induction hypothesis now supplies the
whole smaller display. Demand the point
proofs for the main activation and fire it.
The edge proofs have their own unused
resources. Positions before and after
a distinguished place can belong to the
**same** name or proof. They were reserved
together, with all their earlier keys.
Treating them as independently obtainable
on the two sides would not suffice.

### Using the second edge rule

Let the current physical position have
the source label. Its additional readings
are later on each indicated track than
the points in this edge's portion. This
is true of a full output of the main
activation, by the choice of portions.
For later edges it follows inductively.

Produce the entire reserved selection of
the edge proof. Identify its trigger with
the current physical name. The current
position wins on S. The reserved trigger
wins on all its additional tracks since
the labels agree and the comparison there
was reserved earlier in space. The first
part of the ordering argument leaves all
selected orders unchanged. Thus the step
passes everywhere with exactly the same
first emissions as in its witness. Keep the
chosen full output. It occupies the current
position throughout S. Its additional first
readings are at the indicated positions in
this edge's portion. All are later than
the next edge's portion in the same region
and later than every relevant original
demand. This proves the induction for this
kind of edge.

### Using the first edge rule

In this case we must transfer an entire
point proof from the seed of the old slot.
The following detail avoids assuming that
an arbitrary point can be obtained from
its label.

In the finite proof of a point full at a
bare generated key r, its readings there
descend from **one** physical copy of the
seed at r. Indeed minima and individual
passing inferences inherit each winning
coordinate. At the block rules the new
bare readings come from the indicated
child copies and the outside readings
come from the shadow. Distinct copies
in a disjoint proof do not share a bare
key. Hence all the readings at r have
one origin. There is no other physical
input there. Expand all inferences
before making this observation, using
disjoint extensions for hidden premises.

Replace that input of the proof by the
current physical name of the same seed
label. Its position on S is now the
current place. Every other primary input
on S is on the same side of this place
as it was of r, by the reserved comparison.
The replacement's outside readings are
later than all the primary positions
needed in their respective regions by
this proof. They therefore lose the
same comparisons in the point rules
as the original unwanted readings.
More explicitly, the first use of this
seed is as a physical copy combined
with its shadow, possibly also with
copies from other gaps or a split.
Any unwanted reading there must lose
to a displayed coordinate in its label's
region. The replacement satisfies that
inequality. Subsequent steps use the
corrected point with exact coordinates.

Other seed inequalities used in this proof
also persist. The only primary position
moved is at r. If the old slot is an
ancestor, the move is to an earlier
key's interior. If it is the current
slot, r again moves earlier. No required
upper bound on a displayed reading gets
harder. Thus the whole point proof still
applies. Its result has the required full
position and its additional readings are
in this edge's portion as claimed.

### Restoring the display

All edge steps pass. They use only their
own reserved copies and the current name
being moved through the path. In particular
the other output of a split is still
available when its path is due. On S the
two resulting names retain their respective
orders. On outside tracks their readings
are later than all relevant original demands,
with precisely the common label c. They
therefore supply the two split children
with the late readings required in section 2.

In the gap case the restored separator has
label t. Split it for the remaining bare
positions in this slot, keeping their order.
One may simply take these restored copies
in place of the old ones. Their outside
readings have exactly the seed obligations
and are later than every original demand
in those regions. They might be **earlier**
than the old copies' unwanted readings,
which is harmless. On S this moves the
remaining list just after the indicated
gap and before any later gap. Thus even
the last exposed key stays before the
deferred suffix.

The other children are supplied by the
main activation as in the basic proof.
Their unwanted readings on additional
tracks are after the original demands
in the indicated regions. Earlier gap
readings are after the displayed left
part, and later gap readings are after
the displayed right part. Every old
obligation on S still holds at the new
positions, which replace a displayed
trigger or move earlier. This proves
the display assertion. By the point
proofs it proves the joint promise for
the saturated diagram.

## 6. Coverage

Use the [concrete-step argument](faces.md#5-covering-a-concrete-passing-step).
At a full trigger the actual comparison
provides the required point and edge
premises. Use any graph as in section 4.
If two returning names conflict, make
the split representation first, using
an upper copy of the actual trigger for
its shadow. The seed labels in the new
slots account for c on the outside and
the later reading on the other group.
This preserves **one** name with one
filling. Each such preliminary edit
strictly refines a partition of readers
of a selected placement. Repeat the
comparison with those new positions.

For aligned returning names take one
bare key per returning name and the
nonempty gap keys in the natural order.
Every other name has the exact gap
point rule or an ordinary block rule.
Use the upper copies of the original
selection for their shadows. On returning
names use the individual passing inference
at the chosen bare key, keeping all
other first readings at upper choices.
Take minima over the different sites
of one emitted name. Thus **additional**
readings of returning names have also
been accounted for. No returning name
has been thrown away merely because
it could be used for restoration.

All these choices are admitted in the
least closure. Only finitely many
refinements are needed for each actual
step. There is no global bound being
assumed on the number of steps. This
proves coverage and the lemma.

## 7. A case with no free separator

Use `S = o → o` for the unary type here,
`C = S → S → o` and `Y = S → S → C → o`.
Their orders are 2,3,4 respectively.
Write function composition from the outside
in and use b′ for an argument distinct
from the spare b.

```text
        y a b′ c                   e u v
q       c I (a ∘ b′)               g (λp.u (v p))
t       c I (a ∘ b′)               v p
s       c I (b′ ∘ a)               v p
r′      c a I                       u p
l       c b′ I                      u p
```

At slot 2 the t,s readers give opposite
orders. At a different site slot 1 supplies
a on r′ and b′ on l. Both names have
outside readings. The [old test](faces.md#1-the-test)
fails. In a slot for t,s the two labels
of interest are an additional reading on
r′ and one on l, both in the first argument
region of e. A call can consume a name
of the second label at slot 2 and use
a first slot there on r′, giving a full
a of the first label.

Take any three orders L,M,H of the same
nonempty set of open unary names, written
as compositions. The following is a term
body with y,e as parameters.

```text
y M I (λu₂ v₂.
  y L v₂ (λu₁ v₁.
    y (v₁ ∘ H) I (λu₀ v₀.
      e (u₀ ∘ u₁ ∘ u₂) v₀)))
```

The innermost call makes the original
position. The middle call has its two
children in opposite orders on t and s.
The outer call restores the second child's
outside label. On t,s the open readings
are respectively `L M H` and `M L H`
up to identities. On r′ they are `H L M`.
On l the word is empty. Thus first readings
give precisely L,M,H and the empty word.
Dropping the outer call and substituting
`u₂ = I, v₂ = M` instead would expose M
on l. This checks the effect of restoration
on the outside reader. The example does
not require that every solution have this
particular form.

All abstractions in [the program](restore.py)
use distinct variable objects. Abstracting
over y,e and the open unary inputs has
order five. The identity fillings give
`g I` on q and p on all the inside rows.

### A comparison straddling the place

The program also tests the edge replay
with three indices. Write `Z = λx.b` and
let f be the one new unary name. Use a
track with the following supply for the
case requiring 1 before 2.

```text
y f c = c (λx.c I f I) Z I .
```

Use `c Z (λx.c I f I) I` for 2 before 1.
Both passing orders emit f at 2 and
the wrong first index stops. Put the
1 placement on opposite sides of a
whole held interval on different tracks.
Use a virtual 2 just beyond it. The
actual 2 can be anywhere inside it.

On an outside reader with an incoming
reading take `c I (λx.c I I a) Z` where
a is f for an outgoing reading and I
otherwise. Use `c I I a` when there
is no incoming reading. Take 3 in the
same outside region as the virtual
2, after it but before the current
physical reading of 2. The earlier
copy of 2 is necessary on an incoming
track. Without it, 3 arrives first
and the scan stops. These tests use
actual probe terms. The input layouts
to their scans are finite word data.

## 8. Consequence and checks

Apply [the finite-interval decision](faces.md#7-from-passing-closure-to-a-return-bound)
using this lemma in place of its tested
passing closure. Thus with one common
erasure and **no noninitial ordinary
stops** there is a computable sufficient
bound. On failure use zero. On success
print a witness, implement all auxiliary
operations and use the [closing and pure
inhabitation checks](source.md#bound-in-the-original-rules).
For long ground head depth D and maximum
M ≥ 1 of tests from one row to one child,
the sufficient bound in the original
rules is `(q+r) M^D`. Printing on success
is after the finite decision.

Run [restore.py](restore.py) with `python3 -B`.
It checks 25 typed probes and 495 terms
in 1,980 open words, all 495 failed short
edits, 255 closed rows by two evaluators
and 51 packed equations at J. On all graphs
through three labels it checks 13,954
choices of seed, trigger and successor
with their corresponding mandatory edges.
They give 3,488 strict descents and 10,466
returns. With seed 211220 it checks 96
probe entries and 2,160 transfers across
16,156 track comparisons. Omitting the
upper copy fails on 5,324 incoming cases.

These are bounded checks of terms, transfers
and the height calculation. They neither
implement the full closure nor verify the
proof in Lean. Independent review is needed.
Repeated stops with conflicting passing
orders and different erasures before are
outside the theorem here.
