# Keeping an unwanted reading until it can be removed

**Lemma for review.** This is the finite calculation used in
[the common erasure argument](common.md). It combines the
[passing closure with restoration](restore.md) and the
[calculation in two directions](loops.md). The earlier
orders test on the readers passing at a site is unnecessary
in this calculation. The proof below concerns words. The
application to order five, with its hypotheses, is separate.

A stopped call can give a name a position where we want it
on some tracks and an unwanted reading on other tracks.
One way to remove the latter is to give two names the same
future filling. Only the first reading on each track survives.
Instead of requiring a second name at the time of the stop,
record how early the rescuing reading needs to be. We use
only prefixes. This also lets us transfer whole calculations
between descriptions without agreeing on the internal trees
used by the passing closure.

## 1. What a position promises

Take n tracks. A word reads each shared name at most once,
in its own order, with one endpoint. Use the [finite
table steps](insertion.md#3-read-an-operation-by-a-finite-table)
in an ordinary interval of [the preparation](dense.md#prepare-the-empty-probes).
The empty probe passes with the common word already handled.
An ordinary stop gives b. We may split a name in a common
order, delete it, or identify names by taking their first
positions. A prefix ending at b is a permitted weakening.
The number of placed indices per step is bounded by nk
for a table with k indices. A passing step passes on all
tracks.

Use a finite [diagram with ordered positions](faces.md#2-ordered-positions-with-bounded-nesting).
Each top-level entry is a fixed line or a set of keys
increasing on all its readers, with a finite pattern of
children for each colour, allowed to nest to bounded height.
On each track the top-level entries themselves have fixed
order. A terminal line has rational positions in (0,1).
A **route** gives the top-level entry and the choices of
keys and children down to the terminal line. It ends at the
line, before the scalar on the line. Include colours and
ties. A route is relative to this **base** diagram. The
passing calculation can further subdivide terminal lines.
All these subdivisions inherit the same route.

Two kinds of demands are permitted in a finite display.

* An exact point is a name with its indicated readings,
  one per track of its support. Other tracks do not read it.
* An **offer** is a copy of a name with one tied primary
  position on the readers T of its line. On each remaining
  track specify either absence or a prefix of the base routes
  there. In the latter case the copy can have an additional
  reading. If present, that reading must follow **all
  displayed primary positions** within that prefix on that
  track. Count all readings of exact points as primary.
  We call this condition a liability. Never ask to locate
  this additional reading more precisely. In particular two
  liabilities need no mutual comparison.

An offer has nonempty T. All offers used below are on
fixed lines or on lines within the new top-level key sets
of section 4. Prefixes can end at a whole top-level entry,
strictly before an offer's key in such a set, or just
after a specified line at the same key. The last case is
used only on a track with that line. Include everything
earlier on that track. Where the offer's key is mentioned
use the **same shared key instance**, not just its colour.
These tests are finite on the joint types of the positions
involved.

The promise is simultaneous for **every finite disjoint
display**. Distinct demands cannot share a scalar on one
actual line even across different tracks. Multiple demands
at a key with children are allowed. Comparisons on a line
are made only on that instance. The assertion concerns
the resulting orders, with no measuring scale in the
actual words. Unlisted names can be dropped.

### Using offers

The following is one extra point rule. Pick at most n
disjoint offers and optionally one exact available point.
Take the first **primary** position on each track with
any. For every liability of every chosen offer require
such a position on its track and require its route to lie
in the specified prefix. Then admit the exact resulting
point. Omit empty results.

Indeed, identify all these names. Every possible additional
reading loses. The requirement must hold even on a track
where the extra reading would sometimes be absent. One
can first combine any number of exact points by ordinary
minima. One offer per winning track suffices, since all
other offers can be deleted and the same winners still
meet the remaining conditions. This explains the bound
n, including for a group originally presented with more
copies. No other rule can treat an unused offer as a
point. In particular a placement must be exact.

## 2. Passing closure with this rule

Write Pass for the [restoration calculation](restore.md),
starting at the terminal lines of the base. Keep its
ordinary block at a root, its point rules, two edge
rules, splits and gaps. Add the point rule above at
**bare root** positions for the offers. Its optional
exact premise can have positions anywhere. Compute the
least closure. Only one new kind of finite comparison
is needed. Root routes are retained throughout. The
[height bound](restore.md#finite-height) is unchanged.

Here are the precise two directions that we need.

1. For a finite disjoint demand from Pass there is a finite
   construction from a disjoint display of base points
   and offers. It uses the rule above, ordinary minima,
   copying and deletion and passing steps. It preserves
   the stated per-track orders and the base route of each
   reading.
2. Conversely every such finite construction, starting
   with a disjoint base display, is represented in Pass,
   with the orders and routes of its exact outputs.
   Unused bare offers can be kept in reserve. In particular
   an offer used as a winner on all its readers can retain
   one tied bare position there until used in a later step.

We call a construction in these assertions a script. All
its active points are exact. Unused offers are passive.
A script only selects active points for a passing step.
Positions produced by such a step inherit the route of
the placement of their first emission on each track.
Splitting and minima have the same inheritance property.
This also explains why a comparison against a route prefix
suffices after an arbitrary number of passing steps.

### Proof

For the first assertion use the [backwards display
proof](restore.md#5-proof-of-the-simultaneous-assertion).
At the base include each required offer itself, counting
its primary on every reader of its line, with its late
inequalities. This is a joint demand of the assumed form.
Expand the new rule alongside the other point proofs.
It has disjoint active and bare premises and each winning
coordinate has a unique parent. Lifting a comparison to
fresh keys and positions preserves the new rule, since
all the route comparisons including equalities to keys
are preserved.

For clarity consider the extra inequalities during the
backwards proof. A removed nonbare key is replaced by the
resources for its witnessing selection and edge proofs,
at strictly smaller admission stages. Its trigger has a
displayed primary ancestor on the same base route, on
each of its readers. This includes a trigger obtained
with the new rule. On firing, any surviving old offer
required to lie beyond that route therefore lies beyond
the new positions. A following separator can replace
later bare copies only in a generated slot. These copies
keep their base route. They are generated copies, never
reserved base offers. If an edge proof replaces its
distinguished seed by a full position in a descendant
on the same readers, that change too is within one base
route. At the distinguished generated position there
is still a unique seed origin. The new rule cannot
supply a second origin there, since its direct offer
premises are bare on **root** lines only. A moved
coordinate in the optional exact premise retains its
order against all the other primaries in that proof
and its route. Thus both the point comparisons and
the late inequalities still hold.

The other generated supplies in that induction are
actual outputs of passing steps. Their additional
readings can be retained as actual positions until
the prescribed minima with their shadows. There is
no uncertainty from the base offers in those outputs.
Before any use in a passing step the new point rule
has already resolved all offer liabilities of its
inputs. Thus expanding the display proof gives the
stated script. This argument uses the simultaneous
reservation of all comparisons for an edge, even when
they straddle an ancestor key.

For the second assertion run the [concrete passing
construction](faces.md#5-covering-a-concrete-passing-step)
with the [restoration choice of splits and gaps](restore.md#6-coverage).
Keep all passive positions at their reserved bare keys.
Activating at a different bare position uses a small
interval avoiding them. Ordinary copies use distinct
nearby bare positions. At a use of the new rule the
active premise and these bare positions are disjoint.
The table of prefix comparisons is unchanged by any
subdivisions. Apply the rule directly. A winning offer
keeps its bare tie on the readers where it wins. Other
steps may refine sites, as in that construction. This
proves the assertions. For n = 0 use the empty family.

### Transport

As a consequence we can move a script to new base data
by moving its finite starting display. Preserve the order
on each track and the routes under the indicated change
of base. Exact inputs require exact copies. An offer
can be replaced by several whose primaries partition
its old primaries. Use the whole group at the old use
of that offer. Check **all** new liabilities against
the mapped winners there. If necessary drop nonwinning
offers as above. This preserves all later active words
by induction on the script, since orders of indices,
first emissions and all decisions at a scan are unchanged.
In particular a test that asks only for the orders,
supports and base locations of selected names transfers.
One need not transfer the graphs of the auxiliary
passing closure or require two different projections
to subdivide their lines in the same way.


## 3. A path at one marked site

Fix the ordinary base R, a set S of readers, a nonempty
subset L and the other readers F of S. Use the [two lines
of a mark](latest.md#2-where-positions-go-when-a-stop-disagrees).
The current pair is B on S and H just after B on F.
B is final on L. Its gap has no intervening entry.
Omit H if F is empty. There is an offer on B for S
and one on H for F. Neither has any other reading in S.
On each track outside S both have the same specification
c of absence or a liability through one entry of R on
that track. Call c the control. It is finite data,
independent of the number of previous calls. The first
pair can also be supplied by the initial points of
[the application](common.md#3-making-the-initial-offers).

### One production

Take Pass on the base including earlier records and
the current pair. Test a bounded selection of exact
placements with a single distinguished placement x,
the same name and index on all of S. It must be on B
on each such track, last among the selected readings
on B there, hence last on L. No comparison of scalar
numbers **between** these tracks is required. On
outside tracks x can have any allowed positions.
Require the following.

* All events pass except possibly at x on L.
* At x one name w is first emitted on every track in S.
  Clip L just after w and use endpoint b. Keep the
  whole list on F.

For each other name v first emitted at x on a nonempty
T after clipping, make a line on T. Keep the indicated
order separately on each track. Put a new pair for w
between the side names before w and those after w.
The whole insertion goes between the incoming B and H,
or after B on L. The two lists left behind by this step
are its **record**.

```text
+     incoming B, followed by side names before w
−     side names after w, followed by incoming H
```

On L there is only the first list. The same line can
occur on different sides on different tracks. Give it
an offer with primary T. For each other track where v
was first emitted elsewhere, set its liability through
the **whole old top-level entry** of that first emission.
Everywhere else require absence. Use the same rule for
w outside S to obtain the new control d. On F both
new lines for w are in the stated order and on L only
the new B is present. Do not add any other exact point
or require any extra witness for a side name. Keep all
old base data. Passing closure is recomputed as needed.

### Joint soundness on a finite path

Take an arbitrary finite request for the old and new
base resources. By section 2 expand the chosen selection
into a script. On each old top-level entry put **all**
its starting positions later than the retained demand
in that entry, keeping the script's comparisons. For
a fixed line use later scalars. For a set of keys use
a final interval of keys with the required colours,
keeping equal keys equal and all its children together.
Every entry has the same direction for all of its
readers. This is why top-level entries, not arbitrary
intervals of the tracks, are used. Apply the old
joint promise to the combined request.

Run the script and activate once on the selected
placements. The passive names can be left untouched.
On L any stop or clip is after every retained primary.
Split the output for v into all its requested copies.
Use the B copies of w before the H copies and clip L
between them. If a cut needs a copy to mark it one
may reserve an extra and delete it afterwards.

On a track where v has a liability the actual extra
reading was in its recorded old entry, after all
retained primaries there. If that entry was B it was
before x on this track, and the new lines are outside
its prefix. If it was H or a later entry, the new
positions on that track precede the extra reading too.
For an outside track there are no new primary positions.
These are exactly the new required inequalities.
A cut may drop a liability altogether.

For an old liability whose prefix now includes the
insertion, its old prefix included B. The trigger
on that track descended from a primary on B of the
combined request. Consequently its replacements
still precede that liability whenever it survives.
All other required old comparisons persist. This
proves the joint promise by induction. This proof is
also valid with extra disjoint marked regions, under
the ordering conditions in [the application](common.md#4-the-projection-argument).

### Graph of possible steps

Treat the first consumption separately, since the
initial H can already occur in R. Thereafter remove
the current pair from the base D and remember a gap
and the control c. No retained datum requires an
occurrence on this pair. Older prefixes ending after
the gap still include any positions inserted into it.

At each possible control a insert a temporary pair
of that control into D. Draw an edge `a → b′` in G(D)
if some production passes the test and gives b′.
Use the pair hypothetically only in this test. To
execute a production that pair must actually be
supplied. Adding records in the gap preserves every
edge. Use section 2 with the old display embedded,
ignoring the added records. Replace the tested pair
by the new pair of the specified control. All its
liabilities are on R outside S. Old prefix tests on
old positions are preserved. In particular any path
can pause after a prefix for more insertions and resume
when its control is restored. The old incoming pair
has become part of another record. The new current
pair replaces it in the remaining tests.

Let U be the strongly connected component of the
entrance control in G(D), that is, the controls
reachable from it and able to reach it. We have
walks between any two controls in U using only
witnesses on D. Call them connectors. A path staying
in U can use later edges enabled by earlier records
as well. We now give a single finite description
covering **all** such paths.


## 4. Two lists for one component

Insert two independent sets of keys in the gap, the
+ list, then the current pair, then the − list. Each
list increases in the order **read** on its tracks.
The − list therefore reverses time. Its tracks are F.
Both sets use one common finite palette. When the
palette is empty omit both lists.

A colour specifies a production's incoming and outgoing
control in U, the two record lists with their supports
and orders, and for each side name the following data
on each additional track. Remember absence or the
entry of D, incoming B, incoming H, earlier +, or
earlier − at which that name first appeared. Do not
store earlier key indices. No recursion on colours
is involved in this data. At a + key expose only the
+ list of this colour. At a − key expose only the −
list. The primary offer on the incoming line of each
list has the incoming control. For a side name take
one offer per nonempty sign of its primary set, tied
on just that part. In particular a reader with the
other sign becomes an additional track of this offer.

Use the following table for the **end of the prefix**
on an additional track. Here `< key` ends just before
the current key on that list, excluding even its B.
A line at the key includes the entire line.

| Original reading | + offer | − offer |
|---|---|---|
| Absent | absent | absent |
| Entry of D | that entry | that entry |
| Incoming B | B at the key | whole + |
| Incoming H | whole − | H at the key |
| Earlier + | + before the key | whole + |
| Earlier − | whole − | whole − |
| Primary on the other sign | whole − | whole + |

There is no entry about H or − on a track without
those readings. On a track not using the new lists
only D and absence can occur. A prefix through D is
taken in the whole resulting layout on that track.

Compute the least palette as follows. For each control
in U put its temporary pair between the two lists with
the colours already admitted. Run Pass and try all
productions with this input control and output also
in U. Classify the additional first emissions by the
entries just given. Admit the resulting colours for
both lists at the next stage. All guards use earlier
stages. The possible colours are finite in number.
The lists of a colour are bounded by the table and
the number of entries of D is fixed in this calculation.

### Every physical path is covered

First regard a finite path within U as uncompressed.
Keep each record's actual lines as separate entries.
Give the two halves of each record fresh keys in the
two lists, increasing in time on + and decreasing on −.
Keep all D positions and transfer the current pair.
Use the same scalar orders within each half. Inductively
each colour is admitted. To verify this, transfer a
script for the next selection by section 2.

Indeed, at the use of an offer now split across the two
lists take both corresponding offers. Their intended
primaries are exactly the old primaries. A winner on a
track of the other half precedes or equals that half's
primary, so is within the cross prefix of the table.
For any other liability, a position through the end
of the old first-emission line maps within the prefix
in the table. In particular an earlier + line is at
a strictly smaller + key. A reading at the incoming
B or H on the exposed sign keeps that line at its
own key. These facts hold also for positions inserted
into the gap since the offer was produced. An earlier
+ line remains earlier, while a prefix ending on the
reverse side includes the intervening gap. Thus all
old uses still work. The selection retains the same
base entry classes and order per track. This gives
the next colour at a finite stage, proving the
induction. The same transport works for scripts at
the end of the path.

### Every finite demand can be met on one path

We prove a relative assertion. Given D and an actual
entrance pair of a control in U, every finite base
display on the enlarged diagram can be obtained by
an elementary path staying in U, ending at **any**
specified control in U. All comparisons and prefix
promises hold on that one path. Use induction on
the palette stage. At stage zero use a connector.
Old D demands are retained and the final pair is
supplied, including when the connector has length zero.

For each admitted colour keep its first enabling
comparison. Its script uses finitely many older
base demands. By the preceding stage it can be run
after a finite path using earlier colours, with the
right incoming control. Fix this **enabling prefix**
and the resulting activation. A prefix may be empty.
More precisely, a proof by stages can keep track
of the record giving each requested line. The proof
below places every requested key at its own event,
with the sign indicated, and D and the final pair
retain their roles. Thus earlier + and earlier −
in the comparison are realized by lines of the
respective signs in the enabling prefix. To run
its script on that path, count any hidden primary
from the opposite side as an extra reading. The
prefix inequalities proved at the preceding stage
make these uses safe. Equivalently use the finite
display constructed below before erasing those
hidden readings. The necessary comparison is one
of exact active positions, obtained after the
indicated minima.

Count each requested key once, however many positions
it supplies. Schedule one event per key.

1. Do the + events in increasing key order. Put each
   enabling prefix immediately before its event.
2. After all + events run the enabling prefixes of
   **all** − events.
3. Do the − events in decreasing key order.

Use connectors as needed between these pieces to
reach each required control, also at entry and exit.
The waiting rule of section 3 makes every activation
legal. In particular a − activation still has the
witness from its own earlier prefix, with the current
pair restored. Its witness need not use any other
displayed event. When applying induction on stages,
a colour already known at an earlier stage uses
its own first witness.

Request the physical copies for an exposed line at
its event, in their indicated order. A call made for
one sign can also emit the same names on the other
sign. Use those opposite readings as **unwanted**.
There is no second visible demand at this event
for that other sign. Distinct requested scalars at
the key therefore remain disjoint on the actual
lines, even for a name tied across directions.

Here is the verification of all inequalities.

* The old D entries and the current pair keep their
  required positions. Extra readings in D or at the
  exposed incoming line follow the demanded primary
  positions through that entry or line by section 3.
  The incoming offers themselves have the indicated
  control.
* At a + event its hidden − positions, including
  incoming H, are later **in reading order** than
  every displayed − event. At a − event its hidden
  + positions, including B, are later than all the
  displayed + events. This proves also the cross
  row of the table.
* For a + event an earlier + reading from its
  enabling prefix is after every displayed + key
  smaller than its own. An earlier − reading from
  that prefix is after the entire displayed − list
  in reading order.
* For a − event its prefix is after all displayed +
  events in time, and before **every** displayed −
  event in time. Hence its earlier + and earlier −
  readings are later on their respective tracks
  than all displayed positions on those lists.

Here, an actual additional reading of an offer
specified by a prefix need not occur in the entry
naming that prefix. Section 3 bounds it from below
in the reading order. If necessary include in the
physical demand the primary positions used to make
these comparisons. For example a prefix end on an
earlier line protects every displayed position
preceding or on that line, whether or not the line
itself is requested. Absence is harmless. This
proves the table and the joint assertion.

Two stronger shortcuts would fail already with two
events. On + an earlier + reading in the first
enabling prefix can precede the second displayed B,
so it cannot protect the whole + list. If the
second − event in time puts its prefix immediately
before itself, a − reading there can precede the
first event's H in reading order. It cannot protect
the entire − list. The common cut in step 2 is used
precisely here.


### Why a later guard remains a finite test

In the preceding reverse construction one needs a
little more than numerical correctness for one set
of supplies. A script using the compact data must
also give a script on the uncompressed base of
the witnessing path. Here is that stronger statement.

Replace each requested signed offer by its actual
unsplit offer at the assigned event. On its hidden
readers the extra **primary** is strictly after
the intended winner at the use of the offer, by
the cross row just proved. Include that primary
when applying the point rule on the physical path.
It therefore changes no winner. For each actual
liability of the unsplit offer the mapped winner
is within its **uncompressed route prefix**.
Indeed in the two earlier-record cases the enabling
record is itself beyond the displayed keys specified
in the table, in the direction being checked. In
the incoming case it is either the very same line or
the corresponding unexposed line beyond that list.
For D the entry is unchanged. Thus the point rule
itself succeeds, without needing to guess the actual
location of any additional reading. This proves the
stronger statement by induction on the script. It
is simultaneous with the stage induction above.
The paths and their guards can all be calculated
relative to D with its promised resources, before
implementing D itself.

## 5. Exits and the bound on components

Keep the saturated + and − lists as two new entries
of D, with the gap between them. Use any final
control in U for the current pair. We can stop here
or take one production as in section 3 to a control
outside U. Keep that single record with its fixed
lines and the resulting control. Additional readings
on the new lists now give prefixes through **whole
entries**, as for any single production on a fixed
base. This is sound by moving its complete selection
past the retained keys as in section 3. In projecting
a physical path into this description it only enlarges
the permitted prefixes. All old commitments keep
their original, possibly finer, prefix tests.

Repeat. Let m ≥ 1 be the number of possible controls
on R outside S. At most

```text
m (m² + 1)
```

component calculations occur on a branch. Indeed the
graph at the beginning of each calculation contains
all earlier edges by script transport ignoring new
entries. It also contains the last exit edge, since
that edge could be used even before the single record
was added. There are at most m² strict increases. While
unchanged, the exits go strictly forward among the
strongly connected components. There are at most m
of these. Every calculation has finite branching.

For coverage use a concrete path up to its first exit
from U. Section 4 transfers that path and the next
guard. Take the indicated exit and continue. For
soundness, a finite demand after an exit requires only
a finite earlier demand including the exit script.
Section 4 meets these together. Repeating backwards
through the boundedly many components proves the
claim for the entire construction. An initial pair
with no consumption needs no component calculation.

## 6. Checks

Run [offers.py](offers.py) with `python3 -B`. Seed 211222
gives 270 layouts with one to six records, one stopped
reader, two passing readers, an outside reader and
three possible side names. It compares the displayed
prefix with the original line and with actual positions
in a two-phase schedule. It tests 40,661 cases, including
2,667 cross readings, with 327,934 forward and 431,880
reverse comparisons. The two shortcuts of section 4
give 7,963 and 2,050 failures respectively. A separate
one-track minimum check tests 9,477 choices of optional
readings. It finds 75 safe configurations and 276 with
a possible failure.

These checks exercise the prefix table and the minimum
rule. They do not implement the saturation or establish
the proof. The [typed tests](common.py) exercise the
application. No Lean or independent review is claimed.
