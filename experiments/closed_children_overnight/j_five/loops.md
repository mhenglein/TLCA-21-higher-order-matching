# Several earlier choices at the same return

**Ordinary decision argument for review.** At the fixed target
`J = λg.g (λx.x)` consider an order-five unknown and any finite
prepared list of requests. Assume a common erasure before, and
the following test in ordinary intervals.

> At each placement the lists of first emissions of the readers
> **passing there** extend to one order on their union.

Then there is a computable sufficient bound on simultaneous
local returns. There is **no condition involving the order of
a stopping list**. A step can introduce several names at the same
stop and use several earlier sites on other inputs. Their
number is limited by the input tables. In particular the
[one-choice condition](latest.md#1-setting-and-exact-tests)
is removed.

The issue is simultaneous choice. Consider two readers of a
sequence of calls in opposite orders. A later choice of a call
can help the first reader and hurt the second. Section 8 gives
typed examples. Instead of choosing one best call, we find
parts of the sequence that can be repeated. In each such part
we make two copies of each request, allowing one activation
to serve several copies. The first copy supplies forward
positions, the second supplies reverse positions. A separate
placement of the earlier calls that **enable** an activation
is essential. Simply scheduling each complete witness just
before its activation can fail on the reverse positions.

## 1. Scope and preliminary reductions

One atom o has order one. The order of an arrow is
`max(1+domain order, range order)`. Use αβη conversion,
long forms and simultaneous capture-free substitution.
J has order four. The unknown has order at most five,
with unrestricted use of its parameters. The q ≥ 1 before
tests ask for `g I` and give the same long tuple d on
replacing g by `λu.b`. There are r inside inputs asking for p.
The spare is b. Neither g nor p can be written by the answer.
Check the inside list alone and implement the auxiliary h
(b before, p inside) as in the [source construction](source.md).

Here is the part of the earlier argument we use.

1. Use the [finite starts and exact insertion operations](insertion.md).
   Each track has a word on shared unary names and an endpoint
   b or p. Keep first occurrences. Split a name into adjacent
   copies on all readers, delete by identity, or identify
   several names by giving them the same future filling.
   The last operation takes a minimum per track. Prefixes
   ending at b can be used as weakenings.
2. Use the [preparation of ordinary intervals](dense.md#prepare-the-empty-probes).
   In an ordinary interval n ≤ r tracks are fixed. For a table
   with k indices at most nk old copies are selected and
   assigned indices. A reader scans from left to right.
   A selected copy is consumed. At a first index use the
   probe at the extended list, emitting only first appearances
   of fresh names. A stop cuts off the suffix and gives b.
   The common initial emissions are handled by the first
   reserve. The test above is the [first test](latest.md#1-setting-and-exact-tests)
   alone. Enumerate the bounded layouts, allowing a partition
   of readers at each placement into tied sites. Apply the test
   at each site. No comparison between different sites is needed.
3. [Trace the last retained positions](turns.md#2-count-splits-of-the-marks-as-well-as-losses)
   on the tracks that stop. Clip through these marks. Sites
   have one parent, even if the same name also occurs at another
   site. Marked groups can split and a mark's tied readers can
   decrease. At most `n(n−1)+max(0,n−1)` actions change them.
   In a stable part between these changes a marked site, called
   a centre, has fixed readers S. A nonempty subset L of S is
   marked there. The other readers F pass at this site.
   A consumption there must first emit the same successor w
   there on all of S. Clip L after w. The remaining names
   emitted there are its side names.
4. We use [finite diagrams](runs.md#1-finite-descriptions-with-dense-sets-of-keys).
   An ordinary line carries rational positions in (0,1).
   A shared key set carries a dense order with each of finitely
   many colours dense. Each key of a colour gives a specified
   finite list of actual lines per track, possibly empty.
   Tracks read keys of a shared set in increasing order.
   A point means one name, with one position per reader.
   A type specifies its lines, colours, weak orders of keys
   per set and weak orders of numbers per actual line. Distinct
   points may share a key but may not share a number on any
   one actual line. A diagram promises every finite disjoint
   family of the given types together. The closure P uses
   minima and individual outputs of passing steps at inherited
   positions. It is effective by [finite comparison](runs.md#operations-on-these-descriptions).
   When several outputs must be represented, the pass test
   permits common subdivisions at unmarked sites.

We give the new calculation for a stable part. The bounded
changes and individual steps outside these parts are unchanged.

## 2. An elementary path

Use [the two halves and the lines of a centre](latest.md#2-where-positions-go-when-a-stop-disagrees).
The base R includes all ordinary positions and the initial
upper lines H₀. Use each centre separately with R. Its current
pair consists of a line B on S and a line H immediately after
it on F only. B is final on L. There is a point tied on B on
S and a point tied on H on F, absent on L. Each has the same
type C of additional readings **outside S** on R. Omit empty
points throughout. C can be empty or can specify correlated
readings in R. It need not itself be an available point of R.

Use exactly the [bounded production comparison](latest.md#3-what-can-one-record-promise)
through the production shadow requirement, dropping the
one-choice test and the subsequent latest-line rule.

* Select from P on the old diagram with this pair. The
  trigger x has a tie on B throughout S, greatest among
  selected numbers on B. It is last on L. Every selected
  reading passes except possibly x on L. Apply the table,
  following w and clipping as above.
* For each side name v, let T be its nonempty set of first
  emissions at x, after the clip. Its **additional** readings
  are its first emissions elsewhere, at their old positions.
  For w take T = S.
* For each such name separately require in the old P a
  **shadow** with its additional readings, a tie on H on
  `T ∩ F` and no reading on `T ∩ L`. This tie uses a
  number distinct from any additional numbers on H.
  Check the orders and colours for that name. An empty
  shadow is automatic.

The step keeps B and H in the old diagram. Between them
put one new line per side name on its T, together with
a new pair for w. Use each reader's actual order. On L
only B and the lines through the new B are needed. More
precisely, a record consists of the following lists.

```text
forward       incoming B, then the side names before w
reverse       the side names after w, then incoming H
```

The new current pair goes in the gap between these lists.
Thus successive forward lists read in time order, reverse
lists in reverse time order. A side line may be in different
lists on different readers. Its new point has a tie on T
and the specified additional readings elsewhere. The new
pair carries w's outside type. Keep the **one production's**
point types, retaining exact old record lines and all
comparisons within each point. Call them raw points. They
can be used again through P. A finite sequence of these
steps, with uncompressed individual records, is an elementary
path.

### Why one production suffices on a fixed path

The proof of [the latest-line rule](latest.md#latest-line)
simplifies here. For each requested new point reserve its
own shadow in the old P with the required additional readings.
Reserve all old demands too. Choose the production's selection
after all reservations on each shared fixed line in number
order and on each shared key set in key order. Keep its own
comparisons. Density gives this choice. Every old record line
on this path is fixed. One activation now suffices. It can
stop only after all retained readings on L. Split each output
into the requested copies. Give w its new B copies first, then
its new H copies, cutting L between them. Take the minimum
of each copy and its reserved shadow. The copy wins on T
where wanted, since even the last side line precedes the
incoming H on F. The shadow wins at all additional readings.
Both use the very same old fixed lines or the same entries
of the key sets. This proves the joint promise by induction.
It applies to any finite number of additional readings.

The [projection proof](latest.md#4-recovering-the-choices-of-a-concrete-run)
also goes through, with one actual production per step at
each consumed centre. Briefly, suppress a whole other centre
by omitting its region on its L and putting its passing
readings on its H₀. Hide only the current mark of a retained
centre by omitting it on L and moving it to the front of
its current H on F. These projections need the pass test.
Showing just the chosen centre supplies its production.
Hiding just its mark in that comparison supplies its shadows.
For an arbitrary set of retained centres, hide the consumed
marks to get a passing output. Combine that output by minima
with the new side points and the indicated new pair points
of the centres. First emissions at the shown sites win.
Other contributions are absent, at later upper positions,
or use copies with later numbers on the required old lines.
The only use of the second test there was to restrict the
alphabet and justify a common latest choice. The actual
production gives all the required raw types here.

The centre paths can be run separately. On another centre's
marked tracks, extra readings from R precede its own marked
end. The reservations argument therefore preserves the
joint promise across centres, as in the same proof.

Keep B₀,H₀ fixed and treat the first consumption, if any, by
the single-production rule. In particular H₀ may already
occur in R. From now on the current pair is fresh and **no
earlier raw point refers to it**. The old diagram D excludes
the pair and has a distinguished gap for it. The current
control is C. It always ranges over the same finite set of
types on R outside S, because new lines occur only on S.

## 3. Which parts can be repeated?

For a finite diagram D as above form a finite graph G(D).
At control c insert a temporary pair with outside type c
in the gap and take P. Draw an edge from c to d if any
production succeeds there with outgoing type d. Use a
hypothetical pair for this **test**. Following an edge
requires that its actual incoming pair be available.

Two useful facts follow directly.

* Inserting extra records into the gap preserves each
  tested edge. Retain the same witnesses on D. Replace
  the temporary pair by the new current pair of the
  required control. The orders on these positions are
  unchanged. P proofs lift by the same argument.
* An elementary path beginning with a particular control
  can be replayed after any extra records if that control
  is supplied again. It can ignore all the extra records.
  One may even insert other paths between two of its
  steps if the intervening path restores the control.
  The earlier pair is consumed into an intervening
  record. Use the restored pair at the following step.
  No earlier raw point needs a coordinate on the pair
  being replaced. Keep earlier record lines, including
  previous incoming pairs, as they were.

Let U be the strongly connected component containing the
current control in G(D). Between any two controls in U there
is a connecting walk using the tested edges alone. Each
connector can ignore all records added since D. We shall
compute one finite description of the internal records
of paths staying in U. Such paths may use **more** edges
than G(D), since their later steps can use their own
earlier records. Any final control in U can be requested.
It is enough to append a connector.

## 4. Finite calculation inside a component

Use two new independent sets of keys for U, called + and −.
Both increase in the order seen on the tracks. Time increases
with the + keys and **decreases** with the − keys. Put the
forward lists at + keys, the reverse lists at − keys. Keep
the current pair separate between the two sets. In these
lists split a side line that occurs in both directions into
one line per direction. Keep ties within a direction.

### Colours

A colour specifies the following finite information.

* Give the incoming and outgoing controls in U, side names,
  sets T and actual lists per reader, including incoming B
  on + and incoming H on − where present. Use bounded local
  names for each production.
* For each side name specify its additional readings. Keep
  the exact type on D. Keep all readings on the incoming
  pair, with their weak orders per line. Classify every
  other reading **only** by its direction, + or −, in a
  strictly earlier record of this component. Do not store
  a pointer, line identifier or colour for this last case.

The choice of an earlier line in the last case is made in
an individual **point type**, which can use any admitted
keys and line identifiers. No recursive alphabet is involved.
The number of colours is bounded before the calculation.
In particular it does not depend on the length of a path.

### Increasing the sets of available colours and types

Start with no colours and no internal raw points. Repeat
the following rules, using premises from the preceding
stage. For a comparison at c use D, the current sets of
internal raw types and a temporary pair of control c in
the gap. Take P on this diagram. Use empty lists if the
palette is empty.

1. Admit a colour if some production with that description
   succeeds in this comparison. Include its production
   shadow requirements. Both controls must lie in U.
2. At every key of an admitted colour give the incoming
   B or H point of its control in the appropriate direction.
   When F is empty the H point, if nonempty, has only
   outside readings. It can still be supplied by an
   occurrence of the colour.
3. For one side name of an admitted colour choose a key
   of that colour in each direction. Use the primary
   line of that side name for the tie on T in each
   direction where present. Give it the additional
   readings of the colour. For readings on the incoming
   pair use the appropriate lines at those same keys.
   For earlier readings choose actual positions in the
   indicated lists, at keys strictly **earlier in time**
   than the chosen key in their direction. Admit this
   point type if the following shadow is in P.

For rule 3 use the additional positions just chosen, moving
the incoming B,H readings to the temporary pair of the
incoming control. Include the tie on its H for `T ∩ F`
and omit `T ∩ L`, with the same distinctness convention
as in section 2. Use the old comparison **before** the
chosen keys. This means using the initial open interval
of + keys and the final open interval of − keys cut out by
the two choices. Each interval has all earlier admitted
colours dense. Thus the test uses the preceding stage's
diagram, keeping all the specified comparisons. It does
not see the new record itself or its later neighbours.
A key unused in a direction can be chosen existentially.
No point needs a phantom reading on any track.

Rule 3 does **not** require a production at those exact
earlier positions. Rule 1 supplies an activation. Rule 3
supplies separate witnesses for positions to win against
that activation. This distinction is what makes the
finite calculation possible.

Everything in the rules is a bounded comparison in the
sense of section 1. Increasing the palette preserves old
tests because they use only their own keys. Iterate to
the least fixed point on the finite sets. Keep a first
derivation of each addition, including the finite P
derivations for its premises. This gives a strict decrease
of stage at any use of an earlier raw type within such
a premise. No assumption of a bound on path lengths was
made.

### Coverage

Embed any elementary path staying in U by assigning one
key of its colour in each direction to each record, in
the respective orders. Induct along the path. Its next
comparison is available since on each track every order
of earlier readings is preserved. Copies of one point
remain one point. Only ties on record lines across the two
directions can split. P comparisons therefore project,
including simultaneous selections. The trigger is on
the separate current B and keeps all its ties. Rule 1
admits the colour. Its actual production shadows admit
every side type by rule 3. This gives the induction and
also covers finite selections from P after the last step.
It remains to prove the converse for **joint** requests.

## 5. Scheduling all the requests

**Claim.** At each stage, any finite disjoint family of
admitted raw points can be represented in P of **one**
elementary path from the given entrance to any desired
control in U. This representation fixes D, supplies the
requested keys by actual records in the required orders,
and preserves the indicated numbers and ties on the chosen
lines. We may include the final pair and then take P.

The claim concerns P of the whole path. A compact raw
point may itself use a minimum or a passing inference
on the actual path. This is allowed in any later guard.
The same claim for finite families from P follows by
lifting their finite proofs to disjoint raw requests.
The extension by fresh positions is the one in
[the diagram lemma](runs.md#operations-on-these-descriptions).

Prove the claim by induction on stage. With no internal
keys the connector property suffices. We first explain
how the preceding stages supply the activations. Then
we schedule the positions requested from them.

### Enabling an activation

For each admitted colour choose a witnessing production
of rule 1 at its first admission. The induction hypothesis
applied to its earlier stage gives an elementary path
supplying all required comparisons. To see this, expand
the selection and each production shadow to finite P
proofs. The shadow tests are individual type tests, so
copies can be used with fresh numbers. Use the same
earlier keys for a shadow's additional readings and the
corresponding production readings. Keep all comparisons
within each point.
Supply the temporary pair as the final pair of this
path. There is no need to identify numbers between the
selection and its individual shadow proofs. There is
only a requirement on their types, including the actual
earlier lines in a chosen embedding.

Call the path before the production its enabling prefix.
It is finite, ends at the incoming control and need only
be chosen once per colour. With connectors it can be
replayed anywhere. In particular, one may execute it,
then carry out other steps, then restore the incoming
control and perform the production. By section 3 all
comparisons still hold, replacing the last pair by
the current one. Each of the colour's additional readings
classified as earlier in this component then uses a line
in **that copy of the enabling prefix**. The other readings
are on D or the incoming pair. They retain the specified
types. The location of this prefix is our free choice.

### A finite list of events

Use a time-ordered list. Each requested + key has an
event labelled by its colour. Give all the + keys first,
then a cut, then the − keys in reverse key order. Equal
keys of one direction use one event. An event has one
sign. A − event belongs to a group with a cut before
all of its events. Initially all − events belong to
one group. Cuts are markers for inserting paths, with
no activation of their own.

For a requested side point take its two keys from
rule 3. Write u for the + event and v for the − event.
Its earlier + readings are at events before u. Its
earlier − readings are before v **in time**, in the
same group as v. Write b for this group's cut. We
maintain

```text
all the point's + events, including u,   <   b   <   all its − events.
```

If a direction did not need a primary or incoming
position, include a fresh event of the prescribed
colour after all the point's earlier events of that
direction in time. If the key was fixed by a reading,
keep it. Each point of rule 2 just needs the specified
event, or a fresh one when no key is visible.

For a side point we want **two** copies of the shadow
proof of rule 3. The first will use the incoming pair
at u, the second the pair at v. The shadow was proved
on an earlier stage. Make the following requests for
its premises, expanding its P proof into earlier raw
requests. Use the actual temporary pair of the event,
so its occurrences require no expansion.

* **At u.** Keep the exact earlier + events specified
  by the point. Insert all other + keys of this proof
  before u, preserving comparisons. For its − keys
  start a fresh group with a new cut after every +
  event used in the proof and before u. Put the
  group's − events between this new cut and u,
  in the required order. These are private copies
  of the − keys of the proof.
* **At v.** Keep the exact earlier − events specified
  by the point, with group cut b. Give any other −
  keys of this proof events after b and before v, in
  that group, preserving all comparisons. Give its +
  keys private events just before b, **after every +
  event of the requesting point**, in the required
  order.

Here the earlier keys of one proof include all keys
in its finite P expansion, with coincidences kept.
Use fresh keys in gaps for unprescribed elements of
the order. Hidden rule 3 keys required by premises
can be included at the same time. All inequalities
are strict on distinct keys, and there is no comparison
between the two sets. In particular a hidden key
later in time than all of a premise's visible earlier
keys can still be put before the parent event. At v,
a visible − key used several times belongs to just
one group. New − keys of this proof join that group.
At u, all the − keys of the proof are new. Thus every
resulting premise satisfies the displayed condition
with its own group. No two group cuts have to enclose
disjoint intervals. Unrelated events may interleave.

Apply this procedure recursively to the earlier raw
requests. It terminates. Each shadow expansion goes
to a strictly earlier stage, and each P proof has
only finitely many premises. Reusing a key fixes its
event and colour but does not require reusing any
particular proof for another point there.

### Placing the enabling prefixes

There is one production at each event. For a + event
put a fresh copy of its enabling prefix immediately
before the event. For a − event put it **at the cut
of its group**, before every − event in that group.
If several prefixes are required at one cut, concatenate
them there. Insert connecting walks as needed, also
at the entrance and exit. Every event uses the prescribed
control pair. By the replay property these choices
give a legal elementary path. In particular the
production at a − event may use an enabling prefix
followed by other events before its own activation.

For a single requested point the placement has the
following consequences. Write X for its prescribed
earlier + times and Y for its prescribed earlier −
times. The following statements concern actual record
times on the constructed path.

| Source of additional readings | Forward times | Reverse times |
|---|---|---|
| Activation at u | later than X | before Y |
| Activation at v | later than X | before Y |
| Shadow at u | exactly X | before Y |
| Shadow at v | later than X | exactly Y |

For instance the prefix of v lies at b, after X and
before Y. Placing it just before v could put it **after**
an element of Y, which would be too early in the order
on that reverse reader. The table remains valid if
one list is empty, ignoring its comparisons.

### Taking the minima

Read the finite shadow proofs on the completed path,
from premises to conclusions. The old positions and
the temporary pair of each proof have exactly their
required orders, since every earlier event used in
the proof is before its event in time. Additional
records are unused. Incoming pair points of rule 2
are present directly at their events.

For a point of rule 3 take the raw side point of
the actual production at u and its shadow at u.
Do the same at v. Take the minimum of the resulting
points. Empty shadows can be omitted.

* At the primary readers the activation wins against
  its own shadow. All side lines at that activation
  precede its incoming H on F. On L the shadow has
  no such reading. Between the two activations the
  forward primary positions at u and reverse primary
  positions at v win, since u precedes v.
* An earlier + reading is supplied by the first
  shadow. An earlier − reading is supplied by the
  second. This is exactly the table, using the
  opposite time order for −.
* Additional readings on incoming B come from the
  copy at u and those on incoming H from the copy
  at v. These lines are at the events themselves.
  For these readings and those on D use later
  numbers on the same actual lines for the raw
  activation, giving the desired numbers to the
  shadow. On D the two copies can use the very
  same keys. Give the first shadow the desired
  numbers and the second later numbers.

For clarity about simultaneous use, choose all
specified visible numbers first. Each event exposes
only **one** direction of its production. If a raw
side line was tied across directions, its other
reading in this copy is hidden and can share that
number. Distinct visible points at the same event
use disjoint numbers. No other event needs that
line's numbers for a primary reading. Within each
shadow proof extend the fixed comparisons by fresh
numbers, keeping ties at inherited positions. Hidden
coordinates of separate proofs can avoid any finite
set. A number forced equal to a visible one inside
a proof belongs to the same group of inherited
readings of one parent. This is precisely the
disjoint extension for P in section 1. In particular
a shadow tie on H is distinct from additional readings
there. For the losing readings on D and incoming
lines there is room above each finite list to keep
all the required weak orders. On an additional
reading from the enabling prefix, the comparison
is strict already at the record level. Its numbers
are free subject to its own type. These choices
justify disjoint constituents even when several
points use the same production.

Thus one path supplies the requested family in P,
with all comparisons. This proves the claim.

## 6. Finishing the finite calculation

Keep D and add the two lists with their saturated types.
Remove the temporary pair. This gives another finite
diagram D′ with a gap. Keep the chosen outgoing control
separately. The two lists have independent key sets,
both increasing on **all** their readers. For an empty
palette just keep D. The claim and coverage in sections
4–5 justify this as an output for each control in U.

We can finish here or take one production to a control
outside U. Enumerate these productions by bounded
comparison on D′ with the current pair in its gap.
For this **one** step keep its incoming pair and side
lines as fixed lines and its outgoing pair as the new
separate control. Use the fixed-path argument of
section 2. Additional readings on earlier key sets
have exact types, so the whole selection can be moved
later on those sets. No earlier key needs to be frozen
here. The resulting diagram keeps D′ and all old
promises. Begin a new component calculation there.

Let m ≥ 1 be the number of possible controls, including
the empty outside type. The number of component
calculations on any branch is at most

```text
m (m² + 1).
```

Indeed G on the new old diagram contains every previous
edge. The control set depends only on R. Hence there
are at most m² strict increases. While the graph is
unchanged, each exit moves strictly forward among its
strongly connected components. The exit edge is present
in the next graph, since even its test on D′ remains
valid. There can be at most m components in such a
stretch. This proves termination with finite branching.

For coverage take the portion of a concrete path through
the last step before it first leaves U, or the whole
remainder if it stays in U. Project that portion as in
section 4. The next production still passes its comparison,
including the shadows. Use this exit and repeat. The
remaining comparisons use only per-track orders and
ties on the new current pair, which was kept separate.
For soundness, each finite demand of a later stage
requires only a finite disjoint family of earlier
positions. Section 5 supplies all of those on one
path. The induction through the finitely many stages
is therefore simultaneous, even when their lengths
are chosen in response to later demands.

Do this independently at all centres, then take P on
the joint diagram. As in the [earlier composition](latest.md#6-composition-and-the-bound),
only ties on interior, unmarked lines can split.
Current marked sites retain their exact tied readers.
The original budget for changes remains sufficient.
The [bounded changes](lists.md#5-handling-a-change-of-readers)
and [individual steps](dense.md#7-bounded-individual-steps-between-intervals)
can fix all keys touched in their comparisons before
making cuts. The resulting descriptions again have
only increasing key sets. Check terminal fillings by
the [finite unary operations](insertion.md#free-unary-operations)
at at most r positions, one first constant per track
that needs one. With no tracks there is nothing to
check in an interval.

## 7. From a decision to a return bound

For a negative decision use zero. On a positive decision
lift a witness or enumerate long terms fairly until a
witness is found. This last search is used **only after**
the finite decision. Restore the actual supplies and
use [the closing checks](source.md#bound-in-the-original-rules).
Let D₀ be the resulting long ground head depth and M ≥ 1
bound the number of tests going from one row to one
child in [the original rules](tokens.md#2-a-smaller-kind-of-move).
Then a sufficient bound is

```text
(q+r) M^D₀.
```

It follows by following each child of the printed term.
For finite alternatives use the maximum over the required
successful subproblems as in the source construction.
This is a computable bound, without an efficiency claim.
It is a bound for a successful search, not a bound on
the sizes of all successful terms.

## 8. A family of conflicting choices

Start with [the example with a third reader](latest.md#7-a-third-reader-can-block-copying).
Use `S = o → o` locally for the type of a unary argument,
`C = S → S → o` and `Y = S → S → S → C → o`.
Write `K z = λx.z` for x fresh and `Z = K b`.
Add a reader h′. Here are the complete supplies.

```text
      y a f w c                                  e k m
q     c I (λx.f (a (w x)))                       g (λx.k (m x))
t     c (λx.c I (K (f (a (w p))))) Z             k (m b)
h′    c f (K (a (w p)))                          k (m b)
s     c Z (λx.c f (λz.w (a z)))                  m (k p)
l     c I Z                                      k p
r′    c (λx.f (a x)) I                           k p
```

The types S,C,Y have orders 2,3,4. Abstraction over
y,e gives order five. The extra track is called h and
the last r in the program. These labels are unrelated
to the auxiliary parameter or the number of inputs.

For h′ the dark probes on the empty list, 1, 2, 12, 21
give `z, f z, a w b, f a w b, a w b` respectively.
The only new passing list is f at 1. Thus the passing
orders still extend to fa at 1 and wa at 2. The side
argument reduction of [the earlier example](latest.md#7-a-third-reader-can-block-copying)
when a side argument is constant at d omits slot 2 and
leaves at most f here at 1. At the placement of 2
following 1 on t and h′ and preceding 1 on s, one gets

```text
t      1 empty      2 f a w     stop
h′     1 f          2 a w       stop
s      2 w a        1 f         pass
r′     1 f a                    pass .
```

Follow w on t and h′. The first f at the marked site
is on t. It has **two** earlier-record readings, on
h′ and s, at the 1 placement. The old copying obstruction
on t,s,r′ remains. Both additional readings can move.

Take n calls with parents `0 ≤ jᵢ < i` for `1 ≤ i ≤ n`.
Use the [term construction](copies.py) with no copying
edit. Begin at `e k m`. Keep an anchor A₀ at k and the
mark at m. At call i put its first slot at the end
of the group of anchor Aⱼ for j = jᵢ, and its second
slot at the current mark. The arguments a,f,w of this
call are the new anchor Aᵢ, the fresh Fᵢ and the new
mark. Unused positions are identities. With all anchors
and F's left open and the final mark W, the reduced
inside words include the following. Each group i consists
of Aᵢ followed by all Fₖ with jₖ = i in increasing k.

```text
t      A₀ F₁ A₁ ... Fₙ Aₙ W b
h′     group 0, group 1, ... , group n, W b
s      W, group n, ... , group 1, group 0, z .
```

The formula follows by induction from the probes.
In particular h′ sees Fᵢ on slot 1, independently of
the stop at slot 2. On r′ the old traversal still holds
and l sees only A₀. The typed implementation binds
all callback variables freshly. With the actual pins
and identity fillings the closed rows give their goals.

Fix all but the last parent. Increasing jₙ moves Fₙ
strictly later on h′ and strictly earlier on s. For n ≥ 2
these alternatives have no common latest pair. Taking
n ≥ 3 already permits a comparison between two strictly
earlier **noninitial** records. This is a trade-off
within the displayed choices. It does not exclude a
different construction of the same words.

## 9. Checks and limits

Run [loops.py](loops.py) with `python3 -B`. It checks
10 additional typed probes, 153 terms in 765 open
readings, 33 families with no joint maximum in the
stated choices, 414 closed rows by two evaluators
and 69 packed equations at J. It repeats the 4,096
copying maps of the earlier example.

With seed 211217 the program makes 375 finite schedules
with up to four levels of nested shadow expansions below
the root. The 17,100 two-copy requests reuse an activation
key 2,515 times beyond its first use. The program checks
2,236,544 edges including connectors and 2,321,312
comparisons of earlier positions after both minima.
It tests order constraints and actual walk concatenation
on a small graph. These are bounded checks, not an
implementation of the saturation or a verification of the
proof. There has been no independent or Lean review here.

The remaining restrictions include the common erasure
and the common order **among passes at one site**. The
proof uses the latter when suppressing a region onto
one upper line and when subdividing an unmarked position.
A conflicting passing pair would require another argument
at those steps.
