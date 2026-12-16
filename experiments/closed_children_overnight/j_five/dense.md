# A finite saturation for insertions at different positions

**Ordinary decision theorem for review.** In the [reverse
search at J](insertion.md), one earlier call can put a
single shared name inside *different* previous names on
different inputs. [Two opposite orders](blocks.md#6-a-limit-with-two-opposite-orders)
already force this layout for one local step. We can handle
arbitrarily many such steps under the following finite test.
Use one common erasure before.

* At an index where the dark scan **stops**, it emits no
  name for the first time.
* At a single index occurrence where it **continues**,
  the newly emitted names can be ordered consistently on
  the tracks reading them there.

The precise test in section 2 permits different earlier
indices on each track. It makes no comparison between names
emitted at different occurrences of the same index. A
single new operation name satisfies the order test
automatically. There is no bound on how many times the
continuation can be used in an argument. A bounded number
of additional steps, including the live steps carrying
pins, need satisfy neither restriction.

**Result.** Under the test there is a computable sufficient
bound on simultaneous local returns. In particular the
[example in section 9](#9-a-family-of-order-five-inputs)
allows any number of parameters acting by the two opposite
orders, with independent choices on arbitrarily many
inside inputs. Other parameters can supply the source.
We do not claim termination of the unrestricted search.

**Idea.** Regard each old name as an interval full of
possible copies. Give a new name a coordinate in each
word reading it. Use the position of the index that made
it appear **in that word**. A finite table of types of
individual points then suffices. This needs two arguments.
Several points allowed separately must be obtainable
together. And a later step may discard a suffix needed to
generate some of them. Sections 5–6 address these issues
by using distinct coordinates and moving the final cuts
to the beginning of a sequence of steps.

## 1. Setup

Use [the two-level convention](rows.md#1-terms-and-levels).
One atom o has order 1. The order of an arrow is the
maximum of one plus the domain order and the range order.
Use αβη equality, long forms and simultaneous substitution
avoiding capture. The target `J = λg.g I` has order four.
The unknown has order at most five. Its leading variables
are the globals. The answer has access to a spare b but
cannot name g or the pin p. Write S for the unary ground
type, I for identity, `K x = λz.x`, `Z = K b` and `H = K p`.

Consider one prepared list. The q ≥ 1 before inputs want
`g I` and have a common tuple d of global supplies on
erasing g to `λu.b` and normalizing. The r inside inputs
t in T want p. Use h, b at d and p on T, implemented by
a solution of the inside requests alone. First reject if
these have none. We use [the finite source list](source.md)
and the [exact reverse search](insertion.md). This proof
concerns its stopping condition. We summarize the rules.

* A tuple has one word of unary gap names per input t,
  called a track. Keep first occurrences and a ground
  endpoint b or p. A name has the same filling on all
  tracks. Each track reads just some of the names in its
  own order. The first constant among I,H,Z decides the
  result. With none, take the endpoint.
* The starting tuples come from the possible applications
  supplying the final g. Their syntax succeeds before on
  giving every name I. Prepending a fresh common gap is
  allowed at any boundary.
* To put an earlier operation E around a tuple, assign
  each old name a word of indices in `1,...,k`. Split
  the name into fresh pieces around the indices. The
  same split is made everywhere that name occurs. At most
  rk individual index placements are needed because only
  the first reading of each index on each track matters.
  The number k and the list of operations are bounded by
  the input. The empty choice gives one unchanged piece.
* The [scan](insertion.md#3-read-an-operation-by-a-finite-table)
  has a finite table per track. Start with the empty probe.
  Pass over old pieces in order, copying them. On the
  first use of an index append it to the prefix ρ of
  distinct indices. Each probe, including the empty one,
  emits a word on the operation's new names w, using
  only first occurrences in the output. Its end z
  continues the scan. An end b or p stops immediately
  with that endpoint. On completing the input without a
  stop, keep the previous endpoint.
* Use at most r live steps. Other steps use the dark
  tables on `t° = t[p:=b]` with h = b in the operation
  alone. Their stops give b. One can discard operations
  by the [direct substitution test](insertion.md#remove-a-dark-step-by-a-direct-substitution).
  The finite unary library Γ has identity at d and includes
  a representative of each feasible positive prescription
  on T. It includes I. Use words over Γ at termination.
  Accept if all tracks hit. Restoring the actual supplies
  and implementing h only improves the result. Compare
  [the marking proof](insertion.md#mark-at-most-r-steps).

We use three harmless changes of representation.

1. Delete a whole name by giving it I. Conversely split
   a name into any number of adjacent copies in the same
   order on its tracks. A simultaneous filling of those
   copies concatenates to a single filling of the old
   name. At intermediate stages all such changes can be
   printed as unary compositions.
2. We may weaken an individual track by cutting it to
   any prefix and ending at b. This gives a lower bound
   on the old result on every valuation of the names.
   A successful continuation from the lower bound still
   works on the original by the substitution order.
   This step needs no physical syntax for cutting one
   track. In particular a name lost everywhere can be
   filled by I in reconstruction.
3. A placement can now use a **separate copy** for each
   individual index occurrence. The pieces between
   consecutive placements may have more copies, or be
   merged, by rule 1. Likewise a whole word from Γ can
   be inserted at a fresh common front gap before further
   steps, with another front gap available afterwards.

## 2. Test and some exceptional steps

For each dark operation, on each track with the empty
probe continuing, compute the following. Try every prefix
of distinct indices on which the scan has continued up
to the next fresh index i. At that event record the list
of new w's **first** emitted there and the stop or
continue bit.

**Test.** Require an empty list on a stop. For each i,
choose independently on each track either no list or one
of its continuing lists at i. Require the within-list
orders to extend to one order on their union. This is
a finite acyclicity test, by putting an edge for each
required precedence. It suffices even if some of the
choices cannot occur together. One may also restrict to
jointly possible prefixes by the finite selected-name
patterns of [the block test](blocks.md#2-the-finite-test).

Only the **dark** tables remaining after justified edits
need pass. Empty probes are treated separately. A bounded
number of unrestricted operations may be allowed as well,
provided the existence of such a representation of any
positive instance has been proved independently. Simply
setting a budget on a failing operation is insufficient.

### Prepare the empty probes

Consider one sequence of dark steps between live steps,
including the initial and final such sequences. We can
search it using at most r special steps and a subset A
of tracked inputs. Forward in the reverse search A may
increase. At the end all inputs must be tracked. A track
omitted at entry must be introduced by one of the special
steps whose result on that track is independent of its
old word. The following backward argument proves this.

Start at the end of a successful sequence with all tracks.
If a step has a stopping empty probe on any current tracks,
make it special. Remove those tracks for the earlier
calculation. At this step they will be reintroduced with
the indicated new names and endpoint b, ignoring the old
track. No choice of indices can affect this response.

Otherwise, on all current tracks the empty probes pass.
The empty probe on d with w free is itself a word in w
ending at z. Indeed with all w set to I and the continuation
constant z, the open transmission test gives z. Use
reduced words throughout. If any current word differs
from this d word, we can put a unary operation in front
giving I at d, H on some current track, and I or H on
every current track.

To prove this, distinguish that word from the d word.
If a name is present on one side only, give that name
one ground hole as a constant and the endpoint another,
setting all other names to I. If the same names occur
in different orders, give a reversed pair the two
constants. The two results select opposite holes. All
the other current tracks select a hole, since their
empty probes pass too. Put the argument of the desired
unary operation in the d hole and h in the other.
The constructed expression uses the actual globals.
The active dark calculations on the inside inputs are
lower bounds by restoration. At d the selected hole is
exactly the argument. A representative from Γ thus
serves. This construction is the [ground query test](cuts.md#1-a-fixed-finite-family-of-global-tests)
with the other tracks unconstrained.

Make this step special. Put the chosen operation before
the answer of the step. Remove the tracks where it gives
H for the earlier calculation. At this step they will
be reintroduced with endpoint p and no old names. Other
current tracks see I. This edit only improves results
on the required tracks for every assignment. It is made
at a boundary, outside this operation's own dark erasure.

Each special step removes at least one track in the
backward account. Earlier choices need consider only the
remaining tracks. Conversely a printed term will have some
actual words on the omitted tracks. The special step that
introduces each one ignores those words, so all required
comparisons from there on are valid. One may pass through
an interval with no tracked inputs by doing nothing.

We are left with **ordinary intervals** on a fixed set A.
Each empty probe continues, with one and the same initial
word on all its tracks. This common word can be treated
as copies of a common front gap. Keep the initial names
on the list of names already seen when computing later
emissions. No later occurrence of any of them counts
again. The bound is r live steps and at most r special
steps per dark sequence.

## 3. Finite diagrams of positions

A diagram on A has the following finite data.

1. Each track has an ordered list of distinct **lines**.
   Lists on different tracks may share lines. A position
   on a track is a line on its list and a rational number
   strictly between 0 and 1 on that line. Order first by
   the list, then by the number.
2. A **point** has a nonempty support in A and one position
   on each track of that support. Its type records the
   support, the lines and the weak order of its numbers
   within each line, including ties. Different lines
   need no comparisons of their numbers. Specify a set R
   of available point types.
3. Keep one endpoint b or p per track.

A diagram describes arbitrary finite choices of points
of the available types with this restriction.

> Two distinct points never use the same number on the
> same line, even on different tracks.

One point may itself have equal numbers on different
tracks of one line. Use one gap name per point, in order
of positions on each track. The restriction permits
arbitrarily many copies of one type. These are possible
positions rather than a fixed inventory of names.

An ordinary tuple is represented by one line per name,
in its given order on each track, and one type per name,
with precisely its support and **a single tied number**
on its line. This permits exactly copies and deletions.
At the start of each interval include a new common front
line first on every track, with its tied type available.
It stands for the common front gap. The empty track set
needs no positions.

All questions below use finitely many points at a time.
Guess the lines and all the weak orders of their coordinates
on each line, also relative to any indicated cuts. Check
each tie and strict comparison. Any finite consistent
weak order is realized by rationals in the open interval.
Thus comparisons, the existence of a type extension and
the finite closures below are effective.

**Freedom of placement.** A finite list of strict
inequalities between distinct numbers and prescribed
equalities can be realized with any fixed values of a
sublist respecting its induced weak order. Fill each open
interval between the fixed numbers in order. In doing so
one may avoid any specified finite set of further numbers.
This elementary property will keep the different uses
of the same construction disjoint.

## 4. Choose one cut per track

At the **beginning** of an ordinary interval allow one
cut per tracked input. Either keep its entire list and
endpoint, or choose a position on its list, keep just the
positions strictly earlier and give the result endpoint b.
Avoid any points exactly at a cut. A cut in the common
first line leaves a nonempty open first interval. Only
the finite orders of the cuts matter.

Split each line globally at all the numbers chosen on
that line, including cuts on other tracks. Use its open
subintervals as separate new lines, in the old order
on every track where they remain. Rescale each such line
to the open unit interval in order. For each old point
type try all orders of its numbers relative to the cuts,
discard the coordinates beyond their respective cuts and
keep all resulting nonempty types. This is the new R.

This conversion is exact for the weakened tuples, up to
arbitrarily small changes of numbers preserving the
specified orders. Indeed any finite set of the resulting
points lifts to old points simultaneously. Keep the
visible coordinates fixed in their subintervals. Restore
each point's hidden coordinates by freedom of placement,
retaining ties to visible coordinates of that point and
avoiding the numbers of other points. Distinct subintervals
on a line are already disjoint. In the other direction
just restrict an old family. No equality with a cut is
needed since cuts can be placed between finitely many
coordinates. This operation is sound by the prefix
weakening of section 1.

## 5. Saturate one interval without stops

Keep the lists and endpoints fixed after the cuts. Enlarge
R as follows until it stops changing.

* Choose any ordinary dark table for this interval. Try
  at most `|A| k` distinct points of R, each given a single
  index. Treat them as separate placements. Guess their
  joint coordinate orders with the disjointness rule.
  Use their orders on each track for the scan. Equivalently
  first split the gaps and put the index in the middle
  of each. Require the scan to **continue on every track
  all the way**. Unchosen gaps cannot affect this test.
* For each noninitial operation name w emitted on any
  track, form a point. Its support is exactly the tracks
  reading it. On each, take the position of the chosen
  placement where w was **first** emitted there. Add this
  point's type to R.

The output point is taken in isolation here. We are not
requiring two different points with a common triggering
position to have equal numbers. Even for two coordinates
of w itself, equality within a line occurs precisely
when inherited from tied coordinates of one placement.
The number of types on the fixed lists is finite.

### Why several points are available together

We prove a simultaneous assertion by induction on the
number of saturation rounds. Every finite disjoint family
of the resulting points can be obtained together in the
indicated orders, up to deletion of other names. Extra
names can be left unused. At round zero this is the
meaning of the diagram.

For each desired point new in this round, take a separate
witness step and specify only this one output of that
step. Realize its selected points from the preceding
round so that the inherited numbers agree with the desired
point. This is possible by freedom of placement. A tied
number of the output fixes a tied number of one selected
point. It cannot force a coincidence between two selected
points, by the rule used in the saturation. Reserve all
desired numbers before filling in the other coordinates.
Choose the unused numbers disjointly for all witnesses.
The union of all these selected points with the directly
retained old points is a disjoint family available by
induction.

Perform the witness steps successively in any order.
A step uses just its own reserved points, placing no
indices elsewhere. All other reserved points survive,
since there is no stop. The first emission chosen for
the desired name lies at its reserved position on each
track. The relative orders with all other reserved
positions are exactly the prescribed ones. Suppress the
other outputs, including the initial ones, by identities.
Other reserved gaps are unchanged up to renaming. Thus
the desired points really are simultaneously available.
Each witness step has a single common syntax on all
tracks. It is not necessary to synchronize independent
attempts by asking them to use the same physical copy.

This proves soundness of the saturation. Lifting the
initial cuts back to the actual words can introduce suffixes.
They do not need to obey the no-stop condition. A term
succeeding on the weakened data succeeds after restoration
by monotonicity on all assignments, as in section 1.

## 6. Why no run is lost by cutting early

Fix a finite run through the ordinary interval, starting
at a tuple represented by the incoming diagram. Here the
actual run **may stop in a track at arbitrarily many
steps**. In this proof do not remove unused gaps until
the end, and keep a common first gap. Unused gaps never
need be assigned indices. One can take this convention
from the start of the run, since keeping an unused name
and filling it by I does not change a later scan.

### Nested open intervals

Place a small open interval about each distinct scalar
of each starting point on its line. Use disjoint intervals
on that line for different scalars, and the same interval
for tied coordinates of the same point. Require the
whole product of choices from the intervals, one number
per distinct scalar, to respect the point types. This
only uses finitely many strict inequalities.

Maintain the following representation at every step. Each
occurrence of a current name inherits a nonempty open
subinterval of one original line. Intervals on a line
are disjoint except for identical intervals belonging
to the **same name** on different tracks. In a track
they occur in its reading order.

1. Subdivide the intervals of a selected name into
   disjoint open intervals in the order of its pieces
   and index occurrences, using the same subdivision
   across tied tracks. Leave margins. An index occurrence
   now has a reserved interval for every track on which
   its parent name occurred, even if that track will
   stop before the event. This subdivision can also
   separate ordinary adjacent copies without indices.
2. For each such occurrence collect its newly emitted
   names on the tracks that actually read the index there.
   Inside each identical reserved interval place disjoint
   subintervals for these names in one order extending the
   required orders. This is exactly the order test of
   section 2. A particular name may get intervals from
   **different** reservations on different tracks.
   There is no constraint to place those at one common
   scalar. A skipped index adds nothing. A stopping
   index has no new name, by hypothesis.
3. Discard the suffixes lost at stops. Prepending common
   initial names or a new common front gap is just
   subdividing the old first interval before its first
   retained piece. More precisely allocate their spaces
   when subdividing that first name, before all its pieces
   and indices. Its first piece is always retained on
   every track. The common front name at entry can be
   taken with a tied interval. Continue with a tied
   common first piece or a new tied front name.

We have used only finitely many subdivisions in a finite
run. On a track that stopped, every final occurrence lies
strictly **before the whole reserved interval of each
stop on that track**. At the stop this holds because
no new name is emitted there. Later subdivisions and
front insertions stay within the retained intervals.
On each such track choose a cut strictly after all final
intervals and before all the stopping reservations. The
margins ensure room. On all other tracks make no cut.
The endpoints produced by section 4 are now the final
endpoints, since all the stops in this interval give b.

### Trace positions through the cuts

Work temporarily with coordinates on the original lines
with these cuts marked, before rescaling their open
subintervals. For any name of the run take one arbitrary
number from each of its distinct current intervals,
using the same number for ties and avoiding all cut
numbers. Drop the coordinates past their track's cut.
We claim that **every nonempty point so obtained belongs
to the saturation**, meaning that its type in the
rescaled lines is available. It suffices to prove this
at the successive stages of the run.

For starting names it follows from the rule of section 4.
For old pieces and for the common front names take their
numbers in the corresponding subintervals of their parent.
They are among the choices already allowed for that parent.
This includes partial survival of copies across tracks.
It remains to check a new noninitial name w.

Take the desired numbers of w, also choosing the numbers
for occurrences that will be dropped. For each index
placement in the generating step choose one number per
distinct reservation, using the number of w whenever w
inherited its interval from this reservation. These
choices are consistent. A reservation gives w only one
subinterval, shared by all its tied occurrences produced
there. Other numbers can be chosen arbitrarily in their
own reservations, avoiding the cuts. They are disjoint
between placements. Use the induction assertion on the
parent names to get the selected points after restriction
by the cuts. If several came from one parent the previous
assertion applies separately to each. They are disjoint
and section 5 expressly allows their joint use. Omit
points with empty support.

On any one track the selected events still visible in
the resulting scan form a **prefix** of the original
events in their original order. An event entirely after
the cut is absent. A cut through a reservation can include
or exclude that event, and cannot change anything earlier.
No visible event can be a stop or come after one. Thus
the new scan has no stop, on any track. If necessary
remove any placement no longer first for its index on any
track. That does not change the table outputs. The
`|A| k` bound follows.

If w was emitted on a track, its first event remains
precisely when the chosen number for w is on the retained
side of the cut. At that event we used **that very number**
for the placement. Earlier probes are unchanged and an
omitted suffix cannot create a new first emission. No
occurrence of w can appear on a track that did not read
it. Consequently section 5 adds exactly the required
type. This proves the induction.

All final intervals lie before the chosen cuts, so we
can extract the final finite tuple, with the correct
sharing and orders, in the saturated diagram. The
construction explains why a new letter on a stop is a
different case. Its final descendants might be inside
the very reservation that has to be excluded.

## 7. Bounded individual steps between intervals

We give the finite interface in detail. The input to
one such step is a diagram, not necessarily a tuple
with a bounded number of names. A live step acts on all
required tracks. At a special step of section 2 some
tracks can be put back with their results independent
of any old positions. At entry to the next dark sequence
one may also forget tracks that will be reintroduced
later. Forgetting just projects the point types onto
the retained tracks, dropping empty types. Hidden
coordinates can be restored simultaneously by freedom
of placement.

Enumerate up to rk disjoint selected points of the input
diagram, each with one index, guessing their joint order
type. Use a separate copy even for two placements in one
old gap. Read the scans, this time allowing **arbitrary**
emissions, orders and stops. Split every line at all the
selected numbers on that line, globally as in section 4.

* Retain the open subintervals on each track up to the
  stopping event, or the whole track if there is none.
  At a stopping empty probe retain none. For a track
  reintroduced at this step there are no old positions.
  As in section 4, restrict all old point types after
  comparing them with the splits.
* Put one new line per first-read operation name, inserted
  on the relevant tracks at its actual emission position,
  including at an initial or a stopping event. Use the
  scan order on that track. A name in different places
  on two tracks still has just **one** line. Give it one
  tied type on exactly the tracks reading it. A special
  gate returning H replaces that entire result by the
  endpoint p. Keep the other endpoint bits as computed.
* Add the next fresh common front line. As usual, permit
  any finite family of disjoint points of the specified
  types.

For soundness of this representation reserve the selected
points. All desired old points can simultaneously be lifted
away from the reserved numbers. Deleted parts can be
filled in as in section 4. Use the step on those selected
points alone. Unused pieces are harmless, and a new line
is implemented by adjacent copies of that one new name
in the same order on all its tracks. This obtains any
requested tuple from the displayed output diagram.

For completeness, in a given use of a concrete tuple,
allocate the selected points in small disjoint intervals,
just as for the pieces in section 6. Give old surviving
pieces positions strictly between the selected numbers,
choosing them in order about their old positions. A split
of a tied old name is the same on each track until a
stop. So the piece coordinates, including those at a
stopped occurrence, are exactly among the allowed
restrictions of the old types. The new lines account
for every first appearance, even where several appear
in different orders on different tracks at once. This
proves completeness without the test of section 2 at
these individual steps.

## 8. Decision and a computable bound

Run the following finite search for each start.

1. Choose from zero to r live steps, with a dark sequence
   before, between and after them. For each dark sequence
   guess the initial subset of tracks and the at most r
   special steps of section 2, with the nonempty sets they
   introduce. The set at the end of each sequence must
   be T. A special step includes either the indicated
   stopping empty probes, or a choice in Γ giving H
   on the introduced tracks and I on the other current
   tracks. For the latter it suffices to allow any such
   licensed gate, whether or not it was found by comparing
   the empty words. Require ordinary intervals to use only
   tables with the common passing initial word on the
   current tracks.
2. On each ordinary interval choose the cuts and saturate
   as in sections 4–5. At each individual step use section 7.
   A special step can see an arbitrary old result on the
   tracks being introduced. The specified action there must
   work independently of that result.
3. At the end choose at most r disjoint points of the final
   diagram, with their joint orders. Assign one unary
   operation from the finite composition closure of Γ to
   each. Check by direct evaluation that every track hits.
   To see why r suffices, in any successful terminal tuple
   retain just the point of the first constant on each
   track having one. A later Z can have been shielded by an
   earlier H. The retained orders preserve this protection.

There are finitely many cases. In particular even the
number of lines can increase only through the initial
choices, cuts and bounded individual steps. Each such
step splits only at boundedly many coordinates and adds
boundedly many lines. The only iteration with no given
length, section 5, adds types on **fixed lists**.

A successful choice gives a finite run on actual terms.
Work backwards from the terminal points, retaining the
witnesses for the finite additions. Apply the simultaneous
lifting proofs at each boundary. The prefix cuts and
omitted tracks were lower bounds or were ignored by the
introducing steps. The lifted substitutions therefore
succeed on the real start. Restore actual inputs in dark
steps. Conversely prepare any successful term by sections
1–2. Each interval of the resulting finite run is covered
by section 6 and each individual step by section 7. Thus
one of the finite cases accepts. With T empty only the
before check on starts is needed.

For clarity, the resulting **numerical bound** is an
algorithm on the input. Return zero on failure. On success
print one witness, expand the implementations, restore
the globals, and normalize. For pure solutions also check
pure ground inhabitation in the leading context and fill b
with such an inhabitant before measuring depth. A failed
inhabitation check rules out a pure answer. For unrestricted
solutions the spare suffices even if the substitution is
open or uses other atoms. Use the
[closing argument](rows.md#1-terms-and-levels). Let D be
the ground head depth of the long body and let K′ ≥ 1
bound the number of tests per row per child in the finite
[single-source menus](tokens.md#2-a-smaller-kind-of-move).
Return

```text
(q+r) (K′)^D .
```

Indeed the original rules are complete on that printed
body. At each descent from the root the number of rows
can multiply by at most K′. This bounds simultaneous local
returns in some derivation. Repeated identical inside
inputs need be represented only once. The procedure does
not enumerate arbitrary candidate depths to decide
failure. With nested occurrences use the
[finite preparation](rows.md#3-removing-nesting-from-the-input)
and keep the successful choices for each unknown.
Exclusion requires covering every alternative.

## 9. A family of order-five inputs

Here is an input condition allowing arbitrarily many
instances of the opposite-order example. Use the common
erasure of section 1. Besides arbitrary globals of order
at most three and globals constantly b on d, allow any
number of parameters y of the following form, with m ≥ 1.

```text
Cₘ = Sᵐ → o                       y : S → Cₘ → o
D f c = c (f^n₁) ... (f^nₘ)       on d .
```

Here `f^n` means the unary n-fold iterate, including
`f^0 = I`. The exponents and m can depend on y. For each
dark inside supply test just the table at

```text
E = y w C                         with k = m .
```

Require no **first** appearance of w at a stopping
nonempty event after a passing initial probe. The order
condition is automatic. For example the check passes if
the long dark inside supply of y contains no b, since
then all the probes with free w end in z. Repeated and
nested calls of c are allowed.

**Why just this table suffices.** We may choose a smaller
list of preceding operations than the general enumeration
in section 2 of [the reverse search](insertion.md#2-a-finite-set-of-operations).
At a cleared boundary all older locals are unary and
identity on d. Use the one written marked source before.
When the current head is that source, use the ordinary
last-call list. A head constantly b on d cannot transmit a
deeper source. A head of order at most three can give no
new unary at a cleared boundary. Its operations have k = 0.
The same applies when the marked path at y goes into the
first argument f, which binds only a ground variable.
For those parts use the general enumeration. Its dark
operations at k = 0 can all be removed by the
[unary word construction](blocks.md#zero-new-inputs).
Live operations in that enumeration are already allowed.

Suppose instead the marked application is in c of
`y f c`. Keep all applications in f dark before. At d
with older unaries I, f can be only I or Z. These are
open normal-form tests on its ground argument.

* If f gives I, the before value at this head is exactly
  the value of `c I ... I`. Descend into c with all its
  binders available as new unary variables. Represent f
  by **one** gap w. To justify this, regard f applied to
  a ground hole as a unary expression in the older
  variables. It is identity at d when these variables
  are I. By the same unary word construction it is
  bounded above on the inside inputs by a word over Γ
  and the older variables, uniformly for every I,H,Z
  assignment to those variables. Take this word in w.
  This preserves the before test and all needed inside
  hits by monotonicity. Thus the displayed E suffices.
* If f gives Z, replace it by `K h`. In the body of c
  replace all variables with positive exponent by `K h`
  as well. At d these are their exact entries. On every
  inside input the replacements are greatest unary values.
  Keep the zero-exponent variables. Write J₀ for their
  index list in order. Use the operation
  `y (K h) (λv₁ ... vₘ.C (vⱼ)ⱼ∈J₀)`, with C the new
  abstraction of the edited body over the retained
  variables. At d this transmits `C I ... I`, including
  when J₀ is empty. It has no operation gaps at all.
  Its dark scans therefore pass the test of section 2.

These steps go to a proper argument body with only the
indicated substitutions. A use of h is atomic in this
description. On d a replaced variable in the second
case never carried the surviving g, since f was dark.
Both choices transmit every before answer with the
specified identities. No further splits are needed in
this descent into c. The comparisons use arbitrary
older assignments, so the changes remain valid under
the earlier calls enclosing this head. Perform the
marking of the live steps **after** this preparation,
leaving the chosen Γ words in the gap fillings. The
proof of the reverse search allows such fillings.
This proves the condition for the full class, including
arbitrary applications of y in arguments off the path.

In particular specialize to m = 2 and take
`(n₁,n₂) = (0,1)`. Allow each t to choose any of the
following three dark supplies independently for each y.

```text
D f c = c I f
P f c = c (λx.c I f) Z
Q f c = c Z (λx.c f I)
```

On fresh z their tables at the nonempty prefixes are

| Prefix | D | P | Q |
|---|---|---|---|
| 1 | z | z | b |
| 2 | w z | b | z |
| 12 | w z | w z | b |
| 21 | w z | b | w z |

All empty probes give z. None of the stops emit w. For
example, a further parameter `e : C₂` may give
`λu v.g (λx.u (v x))` before and the readings `u (v p)`
and `v (u p)` on P and Q. Its erasure before is constantly
b. These are genuine order-five unknowns when abstracted
over y,e. The orders of S, C₂, y and J are 2,3,4,4
respectively.

## 10. Four placements and arbitrary permutations

Use just P,Q and the two old names a,c, with orders ac
on P and ca on Q. Take no cuts for the moment. We can
omit the optional common front in this calculation. The
first round already adds all four types listed below.
An index word at a name means one chosen point per index
in its given order.

| At a | At c | Coordinate on P | Coordinate on Q |
|---|---|---|---|
| 1 | 2 | c | a |
| 12 | 21 | a | c |
| 1 | 21 | earlier on c | later on c |
| 12 | 2 | later on a | earlier on a |

For instance in the third row P passes on 1 at a, then
emits on 2 at c. Q sees 21 at c first and emits on its
1. Their two scalars on c are strictly ordered. A
repeated index on a different old name can indeed be
essential for this layout. As a cut example put 12
at a and nothing at c. Q stops at 1, leaving the whole
c and the piece of a before 1. Cut the a line there
on Q alone. P's production of w from 2 now uses the
part of a invisible on Q. This is a passing production
of a point private to P on the restricted diagram.

**Unbounded crossing.** From the first row alone one can
realize any pair of permutations of finitely many fresh
names after deleting unused names. Reserve one point for
each on a in the required Q order and one on c in the
required P order. Use one step per name, putting 1,2
at its two reserved points. Each track continues and
introduces that name at the second of these events in
its own reading. All other names can wait untouched.
This is the simultaneous construction in section 5 for
a single round. The number of concrete steps in that
round need not be bounded independently of the requested
tuple. The calculation does not show a need for many
steps in a shortest successful witness. In the displayed
example with endpoint p on both tracks, `e I I` already
works.

## 11. Reproduce the small checks

Run `python3 -B dense.py` here. The [program](dense.py)
implements the closure for two tracks, two indices, one
new name and initial probe z. It checks all four types
above and detects first emission on a stop for the
[A operation](insertion.md#9-an-example-with-different-exceptions).
With the same order ac on both tracks the P,Q closure
adds nothing. A separate test subdivides intervals along
140 deterministic six-step runs and tests membership
after clipping every prefix. There were 12,454 position
checks and 490 stops, with 144 tracks cut more than once.

The typed part compares 75 individual scans with open
normalization. It builds the common syntax of the
permutation construction, with nested callbacks, and
checks both open readings of each permutation through
length five, 306 readings in total. Through length four
it checks 99 closed rows by two evaluators and normalizes
33 packed J products. A bound on these experiments is
not used to infer termination.

These tests do not implement the whole decision or check
the proofs in Lean. The two restrictions of section 2
are sufficient for the ordinary intervals treated here.
A surviving insertion at the same event as a stop or
incompatible orders at one tied event would need another
argument. Several distinct before erasures also remain
outside this proof.
