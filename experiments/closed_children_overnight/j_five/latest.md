# Choosing one earlier reading in either direction

**Ordinary theorem for review.** For order-five matching at
`J = λg.g (λx.x)` with a common erasure before, the following
two tests suffice for a computable bound on simultaneous local
returns.

1. The first emissions of the **passing** readers at one
   placement admit a common order.
2. In the stable comparison of section 1 there is **at most
   one** reading of a side name elsewhere by another reader
   of the marked site.

We do not require any order agreement between a stop and
a pass, even at the very same site. The second test counts
only readings on the indicated readers. There can be
arbitrarily many other readings on other inputs. The
[example](#7-a-third-reader-can-block-copying) has a
continuation called again within its own arguments,
conflicting orders and an additional reader that defeats
[the copying test](copies.md).

An earlier argument used [limits on references](lists.md)
in chronological order. Opposite orders at the mark can
[defeat the reversed comparison](turns.md#the-wrong-direction-for-a-pointer).
Here we avoid storing that reference. For a **fixed**
earlier history and choice of record data, choose a
production giving the latest possible line on the one
track in question. This may be the **earliest** in time.
All the other possible readings are obtained by separate
copies from a passing calculation. The choices of lines
are recomputed by positive tests. We prove that these
tests are regular languages, then use [a finite description
of paths read in both directions](runs.md) between intervals.
The proof is independent of an unrestricted stopping theorem.

## 1. Setting and exact tests

Use one atom o of order one and arrow order
`max(1+domain order, range order)`. Use αβη equality
in long forms and capture-free simultaneous substitution.
J has order four. The unknown has order at most five.
Use [the same prepared list and operations](centres.md#1-what-is-bounded).
There are q ≥ 1 before tests for `g I` with the same
erased tuple d on replacing g by `λu.b`, and r inside
tests for p. The spare is b, and the auxiliary h,
b before and p inside, is implemented after checking the
inside list. Neither g nor p may be written by the
solution. No limit is placed on reuse of parameters.

Take the [finite starts](source.md) and the [exact
insertion search](insertion.md), with any proved
reductions of its operations. Apply [the preparation
of ordinary intervals](dense.md#prepare-the-empty-probes).
The tests concern only those intervals.

* There are n ≤ r current tracks. A track is a word
  on unary gap names with endpoint b or p. A name
  has a single future filling on all its readers.
  Keep first occurrences. Split into adjacent copies
  in a common order, delete by I, or identify several
  names by one filling, taking their first position
  per track. We may weaken to a prefix ending at b.
* On the n tracks, a table with k indices uses at
  most nk placements. One placement is one old
  copy with one index. Scan each track from the
  left. Copy unselected names. Consume a placement,
  looking up the table at the extended index list
  only at the first use of its index. Emit only
  first appearances of fresh names and stop at b
  or continue. At a stop drop the rest. Use the
  [probe calculation](insertion.md#3-read-an-operation-by-a-finite-table)
  including re-entry. The common initial word from
  the empty probes uses copies of a first reserve
  and is already seen. We deal below with the
  other fresh names only.
* Enumerate joint layouts of the bounded placements.
  Give supports, the order per track and the possible
  partitions of readers of one placement into tied
  sites, as in [the copying test](copies.md#1-the-finite-test).
  **First test.** At each site the lists of first
  emissions of the readers passing there must extend
  to one common order. Checking all possible passing
  lists at an index suffices.

**Second test.** On these layouts take any one site
x, its nonempty set S of tied readers, and a nonempty
subset L of S. Let F consist of the rest of S. Use
only choices satisfying all the following conditions.

* On L the site is the last placement. Every scan
  passes except possibly at x on L.
* One fresh name w first appears at x on **every**
  track of S. Keep the lists on L through w, discarding
  any later letters there. Keep all the other lists.

For every fresh name v other than w first appearing
at x on at least one of S after this clip, let Tᵥ be
all such readers. Call v a side name. Count the pairs

```text
(v,s) with s in S outside Tᵥ and v first appearing elsewhere on s.    (1)
```

Require at most one pair altogether, over all side
names of the choice. There is no requirement on the
number of side names, or on readings outside S. There
are no numerical positions to enumerate in this test.
It is a test of isolated append comparisons. The
proof will produce those comparisons from a general
step by projection. No such condition on a change of
readers or a bounded live or special step is needed.

## 2. Where positions go when a stop disagrees

Use the [trace, clips and count](turns.md#2-count-splits-of-the-marks-as-well-as-losses)
of tied sites. Keep one final mark on each track that
stops, following its ancestors backwards. At a split
or consumption distinguish every child site. Numerical
order is imposed only in the representation below.
A track's tied readers can only decrease and groups
of marks can only split. There are at most
`n(n−1)+max(0,n−1)` changes in an interval. Use
[the bounded constructions](turns.md#3-record-one-list-per-reader)
at changes. They need only the pass test. Work now
in one stable part.

### Base and initial lines

Use [the finite diagrams with coloured keys](runs.md#1-finite-descriptions-with-dense-sets-of-keys).
An ordinary line has rational numbers between 0 and 1.
A key set supplies a sequence of groups of lines in
increasing key order, with a finite choice of pattern
at a key. A point has one reading per track of its
support, with the actual lines, keys and comparisons
specified up to type. Different points do not share
a number on any one actual line. A diagram promises
every finite disjoint family. A type or a bounded
joint selection is finite data. Write P for least
closure by minima and retaining one output of a
step passing everywhere. Finite comparison, cuts
and P are justified in [the diagram lemma](runs.md#operations-on-these-descriptions).

A centre e has tracks L marked at its site, all
readers S of that site, and F as above. S,L stay
fixed in the stable part. Separate all initial
centres [by the two halves construction](centres.md#4-separating-positions-at-the-start-of-a-stable-part).
Fix all keys of the selected points first. The lower
half is an initial line B₀ on S. The upper half
is a line H₀ on F only. Here Hⱼ denotes a line,
not a unary constant. Clip L between the halves.
The initial block point has a tie on B₀ with its
outside readings on the ordinary lines or the upper
halves of other centres. Its shadow has these same
readings and the tie on H₀ instead, absent on L.
Use the passing closure of the ordinary lines and
all the upper choices as the base R. In particular
H₀ is a fixed line of R. Keep the initial B₀ type
when its centre is in use.

### One pair per consumption

Number consumptions at e from 1. After j consumptions
the current marked site lies on Bⱼ on S. Use a second
line Hⱼ just after Bⱼ on F only. Splitting the mark
without consuming it keeps the earlier copies on Bⱼ.
Put the later copies on Hⱼ on F, omitting them on L.
They go at the **front** of Hⱼ. These two lines stay
in place during the next consumption.

At consumption i use the two lines of j = i−1.
Make a line for **each** side name v on Tᵥ,
including names seen only after w. Make new lines
Bᵢ,Hᵢ for w. Insert between Bⱼ and Hⱼ on F, and
after Bⱼ on L, in the order

```text
side lines before w,   Bᵢ,   Hᵢ,   side lines after w .
```

Omit Hᵢ and the last list on L. A side line can
occur before w on one track and after it on another.
Both readings still use the **same** line, with a
tie at the new occurrence. The letter of the record
specifies these bounded orders per track. A later
split on a side line subdivides its own numbers
in common order. Other than the active mark,
descendants keep their lines, using the actual first
emission on each track. The pass test allows common
subdivision at the unmarked sites.

On each track the before lists now read records in
increasing time and the after lists in decreasing
time. Hⱼ stays after **all** the lines of consumption
i on F, including the after lists. It would be
incorrect to move just the current mark to H₀
when hiding it. That could pass earlier right
siblings. We move it just to Hⱼ.

## 3. What can one record promise?

Fix the base, a centre e and its records so far.
For each point tied on Bⱼ on S we specify its additional
readings outside S by a type in the base lists.
Here and below this means a coordinate description
on those lists. It need not be an independently
available point of R. The same description is used
for the corresponding point tied on Hⱼ on F without
the L readings. Omit an empty point. Call the
description Cⱼ. In particular C₀ is known. All
these C choices are finite because the new lines
of e occur only on S.

We give the rule using that centre alone. Take P
on the base, the initial block, the subsequent pairs
B,H with their specified types, and the available
side points of preceding records. These points will
be defined inductively. One **production** for the
next record i is the following bounded comparison.

* Take a selection as in the second test of section 1.
  Its placement at x has the tied number on Bⱼ on
  S, greatest among the selected numbers on this
  line. Here j = i−1. Use the clips of that test.
  The indices on different placements can coincide.
* For each side name v and for w itself keep its
  additional readings outside its set T, where T
  for w is S. Take the actual old positions of
  its first emissions there. A reading at the
  designated tied number is already in T.
* For each such name require a **production shadow**
  in the old passing closure. It has the specified
  additional positions, and a tie on Hⱼ for
  `T ∩ F`, absent on `T ∩ L`. It has no other
  readings. The tied number on Hⱼ is distinct
  from any other numbers of this shadow on Hⱼ.
  An empty shadow needs no premise. Require all
  comparisons of the additional positions for
  this name, including orders and colours of
  base keys. Require one shadow at a time.

Record the order and supports of the side lines
and the incoming and outgoing choices Cⱼ,Cᵢ.
Record for each side point its additional data
on R by type. For an additional reading on a line
of this centre outside R, record the line kind
and whether it is from the initial lines, the
incoming pair or a specified line identifier at
some **strictly earlier record** in the encoding
of section 5. In the last case include the colour
information needed for that line and whether it
is read forward or in reverse on that track.
Do not record the earlier record position.
There is at most **one** such flexible coordinate
over the entire production by (1). We can keep
any other finite choices needed to distinguish
line cases. Do not include an earlier letter
recursively as part of its own alphabet. The
bounded line pattern alone suffices.

For this fixed old word and a fixed next letter
use the following rule.

> The letter is enabled if it has a production.
> Give its new B,H pair the types with Cᵢ. For
> every side point admit its raw type from **every**
> production of this very letter on the same old word.

This can permit two different old records as
additional positions even though one activation
used only one of them. We next prove the rule.
All points of a type may use its arbitrary
admissible positions in R, including keys.

### Latest line

Among the possible productions of the letter,
use one having the **latest line in the order
on its track** at the flexible coordinate.
For a fixed word there are only finitely many
record positions. They need not have been
ordered this way in time. All other coordinates
on the centre's own previous lines are fixed
by the letter, and the additional coordinates
on R are handled separately. If there is no
flexible coordinate use any production.

Suppose we are asked for finitely many old
raw points and finitely many new points allowed
by the rule. Use induction on the record count.
For each new requested point reserve the production
shadow of the production that admits **that**
point. For a request on Hᵢ use the w shadow.
Give it the desired additional readings, with
their exact numbers. Extend to fresh distinct
Hⱼ numbers as required. The extension works
also for a shadow with another position on Hⱼ.
Every required type is in the old closure.
Positions of distinct requests were disjoint.
This is why justifying the production shadows
separately was enough.

Now take the selection of the chosen latest
production. On every key set of R move **all**
its keys later than every reserved or retained
key on that set, preserving their order and
colours. This works simultaneously on all
tracks of R by [section 1 of the lemma](runs.md#operations-on-these-descriptions).
On every shared fixed or old record line move
the numbers of its selection after all retained
and reserved numbers of that line. This keeps
the incoming trigger last on L and its number
greatest among the selections on Bⱼ. It does
not move an old record index. By the old promise
and P the selection and reservations can be
obtained together.

Activate once. Only the marked L tracks can
stop, after all retained positions there.
Split each emitted name into the requested
copies on its new line. For w use the Bᵢ
copies first and the Hᵢ copies second. Clip L
after the Bᵢ copies, omitting the second group
on L. This is a prefix since w was last there.
On F both groups occur before any new after
siblings. For each new point identify its copy
with its reserved shadow, when nonempty.

* On T its own fresh reading wins wherever
  requested. All the new lines, even those
  after w, precede Hⱼ on F. The shadow is
  absent on the relevant L readers.
* On additional readers its shadow wins. For
  a key in R we moved the activation to a later
  key of the same set. On fixed lines we chose
  later numbers. For the one flexible position
  we chose a line at least as late as any
  requested there, using later numbers in case
  of equality. Thus even a request coming from
  **another** production gets its exact earlier
  position. The extra readings of w for the
  Hᵢ copies obey the same rule.

This produces all the required points together.
There is no need to choose one new activation
for each possible earlier position. In particular
there is no requirement that the sources of the
earlier positions be independently permutable.
The same reasoning works with the other centres
retained. Their raw requests can be left unused
in this activation, since any extra positions on
their L tracks are in R before their own cuts,
and no other centre uses the new lines at e.
More precisely, while acting at e, requests from
other centres on **L of e** can use only regions
strictly before the marked end there. Retain
them and place the comparison late on shared
base lines. Induction on the total number of
productions proves the joint promise for all
centres, in any order interleaving the separate
constructions.

## 4. Recovering the choices of a concrete run

As in [the previous projection proof](lists.md#4-covering-a-concrete-stable-part),
use every subset A of the centres, and every subset
J′ of A. Work in the passing closure on R and the
raw records of A, with their initial blocks.

* Suppress a centre outside A. Delete its entire
  region on its L tracks. On F put that region,
  in its actual order, on H₀. This includes any
  readings that stay on H₀. They remain after
  those moved there from its left.
* For a centre in A retain the assigned lines.
  With j consumptions, keep the current mark
  on Bⱼ if the centre is in J′. If not, hide
  the marked site, dropping it on L and putting
  it at the **front of Hⱼ** on F. Keep the
  earlier positions on Bⱼ.
* Retain all ordinary readings. Use one point
  per name with a nonempty projection.

The assertion is that these points, with their
required comparisons, are available together.
There is one mark per clipped track. Its own
region is final there. Any other retained centre
on the track is earlier. The deletions are to
prefixes. On F of a suppressed centre every
event in that region passes on every reader of
F reaching it. Indeed the origin of a different
mark lies outside the region and could not enter
it. Thus the pass test gives a common numerical
subdivision on H₀ for all these readings. This
holds also for simultaneous emissions in opposite
orders on the omitted L tracks.

At entry use the two halves and minima of initial
block points and their shadows. Splitting a mark
uses the shown version of the parent for earlier
copies and the hidden version for later copies.
For each individual child of a split these choices
can differ between centres. They stay uniform on
the tied readers at any one site. The copy at
the surviving mark uses the indicated choice of
J′. Place its hidden number first on Hⱼ when
required, before the new right siblings. Take
the corresponding ordered subdivisions. Other
splits are ordinary. This is the [split argument](centres.md#6-why-the-separate-words-suffice)
with Hⱼ in place of a stationary right line.

Now consider one operation. Call its consumed
centres E. In the old projection hide all their
marks, leaving the other choices unchanged. This
selection passes everywhere. For each new name
v it gives a point zᵥ if nonempty. A first
emission at a hidden site on F takes its old
Hⱼ position. The pass test gives consistent
subdivisions for any number of these readings.
If E is empty this already proves the assertion.

Fix e in E. Use just that centre, with its mark
shown. On S the selected placements up to and
including the marked site retain their order.
Another suppressed centre at which this track
is marked can only omit **later** positions.
On other tracks any omissions are to prefixes
as well. This gives the isolated production
selection of section 3. Its Bⱼ trigger is last
there among the selected numbers since right
siblings of the mark are on Hⱼ. All retained
stops are at that trigger on L. All side readings
at the trigger agree with the concrete lists.
The second test therefore applies to this selection,
even when the whole original step consumed several
centres.

Keep e alone but hide its mark. This gives all
the production shadows by passing. Indeed it
just removes the last placement on L and moves
the F reading to the front of Hⱼ. All additional
first readings for each v are unchanged. Other
placements on Hⱼ use distinct numbers. Thus
the production succeeds, and its side point
types are among those admitted, whether or
not that production had the latest flexible
line. Make this choice of letter separately
for each consumed centre.

Return to any A,J′. For each new name v take
zᵥ and its following additional contributors
where they exist.

* For every retained centre in E at which v
  is a side name take its newly admitted point,
  **also for a side name after w**.
* For every such centre with v as w take its
  new Bᵢ point if shown or the Hᵢ version if
  hidden, with empty points omitted.

Use the minimum, omitting the name if there
are no contributors. For v the indicated
trigger sets are disjoint because they are
sites of first emissions on their readers.
On these sets the new position wins whenever
wanted. On F the old Hⱼ reading is later even
than Hᵢ and the after list. On L, zᵥ has no
reading at this site. When the new w is hidden
there, the Hᵢ version has none on L either.
A contribution made with this centre wholly
suppressed can have only an even later H₀
position on F or no reading on L.

On all remaining readers take the required
positions from zᵥ. The additional positions
of the isolated contributions are on the same
lines, moved later to H₀ by suppression, or
omitted by the final cut on L of a suppressed
centre. This follows by considering the **one**
first emission on that reader. There is no
extraneous reading when zᵥ is absent outside
the new block sets. On the same old lines use
later auxiliary numbers. Choose all auxiliary
base keys in common entries later, keeping their
own comparisons. This gives the precise comparisons
in the projection by minima. Use the concrete
subdivisions to choose disjoint numbers for the
resulting points. The simultaneous promise from
section 3 and P proves the induction.

With all centres retained and shown, the result
covers the required concrete family. In particular
the actual ties of every current mark, on the
respective final B lines, have been kept.

## 5. Calculating the words

Here we prove the regularity needed for [the
two-direction lemma](runs.md#2-input-to-the-lemma).
There is no a priori length bound. Work on one
centre at a time, keeping the base fixed.

### The incoming pair goes in the next record

The following encoding avoids a test for the
immediate predecessor of a letter. Keep the
initial B₀,H₀ fixed. Use a state consisting of
a first flag and C for the current pair. The
state after a consumption is no longer first.
The letter for consumption i contains its
incoming and outgoing states. Include its
side lines as described in section 3. If not
first also give this letter the **incoming**
Bᵢ₋₁,Hᵢ₋₁ lines. The final state supplies fixed
lines for the last outgoing pair, except that
with no consumptions we already have B₀,H₀.
Use these orders within a letter, omitting
absent lines.

```text
forward list    incoming B,   before siblings
reverse list    after siblings,   incoming H
```

On every track the forward list reads the
letters in increasing order. The reverse list
reads them in decreasing order. Between them
is the final pair, on the tracks using it.
B₀ precedes the lists, H₀ follows them. The
usual membership restrictions apply, in
particular the L tracks have neither H nor
the reverse list.

To test letter i on its prefix, use the pairs
and side lines of all letters strictly before
i, and **just the incoming pair at i** as
the current one. When first, use B₀,H₀
instead. Give this pair the C of the incoming
state in the letter. This test does not inspect
letter i−1. Requiring state agreement across
successive transitions and the correct first
flag is a separate finite automaton condition.

### Positive predicates

Use arbitrary words on the finite alphabet of
these letters for the following computation.
Take the indicated pair types directly from
the incoming states. On words not representing
a path there is no assertion yet of simultaneous
availability. Give the following predicates by
simultaneous least closure.

1. For a position i take a predicate for each
   possible **type of one point** in the old
   diagram just described, with the positions
   of all record coordinates as variables.
   Its base is R, the initial lines, incoming
   pairs as just specified and side points from
   the second predicate at positions j strictly
   before i. Close by P.
2. For a letter at i take a predicate for every
   raw side point which a production there can
   give. Also take a predicate for the existence
   of any production of that letter. Choose the
   bounded comparison and check the requirements
   of section 3 on the first predicates at i.
   Output the actual earlier position in a side
   point as a **marked variable** of this test.
   No stored pointer is inspected.

There are finitely many predicate forms. A point
has at most n coordinates. Record positions
use marked variables, line identifiers and
comparisons of positions. The order on a track
is read from the forward and reverse lists and
the finite letter data. Points on the same line
use finite weak orders of numbers. On R use
the extra finite key comparisons of section 2.
All rules check bounded selections with exact
supports and finite order comparisons. They use
unions, intersections, adding marks, equality
or strict order of marks, and forgetting marks.
In particular the trigger is greatest among the
**chosen numbers** on its line. There is no
test for an empty interval between marked letters.
Whether a line is absent on a specified reader
is fixed by the letter. No rule uses a negative
premise about the point predicates.

For precision take the basis algorithm of
[the word lemma with zero fields](pointers.md#2-effective-positive-tests).
Represent a tuple of marked positions by the
set of marks on each letter. Require each mark
once, allowing several on the same letter.
Use subsequence on this finite decorated alphabet.
An atomic comparison needs only the marked letters.
For intersection enumerate all interleavings
of basis words with allowed coincidences and
consistent marks. Adding marks works the same
way. Forgetting a mark drops it in the basis.
These are exact by taking the union of the
images of witnesses in a common word. Start
the rules at the empty predicates and discard
covered additions. Strict additions terminate
by [Higman's word theorem](https://doi.org/10.1112/plms/s3-2.1.326)
as in [the component proof](centres.md#marked-finite-words).
All resulting predicates are regular and increase
under insertion of unused letters. Equivalently
each asks for one of finitely many subsequences
with the prescribed marks.

On words with correct state agreement, the
predicates compute exactly the forward rule.
Induct on i. With the previous raw types given,
the first predicate gives precisely P on the
available prefix. The second predicate then
enumerates exactly the stated productions,
using the **actual** prefix, and includes all
their individual raw types. Conversely a finite
derivation of either predicate uses only its
P inferences and productions at strictly earlier
positions when referring back from a prefix.
There is no dependence of the availability
of an incoming pair on a later computation.
The letter's production must itself be legal
at the earlier step where that pair was made.

Intersect the state-path language with the
condition that every letter has a production.
This is regular. To exclude a failed position,
mark one, complement its regular existence test
on correctly marked words, forget the mark,
and exclude the resulting language. This is
**after** the least closure, never in a premise
of it. Keep each final state separately. The
empty word has the initial state and needs no
guard. On every accepted word all incoming
pairs are justified, by induction from C₀.

The raw types on the full word therefore satisfy
the hypotheses of the two-direction lemma.
Use the second predicate for side points, the
letter data for the pairs, and the fixed lines,
including the final pair, by type. In particular
a side point with a specified earlier position
has an increasing marked test. A regular test
of the **exact latest** earlier position is
neither required nor asserted.

## 6. Composition and the bound

Apply [the finite-state path construction](runs.md#3-construction)
to the independent words of all centres. The
two-copy argument in [its simultaneous proof](runs.md#4-why-this-is-simultaneous)
gives finitely many descriptions of section 2
again, with every key set increasing on all its
readers. Use P on them. This is essential for
using them as R in another stable part. Just
letting the old key order reverse on some tracks
would invalidate moving all selected keys later
in section 3.

In coverage, a tie in an interior record read
in both directions can be split. It is not
a marked tie. At the end every current mark
is on a fixed final B line, where the construction
keeps its precise tied readers. In the next
part keep the new sites of all other positions.
Such a split introduces no new reader at a
mark and no new tie anywhere. A later marked
site still descends from its own old marked
site. Thus the intervening changes counted
in section 2 still occur, or one can simply
allow all bounded comparisons up to that
budget. The test is uniform over the possible
partitions of readers.

The [bounded change construction](lists.md#5-handling-a-change-of-readers)
and [bounded individual steps](dense.md#7-bounded-individual-steps-between-intervals)
apply by fixing the finitely many keys touched
in their comparisons. This also allows the
cuts at the start of another stable part.
Only finitely many descriptions are passed to
the next stage. The number of stages was already
bounded. Check terminal fillings on the finite
comparisons of at most r points, one first
constant per track needing one, using the
[finite unary library](insertion.md#free-unary-operations).
With no tracked inputs there is no interval
calculation.

This decides existence on the stated prepared
list. A positive decision gives a witness by
lifting, or by fair enumeration after the
decision. Expand implementations, restore the
supplies and use the [closing and pure witness
checks](source.md#bound-in-the-original-rules).
For a witness of long ground head depth D and
M ≥ 1 bounding the tests from one row to any
one child in [the original rules](tokens.md#2-a-smaller-kind-of-move),
the computable sufficient bound is

```text
(q+r) M^D   on success,       0 on failure .
```

Use the [finite preparation](rows.md#3-removing-nesting-from-the-input)
for nesting where the alternatives are covered.
This conclusion does not assume a global depth
bound on negative instances.

## 7. A third reader can block copying

Use the [re-entering supplies of the copying example](copies.md#4-a-family-with-repeated-calls-and-arbitrary-many-tracks).
Here are the full rows, adding one r reader.
Use `S = o → o` locally for the type in the example,
`C = S → S → o` and `Y = S → S → S → C → o`.
Write `K z = λx.z` for x fresh, `Z = K b`.

```text
      y a f w c                                  e k m
q     c I (λx.f (a (w x)))                       g (λx.k (m x))
t     c (λx.c I (K (f (a (w p))))) Z             k (m b)
s     c Z (λx.c f (λz.w (a z)))                  m (k p)
l     c I Z                                      k p
r     c (λx.f (a x)) I                           k p
```

There is one before test q and four inside
tests t,s,l,r. Y has order four. Abstraction
over y,e gives order five. Use the dark
probe table of that example, now with another row.

| Track | empty | 1 | 2 | 12 | 21 |
|---|---|---|---|---|---|
| t | z | z | b | f a w b | b |
| s | z | b | w a z | b | w a f z |
| l | z | z | b | b | b |
| r | z | f a z | z | f a z | f a z |

Passing lists at 1 extend to fa, at 2 to wa.
For a marked site at 2 the only possible readers
of its common new name are t and s. A name
seen there by t can be read elsewhere by s only
for f. A name first seen by s there is already
in the same t list whenever t sees it at all
in the clip. At a marked site at 1 the possible
readers are s and r. Only a on r can be read
elsewhere by s, and f on s occurs at 1 on r
if present. Thus the second test holds. Passing
to fewer tracks does not affect this reasoning.
If some side argument is a constant at d, the
[side argument reduction](shadows.md#8-input-family-and-return-bound)
omits slot 2. Then at the only possible event
the t,s,l tracks give no names, and r alone may
give a list from f,a. All tests still hold.
Terms with no new functional slots use the
[ground-hole reduction](blocks.md#zero-new-inputs).
These are sufficient operations for the actual
input with the full finite source list.

### A conflicting history

Start at `e k m` using the two gap names k,m.
Put 1 at k and 2 at m. The dark step sees

```text
t    k: empty,    m: f a w        stop
s    m: w a,      k: f            pass
l    k: empty                     pass
r    k: f a                       pass .
```

Follow w on t. At the site of m the reader set
is t,s. The letters a,w occur in opposite orders.
The f point requires its s reading at k. A copy
of w in either f or a would introduce w on r,
where there must be none. Hence on t and s alike
the only origin of w after any word replacement
of the new names preserving these lists is w
itself. This defeats [the copying test](copies.md#copying-test).
The four requests q,t,s,l still exclude starting
with e and exclude the direct replacement of the
operation, by [the two triple relations](copies.md#5-one-higher-call-really-is-needed-in-an-example).
Adding the r test on these same parameters cannot
invalidate those exclusions. The term `λy e.y I I I e`
passes r too.

For the pointed histories use [the longer terms](copies.md#6-longer-witnesses-and-checks)
with no copying. For n calls let A₀ be the
initial anchor k and the successive marks be
v₁,...,vₙ,W. For i > 0 the first slot uᵢ is
placed just after Aⱼ for a chosen parent
`j = pᵢ < i`, in increasing child order. More
precisely A′ⱼ composes Aⱼ with these uᵢ. Begin
with `e A′₀ v₁` and wrap for i = 1,...,n in

```text
y A′ᵢ Fᵢ vᵢ₊₁ (λuᵢ vᵢ. [preceding body]),    vₙ₊₁ = W .
```

Each binder encloses the uses it supplies since
its index is greater than the parent index.
Read the inside words with b in the t operation
and an open suffix z in e. They are

* t reads `A₀ F₁ A₁ ... Fₙ Aₙ W b`.
* s reads W, then the anchors in decreasing
  index order. After each Aⱼ come all Fᵢ with
  parent j in increasing i. Finish with z.
* l reads A₀ z. The r word is the tree traversal
  starting at A₀. At Aⱼ first read Aⱼ, then
  for each child i in increasing order read Fᵢ
  and traverse its subtree. Finish with z.

The table proves this inductively. On r slot
1 introduces f a at precisely its chosen anchor
and slot 2 is absent. With all parameters A,F,W
given I and the actual t, s, l, r supplies, the
closed inside tests all return p and q gives
`g I`. No hypothetical ordering of the arguments
of a callback is used.

In particular for i > 1 choose pᵢ = i−1.
The s reading of Fᵢ at the previous A lies
on the reverse list, while Fᵢ on t occurs at
the new marker. This is the adjacency pattern
of the [failed pointer comparison](turns.md#the-wrong-direction-for-a-pointer).
Earlier anchors furnish other choices. Section 3
uses one latest choice within each fixed letter
and makes the earlier readings by its shadows.

### Checking more than one request at once

There is a direct term test of this last point.
After the n calls above, use one more main call.
Use a list of m new names `D₁,...,Dₘ`, and assign
each a desired old parent j between 0 and n.
Use one extra call per D before this last main
call, in the order 1 through m from inside out.

* In place of the old final W put the new second
  slot v followed by the second slots of the m
  extra calls, in order. On t the part after v
  can be discarded by the main stop.
* After the existing children at anchor j put
  the first slots of the extra calls requesting
  j in order. At anchor 0 put the first slot u
  of the main call **after all of these**.
* An extra call for D has arguments `I,D,I`
  before the callback. The main call has a fresh
  anchor, the composition of all D in order,
  and a fresh final marker. Its u,v binders
  enclose every extra call. The displayed
  [implementation](latest.py) uses distinct
  variable objects at every abstraction.

The main 1 placement is at the end of the anchor
0 group on s. The extra calls place each D in
its desired group on s and after the old children
there in the traversal on r. Those positions win
against the repeated emissions from the main
placement. On t the main 2 is before the second
slots of the extra calls and supplies the D's
in their common order, then its own anchor and
marker, then b in the dark test. These readings
follow by the probe table also when the first
extra stop on t has already removed the second
slots of later extra calls. On l only A₀
survives. This is an explicit family, not a
claim that every production has this syntax.

## 8. Checks and limits

Run [latest.py](latest.py) and [runs.py](runs.py)
with `python3 -B`. The first checks 50 typed
probes and 17 isolated marked cases, including
three with a reading in (1). Of 4,096 copying
maps on the displayed words five preserve
the lists and none separate w. It checks 153
terms in 612 open readings and another 596
simultaneous constructions in 2,384 open
readings. The closed checks give 240 rows
by two evaluators and 48 packed equations
at J. See also the [walk tests](runs.md#5-bounded-checks)
for the use of path components.

The decision proof is ordinary mathematics
for review. These are bounded checks of terms,
individual steps and components. They do not
implement the entire decision or check it in
Lean. The proof needs the latest choice
**simultaneously** for all earlier record
positions of one letter. Two different positions
could prefer opposite directions. The next
question is whether such trade-offs can be
removed or represented without assuming a
common maximum. Conflicting passing lists and
different before erasures are separate issues.
