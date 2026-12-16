# Several inputs with a new name at a stop

**Ordinary argument for review at J.** The [one-word
calculation](shadows.md) allowed only one inside input
which could receive a constant hit from a unary expression
transmitting before. Here there can be **arbitrarily many**
such inputs. We impose a different condition, on first
emissions at a single placement. One new name can appear
on many inputs, including at many stops, as long as the
events meet the test in section 1. Other inputs may pass
that placement without seeing the name. The positions of
its appearances can have different histories on every input.

We obtain a computable sufficient bound on simultaneous
local returns in this case. In the middle of the proof we
compute the possible output words of an entire sequence of
operations. This makes the calculation usable **between**
steps with no restrictions on their event lists. A bound
on the number of those unrestricted steps must already be
available, as for the operations carrying surviving pins.

### Idea

Choose a prefix on each input. The calculation of those
prefixes is the [finite closure of positions](dense.md).
It also supplies copies, called shadows, which allow
one index to be used repeatedly. After certain stops,
an additional word can develop after the chosen prefix
on each of several tracks. The main points to check are

1. how to make the first letters of these words, even
   when the same old placement starts several of them,
2. how to build the words independently and then get
   the **same** name back on different tracks, and
3. how to describe their full range by finitely many
   diagrams for the next calculation.

The first two points use that repeating an index after
its first use leaves the scan unchanged. The third uses
a finite calculation on one alphabet at a time. A rule
at a letter only needs witnesses to its **left**. Within
one block we can supply every permitted letter in any
order. A finite graph describes the possible sequences
of blocks created by stops.

## 1. Setting and test

Work with the [prepared problem](rows.md#1-terms-and-levels)
at `J = λg.g (λx.x)`, with one atom o of order one,
arrow order `max(1+domain order,range order)`, αβη
equality of long forms and simultaneous substitution
avoiding capture. J has order four. The unknown has
order at most five. Its leading parameters are called
globals. Let `S = o → o`, I its identity, b a spare
and p the inside pin. Neither p nor g is available in
the answer. Take q ≥ 1 before requests for `g I` with
one common tuple d after erasing g to `λu.b`, and r
inside requests for p. The auxiliary h has b at d
and p inside, implemented by a common answer to the
inside requests alone. Reject if there is none.

Use [the starting list](source.md) and [exact
insertion](insertion.md). We recall the conventions
to specify exactly which tables to test.

* On each currently required input, called a track,
  a state has a word of unary gap names and endpoint
  b or p. Keep only first occurrences. A name has
  one common filling. At the end each filling is an
  implementation from [Γ](insertion.md#free-unary-operations)
  with identity before on d. Include I. The first
  nonidentity on a track must return p. With none,
  the endpoint must be p.
* Give a name I to delete it. Split a name into any
  number of copies, in the same order on its readers.
  Identify names by using a common filling, retaining
  the earliest occurrence on each reader. A fresh
  common name at the front is allowed. Shortening
  any track to a prefix and giving it endpoint b is
  a sound weakening. Passing a test on the weakened
  state suffices on the original one by monotonicity
  on all fillings.
* A step has k indices, and some fresh unary gap
  names w. It transmits `C I ... I` on d when the
  w's are I. Its table uses probes
  `C = λv₁ ... vₖ.ρ(v) z` on reduced words ρ of
  indices, acting by composition from outside in,
  with z fresh ground. Each result is a word on w
  ending at z (pass), b or p (stop).
* Choose copies of old names as placements. Give
  each chosen copy one index and consume it, leaving
  the other copies. This is the same insertion on
  each track reading that copy. Scan the empty probe,
  copy unselected pieces, and at the first occurrence
  of each index update the probe using the ordered
  list of indices seen. Call such an update an event.
  Emit the probe word, keeping just first appearances
  of new names. On a stop take its endpoint and drop
  the suffix, otherwise retain the old endpoint. The
  [scan proof](insertion.md#correctness-with-re-entry)
  includes repeated calls of C. The first placement
  of each index on each track suffices. Hence rk
  placements suffice even for different orders.
* Mark at most r [live steps](insertion.md#mark-at-most-r-steps)
  and use dark steps otherwise, with p erased to b
  in that operation alone. A dark stop ends at b.
  Use [empty-probe preparation](dense.md#prepare-the-empty-probes)
  in each dark sequence. There are at most r special
  steps introducing omitted tracks, and ordinary
  intervals between them on a fixed set of tracks.
  All ordinary empty probes on these tracks pass with
  one common initial word. Treat its letters as common
  front copies, marking them already seen. Thus we
  can use the convention that ordinary steps start
  empty, with no later use of those initial letters.
  Keep an initial common front line with copies in
  reserve throughout such an interval.

Live and special steps need no test here. Any earlier
justified reduction of the operation list can be used.
On the remaining **ordinary** steps impose the following
two finite conditions. Use the list of new names first
emitted **at** an event, removing every name already
emitted on that track. Earlier indices and their orders
may be different on different tracks.

1. **Pass.** At a fixed index i, choose on each track
   any one of its possible passing event lists for i
   or no list. Their orders must extend to one order
   on the union.
2. **Stop.** If a track can first emit w at a stop on
   i, no **other** track may first emit w at i, on
   either a pass or a stop.

Equivalently use the two conditions at each actual
placement in every finite joint layout of the selected
names, allowing arbitrary incidence, orders and common
copies. This version can exclude impossible combinations
of events. Include layouts with repeated indices and
keep first placements. A repeated index is a non-event
with empty list. There is no demand on which other
indices can first emit w.

In particular for a single new name the first condition
is automatic. The second permits a stop at 1 on one
track emitting w, a stop at 2 on another emitting the
**same** w, and passes at 3 on other tracks emitting it.
We do not require a hit implementation safe on all those
tracks. The proof does not use the
[local test using gates](gates.md).

**Theorem.** Under these conditions one can compute a
finite union of diagrams sufficient for every ordinary
interval. Consequently there is a terminating decision
and a computable return bound for the indicated prepared
lists. No bound on the number of stops in an ordinary
interval is assumed.

## 2. Diagrams and the fixed prefixes

Use the [diagram convention](dense.md#3-finite-diagrams-of-positions).
A track has an ordered list of distinct lines. Different
tracks can share a line. A position is one of its lines
and a rational number strictly between 0 and 1 on that
line. A point represents one name. It has one position
on each track in a nonempty support. Its type gives
the support, the lines and the weak orders of numbers
on each line. Ties within one point are allowed.
Different points cannot use the same number on the
same line, even across tracks. A diagram specifies a
set of available types and the endpoint bits. It
allows **every finite disjoint family** of such points,
in the resulting track orders.

A single tuple gives a diagram with one line per name
and a tied type on its readers. More generally the
input diagram can come from a preceding calculation.
A finite number of prescribed comparisons can be
checked just by enumerating weak orders. Any consistent
extension of existing numbers can be realized disjointly
from other reserved numbers by density.

### Cuts

For an ordinary interval choose one of the following
options on each track.

* Keep all lines and its original endpoint.
* Make an ordinary cut, keeping all positions strictly
  before the cut and giving it endpoint b.
* Make a cut of the same form and allow an **active
  word** after the kept prefix, still with endpoint b.

Choose cuts strictly inside lines, including the
common first line when necessary. Split each original
line at all cuts globally. Treat its resulting open
intervals as separate lines, excluding the cut numbers.
Use the finite positions relative to cuts to restrict
the input types to the kept prefixes, dropping empty
ones. These projected positions are called ordinary.
A hidden occurrence can still exist in an actual
suffix. Keep the order of all ordinary positions,
including on tracks that will later have active words.

For the third option group tracks cutting at exactly
the same number on the same line. Groups may be
singletons. Ordinary cuts need not coincide with
these cuts. Require each group to have a start as
defined in section 3. A hidden suffix is only
ignored after we have accounted for the start.

### Ordinary supply R

Saturate the ordinary point types under the following
rules, always using disjoint placements. The lines
are fixed. There are only finitely many types.

* Identify up to r points by taking the minimum on
  each reader.
* Choose up to rk ordinary points with one index
  each. Require pass on **every** ordinary prefix.
  For each new name separately add its type, taking
  the position of its first emission on each reader.
  A letter with no ordinary position supplies no point.

Any desired finite disjoint family from R is simultaneously
available on these prefixes. Use [lifting through cuts](dense.md#4-choose-one-cut-per-track)
and [lifting one point at a time](dense.md#why-several-points-are-available-together).
Indeed fill the hidden coordinates of the starting
points by finite extensions of weak orders. At each
round reserve disjoint witnesses for the points needed
at the next round. Inherited coordinates of an output
fix only coordinates of its own witness, tying positions
from a single input point. Choose all other numbers
disjointly. Apply the witnesses in any order, assigning
I to unused names. Only the chosen output is required
of each. There is no stop through the kept portions.
Additional placements in hidden suffixes cannot change
the retained results. For identification use the same
proof with first positions.

This describes the ordinary supply at one interval,
without using its active words to enlarge R. The word
calculation below will use as many disjoint copies
of these types as needed, including for its final
comparison.

## 3. Starts and shadows

An active letter on track t will be represented by a
name with an active position on t alone, together with
an **ordinary label**. This label is either a type in
R not using t, or ∅. It describes exactly the ordinary
positions of the name. We will need no comparisons
between ordinary positions of different active letters.
Names that must be shared by several active words are
recovered at the end by identification.

### A joint start

For each group of section 2 try one operation on
ordinary points. Use the following finite checks.

* On each track of the group, the last ordinary
  placement is a common selected point x at the last
  open interval just below the cut. Its numbers on
  the group are tied. It receives index i. On every
  track in the group the scan passes until x, where
  it stops and emits at least one new name.
* Require pass on all other ordinary prefixes. In
  particular there is no stop on an earlier placement
  in a different prefix. Any coordinate of x tied
  to its group number but on another track must
  admit the same treatment as an ordinary position
  there. Within this last interval the tied number
  is the **greatest** of the selection, allowing it
  to be taken as close to the cut as desired.
* On each group track take the list of first emissions
  at x as the seed of its active word. For each such
  letter w compute its ordinary coordinates from
  its first appearances on all ordinary prefixes,
  **excluding** the group stops themselves. Require
  the resulting label to be available in R or empty.
  Use inherited numbers as in the ordinary rule.

These lists are pairwise disjoint by the stop test.
A letter in one list may have been emitted on an
earlier ordinary placement on another track. Its
ordinary position cannot come from x itself on any
other track, by the same stop test. In particular it
is not tied to the distinguished number of x. Ignore
other new outputs. A first placement per index per
track suffices. The starts of different groups are
chosen separately.

### A copy that does not use the active word

For every active placement we can also put its index
on a **shadow**, a disjoint ordinary point of its
label. For ∅ no shadow is needed. On every ordinary
reader arrange the shadow strictly **earlier** than
the actual active letter, in the same open interval.
Then that letter's own index has become redundant
on all its ordinary readers. The shadow is absent
from the active track's kept prefix and has no
required active position. It therefore leaves the
active placement free to do exactly what is needed
in that word.

The ordering is possible for a whole selection at
once. Guess a joint order of ordinary points and
shadows with the indicated types. Rescale the
numbers within **each** open interval to lie below
all previously used numbers there, preserving all
comparisons of that selection. Ties of one point
stay tied. This is the [repeated placement
argument](shadows.md#realizing-a-finite-calculation).
It will be used both to perform operations and to
choose final output positions.

## 4. Rules for one active word

Fix a track t with its own seed. All other active
words can be left alone. The alphabet consists of
its possible labels from section 3. Use a finite
list of rules

```text
(G,x) → A   pass or stop .
```

Here x is a letter, G a word of earlier required
letters, and A a word of output letters. At an x
in a word `U x V` the rule requires G as a
subsequence of U. It permits

```text
U x A V        pass
U x A          stop .
```

We can retain the triggering letter x at the left
by taking an extra copy. Splitting and deletion
are allowed throughout. A stop has endpoint b,
which is already the endpoint of an active track.

### Allow an earlier reading

Include one additional kind of **passing** rule.
For labels a and b′ on the same active track write
a → b′ when

* every ordinary reader in a is present in b′, and
* on each such reader the open interval of b′ is
  earlier in that track's list or is the same as
  the interval of a.

No comparison is required across different lines
on different tracks. The label b′ must itself
be available. Include the rule with empty G,
trigger a, and one-letter output b′. It is
sound. Split the active letter, keeping a copy
on the left. Identify the next copy with an
ordinary shadow of b′. On a reader common to
both choose the new position earlier than the
old one, which is possible by section 3. The
minimum then has exactly type b′, including
its ties. It can gain ordinary readers. The
required active reading is unchanged. This
also works from ∅. It does **not** allow the
loss of an ordinary reader.

This operation is needed when an occurrence on
an active word is split and its ordinary positions
lie across a future cut on a different track.
The two copies can then need different labels.
The completeness proof uses the rightmost
possible projection first, so later corrections
always have the permitted direction.

### Compute the rules

Choose an operation with k indices, ordinary placements,
and a list of placements on this one active word
labelled `G x`. Give each one index. Include a distinct
ordinary shadow in the selection for each nonempty
active label, receiving the same index. Use at most
rk ordinary placements apart from shadows and at
most k active placements. Test a disjoint joint
order of all the ordinary points and shadows.

On the ordinary prefixes require pass using the
ordinary placements and the shadows. For t continue
that scan through the active list. Require every
active placement to be a first event, passing up
to the last one. The last event gives the mode
and A. Keep only its **first emissions**, in order.
Give each the ordinary label computed by the
ordinary scans. These labels are in R or empty,
since the ordinary scans pass. They have no
ordinary t position, since t first sees each
of these letters in the active part.

Every rule is sound by the shadow construction.
Retain copies before earlier placements as well.
Unneeded outputs can be deleted. There is no
active event on another track. Its ordinary
prefix passes and its active letters are simply
copied. If required letters of G use equal labels,
use distinct copies. Requiring a subsequence
without adjacency is enough.

### Why one output event at a time suffices

Consider a step of a concrete run after fixing the
ordinary prefixes. Suppose its ordinary projection
passes and the ordinary positions of all its
selected names have types in R. Keep one active
word t. Whenever one of its events is needed,
choose the ordinary positions of the full step
and the active placements through **that event**.
Use the actual ordinary positions of those active
parents as the positions of their shadows in the
finite order test. A selected name with an ordinary
position but no retained active placement on t
is just an ordinary placement in this calculation.
In particular this includes any later active
placements whose ordinary coordinates affect the
predicted output. This choice of positions is for
reading the old step. For printing a run the
numbers of an entire selection can be made earlier
as explained above.

Discard redundant ordinary placements, keeping
the shadows of active selections and the first
placements of each index on each ordinary track.
Only the first occurrence of an active index on
t that is new there is needed. Thus the stated
finite bounds suffice. The ordinary results are
unchanged, including the positions of first
emissions. The t result through this active event
is unchanged. Any later active events can be
omitted. This gives the indicated rule.

Apply the rules for the required events from
left to right. Every earlier placement can be
retained as a letter to use again in G. All
earlier events through which we must continue
pass. Later positions survive them. Each new
list is inserted in its intended order and can
be kept while processing later events. The first
actual stop needs no later active position.
Delete the extra old copies at the end. In
particular, continuation after a passing event
does not call for a guard to its right. This
left-to-right simulation is about one idealized
word of labels. The other active words are
handled by separate uses of the same argument.

## 5. A finite description of all outputs of a word

Here we prove an elementary word lemma for exactly
the rules of section 4, independently of matching.
For a fixed seed, the obtainable words form an
effective finite union of languages

```text
A₁* A₂* ... Aₘ*
```

with each Aⱼ a subset of the finite alphabet.
Empty words are included. An occurrence of a
letter in the seed or in the list appended by
a stop starts a **block**. A block accepts any
word over its alphabet. Passing steps enlarge
a block, and stopping steps can start new blocks.

### Saturate a single block

Suppose the already fixed preceding blocks have
alphabets A₁,...,Aⱼ. To append the block of seed
letter a start with `B = {a}`. Whenever a passing
rule `(G,x) → F` has x in B and

```text
G ∈ A₁* ... Aⱼ* B* ,
```

add all letters of F to B. Use the least closure.
No guard to the right is tested. The finite
description can remember membership of every
word of length at most the maximum guard length
in the product of preceding blocks, initially
just the empty word. Appending B* updates this
information by trying all splits of such words.

Any finite word over the saturated B is available
in this block, together with arbitrary finite
words needed in the earlier blocks. For the
initial singleton use splitting. To add a letter
from F, choose earlier guard witnesses as allowed
by the displayed membership. Reserve the required
part in B followed by an x. This can be done in a
separate subword for each desired new letter, in
the desired order among all old letters. Realize
these finitely many subwords together by induction.
In each preceding block the finitely many guard
requests and desired old words can just be
concatenated. Use fresh copies for the different
requests. Apply the passing rules, keeping each
chosen letter. All other requests survive.
Delete extras. This proves the assertion one
strict addition at a time. The reverse inclusion
for passing rules follows from closure at the
block of the triggering x.

### Stops and finite control

Begin with the block list of the seed word,
saturating each in order. At a stop choose a
block B containing x with the same guard test
as above. Retain the list through B, discarding
all later blocks. Append one new block per
letter of F in order and saturate as usual.
This is sufficient. Keep any desired earlier
words, supply the guard and x with the trigger
at the end of B, then use the stop. The retained
B can supply any finite word, including all
guards still needed in new blocks. This is
possible because witnesses at B are constructed
**before** taking the stop. It is necessary as
well. In a concrete derivation keep the block
of every surviving letter. Splitting or deleting
a letter preserves its allowed placement, using
empty subwords as needed. Passing outputs stay
in the trigger block. A stop uses the indicated
test there and deletes its suffix.

There is a finite automaton generating sufficient
lists. It emits any prefix of the initial block
list, then any number of times uses an allowed
stop at the **last** block and emits a nonempty
prefix of its new list. It remembers just the
last alphabet and membership data for earlier
blocks. List choices and unfinished portions of
a list are finite. It can finish at any stage,
including after the empty initial prefix.

To check completeness, take any list with a
derivation by the preceding truncation and
append rules. Every prefix of this list already
has a path in the automaton. This holds for
the initial list. After a stop, a prefix ending
in the retained part needs only an old path.
A prefix extending it takes the old path to
the trigger block and uses its stop transition.
The guard depends only on that prefix. Conversely
an automaton path is realized by keeping only
the desired prefix after each append. Drops of
whole trailing blocks are deletions. Empty
appends can never help, since stopping there
only drops a suffix of letters.

For each transition emitting a block B allow
arbitrary words of B*. This gives a finite
automaton for the exact language, already closed
under subsequences and repetition of any one
letter. To return to a finite **union of products**
use the strongly connected components of the
block graph. Within any component we may visit
any finite list of internal edges in any order,
joining them by paths with empty outputs.
Hence the internal contribution is precisely
the star of the union of their alphabets, from
any entry vertex to any exit vertex. An edge
between components contributes its own star.
Use all paths through the finite acyclic graph
of components from entry to acceptance. Split
multi-block transitions into single-block edges
before this construction. This proves the lemma.

The calculation needs only finite automata.
For a more general result on effective downward
closure for context-free grammars, see van
Leeuwen and Courcelle, as discussed by
[Bachmeier, Luttenberger and Schlund, sections 1–3](https://archive.model.in.tum.de/um/bibdb/schlund/LATA2015.pdf#page=2).
Here the block proof also gives the placements
needed for reconstruction.


## 6. Return to diagrams and print one run

For each active track choose one product from
section 5. Add one new line per block after the
ordinary prefix on that track, **private** to
that track. Its endpoint remains b. Keep the
ordinary lines and R. For each active label
allowed in a block, take the type of a new
point with one coordinate on the new line and
the indicated ordinary coordinates, if any.
Close this diagram under identification by the
minimum rule. Use at most r contributors at
a time. This is a finite closure on fixed lines.

Here is a simultaneous realization proof. Request
any finite disjoint set of output points. First
undo the final identifications, reserving
disjoint parent points as in the supply lemma.
For each active track and block ask for the
letters in the requested order. By the word
lemma and section 4 there are finite plans for
these words, **independent for different tracks**
after the joint starts. At this point keep all
active names distinct. We still owe the chosen
positions of their ordinary coordinates.

Choose numbers in the following order.

1. For each joint start fix its selection, with
   the group trigger as close as needed to its
   cut. Place the selections disjointly. Require
   the trigger number closest to its cut from
   below among all positions in that open interval.
   No two groups claim that same end of an
   interval. The greatest-number requirement
   in section 3 and density give these choices.
   All other ordinary positions on each group
   track precede its trigger. This includes any
   used by other starts. On a different track
   the same number may itself be an ordinary
   placement, still strictly before that
   track's cut if it has one.
2. For all the word operations, in any interleaving
   of their individual plans, choose each joint
   selection including its shadows earlier within
   every open interval than **all** numbers of
   previous selections there. Inherited positions
   and their copies can use small neighbourhoods
   disjoint from later requests. At one event,
   coordinates of several ordinary outputs may
   be separated in their common passing order.
   Position ties for each one of them are kept.
3. For the final points, after undoing identifications,
   put all requested ordinary coordinates earlier
   still, within their open intervals. Preserve
   their whole joint comparison. For an ordinary
   point reserve the point itself. For the ordinary
   coordinates of an active letter reserve a final
   shadow of its label at **these** positions.

Everything needed from R in these finitely many
steps can be prepared together by section 2. Use
the joint starts. Even when a trigger is read on
other tracks, their ordinary scans pass. The
other required starts still have their positions
before the cuts. The seeded letters have the
specified ordinary labels. On a group track
the active part starts just after its retained
ordinary prefix. There is no claim about extra
ordinary positions **between** the trigger and
the chosen cut, since none were requested there.

Use the rules as in sections 3 and 4, including
the extra shadow for each change to an earlier
reading. Every later shadow is earlier on each
ordinary reader of
the active placement it repeats. Its concrete
index is therefore redundant on those readers.
An unselected active letter remains in place
except where a stop discards the planned suffix
of its **own** word. Stops occur only in the
active part where this is intended, or in an
ignored suffix. In particular no earlier stop
can delete another letter's required ordinary
positions. Extra names omitted from a plan can
be left unused.

Finally identify each active letter with its
reserved final shadow. This puts all its ordinary
coordinates at the requested positions and does
not introduce any additional active occurrence.
Thus **arbitrary joint orders** of the promised
ordinary coordinates are available, even if the
first realizations from the word plans had other
orders. The private line records just the order
on its one track. Perform the final identifications.
This yields the requested common names. Restoration
of weakened suffixes is sound by the insertion order.

The structural reason one can join active words here
is that a single required letter can be obtained
separately on each such word with the **same ordinary
label**. A separate arbitrary renaming of actual
track occurrences in a term would not be sound.

## 7. Completeness for an ordinary interval

Fix an actual finite run of the ordinary steps.
Use first readings, and as usual we can keep unused
copies with I, with one common first copy always
reserved. Split before inserting so every placement
uses a separate copy. No extra identifications
are needed for this direction. We show that one
output diagram represents the final tuple, allowing
deletion of any positions not requested. The argument
first chooses all the cuts, then proves that the
rules generate enough points and words.

### Choose the cuts in the actual run

Take disjoint small open intervals for all distinct
numbers of the initial points, using identical
intervals for tied coordinates. Use the
[nested interval construction](dense.md#nested-open-intervals).
A split takes ordered subintervals, the same for
tied positions. For each placement, its reserved
intervals may be different on different tracks.
Inside one identical reservation use disjoint
subintervals for new letters. Continuing outputs
have a common order by condition 1. A stopping
list is disjoint from every other list at that
placement by condition 2. Hence the orders can
all be extended together. Tie occurrences of
the **same** output from the same reserved
interval. First appearances from different
reservations keep distinct intervals. Give
unused space on both sides and between subintervals.
These choices concern a finite run only.

Trace the **last** final letter on each track
backwards on that track. Keep the common first
copy to have such a letter. Take a split parent,
an unselected survivor itself, or the placement
making the actual first emission of that letter.
Do not follow its occurrence on a different track.
Thus every placement on this trace comes with
a nested interval.

* If the track never stopped, keep the entire
  track and endpoint.
* If it stopped but the trace never follows a
  first emission **at** a stop, every stopping
  placement was strictly to the right of the
  trace. Take an ordinary cut after the final
  positions and before all such stopping
  reservations. Margins give room. This also
  handles an unused final tail with b endpoint.
* Otherwise take the **earliest in time** stop
  on the trace at which the next traced position
  is newly emitted. This is its start. Put the
  cut inside that triggering reservation, just
  before **all** subintervals used for outputs
  there. The track takes the active option.
  If several starts use the same reservation
  of that very placement, choose the same cut.
  Other starts have distinct cuts. A later
  reservation nested in this one lies strictly
  beyond this cut. Take ordinary cuts distinct
  from the active ones.

For an active track, before its start each
stop on the track was strictly to the right
of the trace. At its start all remaining
positions on or beyond the cut are the newly
emitted letters at this stop. Subsequent stops
cannot occur before the cut. Indeed they would
remove the traced descendant, and no following
subdivision could restore a descendant of the
removed occurrence. Thus the ordinary prefix
is always free of stops, with the triggering
event itself placed on the hidden side until
we use the joint start. The final positions
of this track are exactly the ordinary part
and descendants of the active seed in that
order. The active part may have lost many
suffixes. These assertions use the ancestry
of an occurrence on one word only.

### Project the run

For an ordinary point take any representative
number from each of its distinct reserved
intervals, respecting ties and avoiding cuts.
Use **all** possible such choices in the following
induction. A position is visible if its number
is before the cut on its track or if there is
no cut. Keep all visible coordinates of the
name, and no others. After a start, active
positions on that track are all invisible for
this projection. We assert that every nonempty
projected type so obtained is in R.

At entry this is the cut rule. At a split one
can use the requested child's numbers for its
parent. If there has been a stop or a loss
on some track, an omitted position there must
have been on the hidden side. For an unselected
survivor just keep its numbers. To justify the
last assertion during the induction, the stopping
reservation is wholly beyond the ordinary prefix,
except possibly at a start where its interval
contains the cut. Every position strictly after
that reservation is then beyond the cut too.

For a new point w choose positions of its parents
as follows. Whenever a coordinate of w comes
from a placement, use its chosen number at that
placement. If an output occurrence is hidden we
may use its chosen number as well. One placement
can contribute several coordinates of w. If
its numbers were tied, the inherited numbers
are tied, so these prescriptions are consistent.
For all other placement coordinates choose numbers
in their intervals. At a start reservation use
numbers just to the **right** of its cut, unless
already prescribed. Prescribed numbers in that
reservation for any new output are to its right
by construction. Earlier cuts through other
parts of the chosen intervals are respected
by keeping ties. As usual the choices may be
made disjointly across distinct placements.
Positions of an old placement wholly dropped
on a word still have their reserved intervals
for this choice.

On each track the visible placements now give
a prefix of the ordered placements before its
first stop in this step. If the stop is at a
start its triggering index is excluded. Thus
the ordinary scans all pass. A required visible
first emission of w is included, and one chosen
as invisible is omitted. For an absent w a
prefix cannot introduce it. An earlier hidden
occurrence cannot hide a later visible one,
since the selected part is a prefix. Hence the
ordinary rule produces exactly the projected
type for w. Keeping first placements per track
suffices, since they include the firing
placements of this name.

This proof also records a useful simultaneous
choice. When all that is needed is a finite
comparison of the old selected points, one
can choose each point in its own intervals,
moving a whole tied number together. So the
ordinary placements with a given choice of
visible coordinates will be available for
the joint orders in sections 3 and 4.


### Labels that survive later splits

For the active-word argument use one particular
choice among the projections just proved available.
Use **rightmost projections**. In each reserved
interval take the number to the right of all
cuts strictly inside it, keeping ties. This
only prescribes open intervals, not exact
numbers. Use the resulting ordinary type, or
∅ if nothing is visible. A reserved interval
can be much larger than the coordinate needed
for one particular output.

If the occurrence is subdivided, a child may
need a different label. Every ordinary coordinate
in the rightmost projection of the parent is
still present on that reader in the rightmost
projection of a split child. The child's coordinate
lies in the same open interval or an earlier one.
A hidden coordinate can become visible. That is
exactly the direction of the extra passing rule
in section 4. Here a split means a copy on the
same readers. Losses by a later stop are already
outside the ordinary prefix on that track and
cannot remove a visible coordinate. To perform
a split keep enough copies of the old letter,
then apply the changes separately. All requested
child types are in R by projection. An independently
chosen fixed label with no change rule would not
justify this inference.

There is a similar check when a new name w is
first emitted on the active word of t. Take
**all** the selected old points at their rightmost
projections. This describes one ordinary comparison
passing on every track. On each reader s where the
ordinary scan emits w the contributing placement
is the actual first such event in that s prefix.
The new w has a subinterval within this placement.
Thus its actual rightmost projection still includes
s, at the same or an earlier open interval. On
readers where the projected scan omits the event
there is no obligation. Consequently the calculated
label of w can be changed to its actual rightmost
projection using the extra rule. If several new
names at the event will need different positions
in the same old reserved interval, make these
changes **separately after** the output. We do
not demand one choice of old number reproducing
all those positions simultaneously.

### Reading the joint starts

Use the step of a group at its chosen tied
reservation. In the rightmost projection, change
the trigger number from the hidden side to just
**below** the common cut. Preserve all its ties.
Other positions use their rightmost projections.
On group tracks we now see precisely the prefix
through the stop. No other placement lies between
the chosen number and this cut. On any other
track where the changed number matters, we see
at most the one additional event there. Indeed
if an occurrence changes from invisible to
visible the cut of that track lies within
this reservation. All later placements are
outside the cut. That additional occurrence
cannot expose a stop on its ordinary prefix.
A stop there with that cut inside the reservation
would itself have been a group start at this
same number. All other stopping reservations
are strictly beyond that track's cut. The same
argument handles repeated indices.

By the stop test no group seed letter w can have
a first emission at this very placement on another
track. Changing the number thus leaves **every**
ordinary coordinate of w as in the rightmost
projection of the step. A first emission on an
earlier placement stays there. A later visible
first emission is impossible on a track that
just gained this event at its cut. On a track
where the event was already visible its other
placements have unchanged positions. This proves
the required availability of each seed label by
the ordinary rule. As in the previous paragraph,
the calculated label can be changed to the
actual rightmost projection of the seed letter.

The prescribed tied occurrence is the greatest
number of its selection in that open interval.
To see this, other numbers used by placements
have disjoint reservations, hence lie outside
the whole interval containing this cut. In
particular numbers of the trigger point itself
that are not tied to this one cause no obstruction.
Any other starts of this very step at other
reservations can stay on the hidden side when
taking this one group. Thus every selected
group is a possible joint start of section 3.

### Finish the active words independently

For each started track t keep the active part
of the concrete run with the rightmost labels,
one separate labelled occurrence per name it
reads. This does not yet assert a common term.
The preceding paragraphs show how to obtain its
seed and how to take each split. At an operation
the rightmost projection shows exactly the
ordinary prefix on t, since no further cut crosses
its active positions. The prediction on **other**
tracks only needs to be a prefix. Use the
one-event simulation in section 4, followed by
the permitted label changes. Keep one copy at
each placement that must be used as an earlier
guard in the simulation. Any new name in an
active part is first emitted there on its track,
so its ordinary label does not use that track.
Names with no occurrence in this active part
need no representation in this word.

Thus every final active word belongs to the
corresponding language of section 5. A final
name with only ordinary positions has a type
in R. For a final name occurring in several
active words, each of its active occurrences
carries the **same** ordinary projection. In
a diagram use slightly different disjoint copies
of these ordinary coordinates, in the same order
everywhere, with the indicated coordinates on
the private lines. Minimum identification then
recovers the requested shared name and ordinary
order. Use small neighbourhoods so that no two
different final names interfere. A single
active occurrence uses the same construction
without identification. A name with no positions
may be dropped.

This proves completeness of section 6. In
particular we have proved both directions
without making an assumption that independent
embeddings of arbitrary words preserve shared
names. It is the construction of the single
active occurrences with their ordinary labels
that permits the final joins.


## 8. Decision and return bound

Make the bounded choices of live and special
steps in section 1 as in [the interval
algorithm](dense.md#8-decision-and-a-computable-bound).
Use sections 2–7 here on each ordinary interval.
At the [individual steps](dense.md#7-bounded-individual-steps-between-intervals)
pick at most rk disjoint placements, split
lines globally at their numbers and use one
new line per fresh name inserted at its actual
locations. Retain the portions before the stops
and take the actual endpoints. The output
diagrams of section 6 have the very same
interface as the inputs of this construction.
Projection when forgetting tracks and fixed
results when introducing them remain available.

The number of choices per interval is finite
and computable from its incoming diagram. In
particular the number of extra private lines
is bounded by the finite block graphs of
section 5. Within a component arbitrary repetition
uses only **one** line. There is no loop requiring
an advance bound on the lengths of words or
on the number of stops. At the final diagram
take at most r disjoint positions with their
joint orders and check Γ fillings. Retain the
first nonidentity of each word that has one,
using I for unneeded gaps. This suffices even
when an earlier H masks a later failure.

A successful choice prints a finite answer by
the simultaneous realizations and [insertion
reconstruction](insertion.md#4-the-step-only-splits-a-bounded-number-of-gaps).
Expand operations, implement h, restore actual
supplies, use the [closing and inhabitation
conventions](source.md#bound-in-the-original-rules)
for unrestricted and pure answers and normalize.
If d₀ is its ground head depth and M ≥ 1 bounds
the tests sent by one row to one child in the
[original rules](tokens.md#2-a-smaller-kind-of-move),
use `(q+r) M^d₀` as the computable sufficient
bound on simultaneous local returns. Use zero
on a negative answer. For nested inputs apply
the [finite preparation](rows.md#3-removing-nesting-from-the-input)
where all the needed lists are covered.

For example, the [unary side argument
family](shadows.md#8-input-family-and-return-bound)
with arbitrary k now requires **no protection
hypothesis** if it passes the event test. Its only
operations with a fresh name are `y w C`. For each
index at which some track first emits w on a dark
stop, check that no other track can first emit
it at that index. There is no restriction on
how many times a continuation occurs. More
general operation lists with many new names
can use both tests of section 1.

## 9. When sharing helps only at the last move

Here is a family with m ≥ 2 exceptional inside
inputs and n ≥ 2 protected ones. It extends the
[second-event family](shadows.md#9-a-family-that-needs-the-second-event).
The exact minimum number of written higher
ancestors **through their callback arguments**
of the selected source is

```text
m(n−2) + 2 .
```

The count is in the long answer on the displayed
prepared list, before substituting the supplies.
It measures sites. Simultaneous returns are a
separate count.
The upper bound joins all m inputs at the same
last new name, first emitted at m **different**
stopping events.

### Supplies

Write M₀ = m+1 for the last slot. Use
`C = S^(m+1) → o`, `K a = λx.a` for fresh x,
`Z = K b` and `H = K p`. Use the parameters

```text
yⱼ : S → C → o           1 ≤ j < n
e  : S^(m+n) → o
z  : (S → S → o) → o .
```

Use one before input q, inside inputs t₁,...,tₘ
and s₁,...,sₙ. For e write the arguments as a₁,...,aₘ
and k₁,...,kₙ. A and K′ are the corresponding
compositions in increasing order, outside first.
For a callback c write `c I...I` for all m+1
arguments I. Supply

```text
         e a₁ ... aₘ k₁ ... kₙ              yⱼ f c
q        g (λx.A (K′ x))                    c I ... I f
tₗ       aₗ b                               c Z ... (K (f b)) ... Z
sᵢ      kᵢ (A p)                           c I ... I Z       if i=j
                                             c Z ... Z (K (f (c I...I)))  otherwise .
```

In the tₗ row the only argument different from Z
is at l. The parameter z has exactly the [four
supplies for the last step](shadows.md#9-a-family-that-needs-the-second-event),
repeated here.

```text
q        z c = c I I
tₗ       z c = c (K (c I H)) Z
sᵢ<n    z c = c Z Z
sₙ       z c = c Z (K (c I I)) .
```

The order is three for C,e, four for the yⱼ
and z, five for the unknown after abstraction
and four for J. These use one atom, no constants
and the [product to a single equation at J](../../../research/fixed_target/child.md#many-tests-one-equation).
The unknown occurs repeatedly in that product.

In the one-name operation `yⱼ w C′` the only tₗ
emission occurs at index l as first event, stopping
at `w b`. Every other first index stops at b there.
On sⱼ passes use no M₀. On other s inputs the
nonempty passing scans start with M₀ and emit
w there. On an earlier first index they stop
without emission. Thus the test of section 1 holds.
The constant side argument case and z have no new
names. The proof does not assume that tₗ has
a gate working on the other tracks.

### Why every solution pays this cost

Each s input is protected. The needed pointwise
comparison with d for yⱼ follows just as in
[the two-slot comparison](cursor.md#protection-and-the-last-filling).
On sⱼ lower f to Z. On another s, if the
continuation word starts with M₀ the result is
`f (c I...I)` as at d. If it starts with an
earlier index it gives b, and the empty word
gives its endpoint. The z entries are below
the one at d. First improve these supplies to
the corresponding d entries. A hypothetical
constant hit from a unary expression transmitting
at d would persist. Erase p to b leaving the unary
input fresh. Now the tuple dominates d, because
e at d gives only b. It must transmit that fresh
input. This contradicts the erased constant hit.

For every l the relation on d,tₗ,sₙ excluding
three simultaneous hits is preserved, lifted
through arrows on denotable arguments as in
[the original argument](joint.md#3-a-relation-excluding-every-first-order-split).
For yⱼ each of the first m argument triples
to the related callbacks has Z on sₙ, the
last has Z on tₗ. For z the first triple has
Z on sₙ, the second has Z on tₗ. The repeated
callback calls do not change these facts. The
other supplies have b on d. Consequently a
unary implementation giving I at d and H on
tₗ cannot transmit at sₙ. Nevertheless H on
tₗ alone is possible by the z probe with 12.

Only e can supply g. Use the [written-path
reduction](cursor.md#why-another-starting-syntax-cannot-evade-the-count)
with the following explicit changes. The marked
e requires every a and k argument to give I at
d with older unaries I. Thus use the displayed
start with those arguments as gaps. At z take
the continuation with both new locals I before.
At yⱼ the one side argument f gives either I
or Z before if the marked e is in c. In the
first case keep the step with one new name
for the unary word of f. In the second replace
f and the last formal of c by `K h`, keeping
the first m indices with no new name. This
preserves the before value and only improves
inside. If the mark is in f the unmarked c
before is a word ending at b. With the first
m slots I it must use the last one. As in
the linked proof `f b` must give `g I` already.
Use `K (f h)` and the ground-hole construction,
with no retained step on this path. Thus all
retained yⱼ and z steps are distinct written
callback ancestors in the original long syntax.
Unrestricted uses in the side implementations
are covered. Work with actual operations, without
the later division into dark intervals.

Every position read on a t track is also read
on sₙ. Indeed this holds initially. At a
one-name yⱼ step, if a tₗ sees w it must read
l. The sₙ reader of that placement must pass,
hence must see M₀ first, so reads w too. The
other operations create no new names. The
constant-side operation passes on sₙ only with
no placements there, as its effective continuation
gets Z in all first m slots. Thus it cannot give
a p stop on any t track. This induction uses
only preserved readers, not preservation of
the order of their names across tracks.

It follows from the relation that **each** tₗ
needs a p stop at z. Choose its last one. All
stops at z on a t track occur on the first
reading of 2, with p exactly if 1 came first.
A later b stop would be impossible. On sᵢ
for i < n no placement at this z step is
permitted. In particular the placement of 2
on tₗ has lost all these readers.

Follow this placement back on tₗ by the trace
of section 7. For a new w take its placement
of l. On this trace each yⱼ can lose at most
the reader sⱼ, by the very same first-M₀
argument for the other s readers. The starting
position is either aₗ or a common front copy,
read by all s. Hence each trace needs at least
n−1 new-name events with all n−1 different j.

### A shared event must be last on both traces

Suppose the same one-name step is on the traces
of tₗ and tᵤ with l ≠ u. Just after the step both words end in
the **same** new name w. Until either trace next
uses a one-name step, its chosen position is
in the tail of surviving copies of w. The two
tails consist of exactly the same ordered copies
while either trace still needs to continue from
them. Here are details including a possible
earlier finish of one of the traces.

* Splitting is common, and a common front is
  before the tail. Earlier positions may differ.
* At z, index 1 in the earlier prefix can change
  the result of a stop but cannot change where
  it occurs. A 2 before the common tail on either
  track is impossible. It would remove that
  trace's required position, or after its chosen
  last p stop it would be another stop. The
  first 2 in the tail, if any, cuts both tails
  at that same copy. If it is the last p stop
  of one track, the other trace may still use
  earlier surviving copies. Those copies are
  still present on both. Consumed placements
  are removed on both.
* The constant-side case has no t placements.
  At a one-name step an index in the earlier
  prefix of either track would stop it before
  the tail. Again this cannot preserve the trace
  or occur after its final p stop.

Thus the first subsequent one-name step using
the tail would read the **same first index**
there on both tracks. It stops both at b, with
a new letter on at most one of them, since
the required indices l and u differ. A track
already finished cannot have this stop. A track
still to finish cannot continue the trace
through it without the new letter. This proves
the assertion.

Therefore each trace has at least n−2 events
private to it and one last event. At least one
last event, and at least one z, must be counted
in addition to the m(n−2) private events.
This proves the lower bound. It allows all
orders, including several different z calls,
and all splitting or repetition of old variables.


### Witness attaining the count

For unary vectors a,k use a template D₀(a,k)
equal to `e a₁ ... aₘ k₁ ... kₙ`. For j from
1 through n−2, take the previous template and
apply the following edit for l = m,m−1,...,1
in **that order**, each edit outside the one
just made. The result of all m edits is Dⱼ.

```text
edit(D,j,l)(a,k) =
    yⱼ aₗ (λu₁ ... uₘ v.D(a[l:=uₗ],k′))

    k′ᵢ = λx.kᵢ (v x)   for i > j
          kᵢ             otherwise .
```

Use fresh names throughout. With all arguments I
the before answer stays `g I`. On tₗ the result
stays `aₗ b`. The edit at l uses `K (aₗ b)`
in slot l there, and the other edits use a
different a slot that this track does not read.

On sᵢ, after Dⱼ we have `kᵢ p` if i ≤ j and
`kᵢ (A p)` otherwise. For i < j the expression
ignores all the changed entries. For i = j
each edit removes its aₗ, using an I. For
i > j each edit moves its aₗ to the front of
the composition. Indeed on that input it
supplies Z in the edited slot and gives v
the constant value of aₗ on the callback with
all slots I. Thus v intervenes **before**
the composition that would see Z. With R
the composition of the other a's in their
current order, the result is
`kᵢ (aₗ (kᵢ (R p)))`, equal to `kᵢ (aₗ (R p))`
for all three unary values of kᵢ. Moving
m through 1 to the front restores A.

Now make just **one** edit at j = n−1,
using one unary argument a for all m inputs.

```text
E(a,k) = y_{n−1} a (λu₁ ... uₘ v.D_{n−2}(u,k′))

         k′ₙ = λx.kₙ (v x)
         k′ᵢ = kᵢ  for i < n

answer = z (λu v.E(λx.u (v x), (I,...,I,v))) .
```

In the text and display the templates are
expanded at the indicated arguments. At q
the result is `g I`. Now E gives `a b` on every
tₗ, `kᵢ p` on sᵢ for i < n and `kₙ (a p)`
on sₙ. The same induction uses all Z in
the last case and the constant supplied for v.
Thus the argument of z reads 12 on every tₗ,
nothing on sᵢ for i < n, and 21 on sₙ since
its word is `v (u (v p))`. This works, with
exactly m(n−2) separate y sites, one shared y
and the final z.

Alternatively keep m separate edits also in
the last round, and give each aₗ the same
argument `λx.u (v x)`. The formulas above
prove success again since repeated a's act
like one on inside values. This version uses
m−1 more written sites. It illustrates the
independent construction in the proof. The
algorithm is only required to find **some**
witness on a positive input.


## 10. A false positive if a tied stop is split

One might allow two group members to get **the
same** new name at the same triggering placement,
then make their seed letters independently usable.
This change is unsound even for two inside inputs.

Take `C₂ = S → S → o`, `y : S → C₂ → o`,
`e : S → o` and v,v′ of type S.

```text
         y f c                 e a             v    v′
q        c f I                 g (λx.a x)      I    I
t        c (K (f b)) Z         a b             H    Z
s        c (K (f b)) Z         a b             Z    H
```

The order is five after abstraction over y. The
four displayed parameters are accompanied by a
ground parameter h given b at q and p on both t
and s. The inside-only test succeeds using h.

No unary implementation transmitting at d can give
H on both t and s. Use the same three-input
relation. The related unary triples are precisely
those with a Z and `(I,I,I)`, by applying them to
the ground triples missing at least one hit. For
y the first arguments to the callbacks are
`(f_d,K (f_t b),K (f_s b))`. They have a Z when
the related f triple has one, and in the remaining
case the last two are Z. The second arguments are
`(I,Z,Z)`. The other parameters preserve the
relation, giving the claim.

Only e can be the source. Reduce its argument to
a gap as in section 9. The steps preceding it
reduce to `y w C′`, since a Z side value leaves
only one slot, removable by the [two probes](probes.md#3-the-two-probes)
and [word reduction](blocks.md#zero-new-inputs).
Use the same reduction for v and v′ heads, which
contribute only unary words. The two inside tracks
start with the **same** letter a ending at b.
All retained operations have identical scans there
and can stop only at b. Splitting and fronts are
common. The final words are therefore identical.
A successful filling would require H on both
tracks at the first nonidentity of either of them,
impossible by the relation. This excludes arbitrary
answers, including side arguments of unrestricted
length.

Yet with a shared cut on the a line, index 1 at a
makes both tracks stop with `w b`. If a joint start
were allowed to give a separate seed w to each
track, both labels would be empty. The two private
lines would allow v on t and v′ on s, a false
positive. In fact there is just one common w.
The example pinpoints a failure of independent
starts. It is not a counterexample to a general
return bound.

## 11. Bounded verification and open scope

Run [tails.py](tails.py) with `python3 -B tails.py`.
It checks 2,752 typed open probes and their scans,
including m = 2,3,4. For m,n independently in
{2,3,4} it compares 465 rows in two evaluators,
counts the written ancestors and normalizes 63
packed equations. Both constructions pass. Omitting
any single separate edit or the shared edit fails
at its sⱼ. Omitting the final v in the k list
fails on sₙ. The last example also checks 20 unary
relation cases and the two unilateral fillings.

The word check compares the finite block calculation
with an independent backward computation on the
literal word rules. For a requested output it
enumerates how much of the subword was supplied
by the trigger and inserted list, interleaving
the earlier requirement with the guard. It closes
under predecessors up to subsequence, with
splitting included. On six systems and all
three-letter words of length at most four, the
726 results agree, with 644 positive. The split
test covers 896 comparisons of rightmost projections
with their children, of which 506 gain ordinary
readers. These are small checks of particular
lemmas and examples, not a program for the whole
decision procedure or a Lean proof.

The argument leaves open general simultaneous
emissions on one placement. The tied stop in
section 10 needs at least some common information.
Incompatible passing orders also remain outside
the theorem. Several different erased before
tuples need additional reductions. No decision
for unrestricted order-five matching at J is
claimed here.
