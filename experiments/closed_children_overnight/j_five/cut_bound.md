# A sufficient return bound at J with stops in ordinary calls

**Order five with the Exit and empty-probe conditions.**
The calculation can now use arbitrary shortenings of
the allowed words and arbitrary lists of new names at
a stopping index. There is no requirement of a common
parent or a common order for the readings of a fresh
name. There is no bound assumed on the number of
positions handed to the next interval. These are
ordinary arguments for review on [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).

The proof uses [copies through a stop](cut_copies.md),
[the count at a repeated region](cut_orders.md), and
[the earlier calculation through a bounded tree](successive.md).
Only the ordering argument needs to copy a particular
successful calculation. The algorithm uses the resulting
number, not any bound on the length of those copies.

## 1. Statement and hypotheses

Use the atom o of order one and
`ord(A → B) = max(1 + ord(A), ord(B))`. The target

```text
J = λg:(o → o) → o.g (λv:o.v)
```

has order four. Unknowns have order at most five and
can be repeated. Use αβη and simultaneous substitution
avoiding capture. Use [the prepared lists](rows.md#3-removing-nesting-from-the-input)
and [the spare and pure conventions](uniform.md#1-scope-and-the-spare).
The present statement assumes the [word
reduction and its Exit condition](choice_words.md#4-a-reduction-with-boundedly-many-changes-of-colours)
and [the bounded tree with its implementation](bounded_choices.md).
For its ordinary intervals we require the following.

* On the **empty probes** the ordinary scans pass
  with no fresh ordered emissions. A genuinely free
  common initial gap can be supplied at entry, as
  in [the earlier construction](integer_joins.md#the-exact-features-of-the-words-used-here).
  A compulsory new mark is not a free gap.
* Use the [ordinary prefix conditions](end_calls.md#1-scope-and-word-operations).
  In particular keep before words and required
  passes protected. An inside word where loss
  is permitted can be given endpoint b and
  shortened to a prefix. A retained ordinary
  stop has endpoint b. There are no tests on
  a different word depending on the lost part.
  Membership and bit tests retain invisible
  positions as usual. Keep the finite controls
  fixed in each ordinary interval.

The assumptions are sufficient on the choices
needed to cover a solution. One may also check the
empty-probe requirement directly in a finite policy
for the libraries. No such test is imposed on the
bounded operations around the intervals.

**Claim.** Under these assumptions there is a
computable sufficient bound on simultaneous local
returns. In particular the [passing
assumption](successive.md#1-scope) at **nonempty**
probes can be removed. This is not an unconditional
solution to the order-five problem at J.

We give the changes to the earlier proof. Two
points need attention. A copied mark can now be
missing on some tracks, and a family of calls can
have different lengths of its end lists. Neither
licenses the discharge of a missing debt without
its required slot.

## 2. Preparing a finite diagram at the start

First use the [entrance cut for old labels](early_cut.md)
after earlier snapshots and before counting positions.
This step handles extra reservations not yet chosen at
the time of the old comparisons.

Use [the diagram promise](diagram_readings.md#1-the-input-promise)
for the processed part of the tree, **before** testing
the pending payment trees. We have one simultaneous
finite demand for all the positions of a particular
continuation, including those of old certificates.
Include the separate pieces of words, earlier prefix
copies and saved tracks, as in [the induction on
the processed part](successive.md#4-an-entrance-with-unfinished-payments).
No label for a debt to be born in the present
interval is required yet.

Trace each actual end on a word that will be cut,
as in [the prefix projection](cut_copies.md#1-histories-with-cuts).
Take all surviving marks and the demanded unused
pieces, including any original reserved positions
needed for a test, into account when choosing the
end. With no position left one can use the empty
word. On a whole word only the piece at the end
need have any further cut. All later pieces can
be omitted from the outset on this word. The
same applies to a permitted ending in a prefix
copy. A track on which the end is already between
initial positions can keep just that initial part.
The clips are in the interval, after making
the entrance demand.

On each track still ending inside an initial gap
or its insertion descendants choose that gap in
the input. Take all its track readings, also
those on tracks that do not end there. There
are at most n chosen points for n tracks. If
several ends are inside the same input point,
choose it once. Its subdivisions have common
order. There is no need to guess how far apart
the ends are within it.

### Isolating the chosen points

Use [the refinement at a key](diagram_readings.md#2-which-copies-can-be-requested)
on the paths to **all** their positions.
At every touched slot fix the touched nonbare
keys and expose the children. Keep the open
intervals of keys between touched keys and the
untouched children as ordinary regions, with
their ordinary diagram structure. At a touched
bare position keep room just for copies of the
chosen point there. No other point in the
given demand uses that position, even on a
different reader. The finite lists can first
be separated by narrower open intervals
around the chosen bare positions.

Group all the positions of one chosen point as
one distinguished region, one occurrence per
track on which it appears. A region here
specifies an order of blocks on its readers.
Those positions need not have been at the same
number or even the same slot. Give their copies
a **common** order, by subdivisions of that
point or by separate nearby bare positions of
the same colour. In the latter case keep its
original ties across readers within a copy.
Two distinct chosen numbers in the same slot
stay in their disjoint neighbourhoods. Thus
every comparison within one point is preserved.
If two paths diverge below a fixed nonbare
key, both still start with exactly that key.

All remaining requested positions in an
ordinary region admit the usual expansions by
whole portions: assign its keys on each block
in order in disjoint subintervals with the
old colours and internal orders. Retain the
original type of each input point in doing so.
At a fixed ancestor key all block copies can
use its distinct children in their specified
orders. Inside ordinary regions further
refinement is allowed. This is the [same
within-point check](diagram_readings.md#combining-answers)
with the extra chosen keys held fixed. In
particular one need not exchange two readers
of an old tie. The joint diagram promise
supplies the resulting one finite demand.

Remove initial suffixes as above, leaving
the required input on the active tracks.
At an end that falls between points one may
expose one more boundary in this refinement,
by fixing the last retained point on the
track (or the first omitted one). Give these
extra distinguished regions no end task
unless already chosen. At most 2n distinguished
points suffice in all. When a position has
some initially omitted readings, apply the
construction before omission, then make the
same initial cuts on the expanded regions.
Thus all requested points still have their
correct earlier saved data. An expansion is
never justified by assuming the diagram can
supply an independently chosen subset of
the readings of a point.

We obtain a problem with a bounded number
of distinguished regions of the central
form. Every remaining cut on a track ends
in such a region. All other regions pass.
The bound on the number r of regions per
track can be computed by enumerating the
joint comparisons of at most 2n points,
all choices of their ends and the indicated
finite refinements. The diagram has bounded
height and branching. Take r at least one.
Its value is independent of the size of
the rest of the demand. The placement labels
and additional-reader data needed at a
distinguished region are bounded as well.

## 3. A bound on the number of labels at birth

Use the [finite groups by requirements](payment_roots.md#2-how-many-first-payers)
for ordinary marks with ordinary payment. Include
the type, direction requirement, set and cost
data and the destination interval. Distinguish
also the **surviving** ordered readings at the
exit of the birth interval, by piece. The order
argument can use just these readings. Along the
rest of the path use the same membership and
direction rules as before. Membership already
charged at birth is retained even with no
surviving ordered reading. Keep payments at
bounded steps under their own bounded labels.

For a fixed group with k ≥ 1 specified readings,
distinguish the initial region of each reading,
following the actual first emissions back to the
input. There are at most `r^k` such patterns.
Use the [combination of projections](cut_copies.md#combining-different-end-regions).
When just one region is needed there are
two cases.

1. In a distinguished region keep just the
   cuts ending there. Apply the [central
   count](cut_orders.md#an-effective-price).
   In other calculations leading elsewhere,
   occurrences of the group are later on
   all their remaining specified readings.
2. In an ordinary region use the projection
   suppressing all the end regions on their
   respective ending tracks. The resulting
   problem passes. Use the [passing diagram
   estimate](diagram_readings.md#4-a-count)
   in that region. The other regions may
   be kept as whole input lists. Indeed
   the descent uses only block expansions
   on those other regions. Their individual
   counts of initial positions do not enter
   the bound. For the other leading
   calculations the same priority comparison
   as in 1 applies.

When several regions are used, solve separately
on the coordinates in each, leading on its
own region. This is exactly [the several-region
rule](cut_orders.md#3-several-regions-at-a-new-start),
using 1 or 2 on the respective region. To
combine, place the **entire expanded demand**
of each calculation in the required block
order in each region. Section 2 justifies
this also for changes inside a diagram slot
and for several distinct input points going
through one fixed key. Only common block
orders are used in distinguished regions.

After a lift, cuts are still confined to
the input end regions. A later task can
use the same initial refinement, with more
points in its ordinary slots and more copies
of the individual distinguished gaps. Process
the tasks successively on **all current
occurrences**. A previous task stays solved
by the first-order rule. Old occurrences
can now have fewer readings. As in [the
projection convention](cut_orders.md#using-induction-on-fewer-tracks)
process their exact remaining subsets in
decreasing size, including the full subset,
within the original pattern. Always choose
a representative from the original group.
No identity of another type is substituted.

For instance let V be the maximum of one and
the estimates of 1 and 2 for up to n tracks
and the permitted entrance data. Use heights,
labels and number of regions of section 2,
including all the cases of suppressed end
regions. A bound per original group with
k specified readings is

```text
r^k 2^k max(1,k) V .
```

For zero specified readings one member
suffices when the group is nonempty.
This is a bound on the first labels
**charged at this birth interval**, to
be multiplied by the finite group count.
It does not count new prefix tracks for
these labels in its own entrance estimate.
Use [the noncircular accounting](successive.md#3-introducing-labels-and-computing-the-count)
through the bounded tree. In particular
a payer in a later interval does not
charge that interval for this earlier
birth a second time.

## 4. Payments from a family with shortened lists

We prove the slightly more general form of
[the family test](saved_words.md#1-scope-and-statement)
needed here. Suppose the calls of one family
in one interval have the same sites, operation,
direction choices, union and presence data.
On protected words their end lists agree.
On each word allowed to shorten, their end
lists are prefixes of one common ordered
list. As before, at any new site require
one common reference to a bounded step
and index or to an ordinary family and
index, of higher original rank. Actual
assignments in the several calls may use
different occurrences of that reference.
Under these hypotheses the same coverage
proof applies.

Take all their end selections together.
On each shortened word the list of first
indices in this union is the **longest
present prefix**. Indeed every occurrence
of any index has, in its own selection,
an earlier occurrence of each of its
predecessors. All indices of a longest
prefix have witnesses. The common set
and bit data, including presence for an
invisible placement, do not change under
union. The longest list is itself a passing
one. The local responses are determined
by its prefixes. They have no effect on
the other words or on set computations
depending on protected words. Thus one
legal passing selection supplies all the
comparisons.

In particular when this selection makes a
new mark on a word, its first trigger on
that word belongs to one member. This
member reached the indicated prefix and
made the old mark there **before** that
end reservation. The reservation survived,
so the mark survived there too, even
though other members may never have made
that reading. The [bounded forward test
or comparison with the ordinary child](saved_words.md#4-payment-of-a-new-mark)
uses that member on the track in question.
The set and bit requirements are covered
by the common reference as in [the family
proof](saved_words.md#6-why-families-suffice).
Union over the surviving pieces is
legitimate even if different members
witness different bits. A new site with
no readings still has its reference.
This proves the stated extension.

Now use the copies with cuts. Take as
one family all the occurrences of an
original call in an interval lift, using
the original call as identity. Its actual
input lists can shorten but only to
prefixes on the permitted words. Its
[post-placement reservations](end_calls.md#a-useful-additional-comparison)
give passing end selections after all cuts,
again with prefix lists. Thus the more
general hypothesis holds. Each internal
payment of a copy has its actual later
occurrence from the original payer identity.
An external payment can keep the original
later step on the projected positions. To
see this, if a copy of a mark is still read
then its original identity has a first
position no later. A formerly earlier gap
is still earlier than every copy. This
implication is preserved by whole-list joins,
first occurrences and cuts, also for each
set or bit charged later. Hence the
external payer still works. Use the
original chronological order, before
the lifts, for ranks of the family
references. Extra internal payments have
not been used to define a new cyclic plan.

For the **first** label assigned using
a representative x, take the family of
x's actual original payer and the paying
index. For each occurrence y covered by
x, on each track still reading y there
is a witness occurrence of x no later.
At the destination, if that position of
y survives, an earlier witness survives
in the corresponding contributing list or
there is an even earlier reading. Thus x's
actual payment has an end reservation of
its slot strictly before y on the word
in question. When the destination is this
same interval the comparison follows
directly from the surviving passive mark.
At a later interval the continuation can
still be the old concrete one. The original
group and the incidence implication cover
the directions, sets and bits. This is
one common family and index for the label.
If an occurrence y has lost every ordered
reading it still uses this same label.

The assignments made with the representatives
are only the tests for the first payments.
For the next nodes of their payment trees
keep the **actual** assignments of each
member just established. Thus the increase
of ranks used in the argument does not
rely on the choice of the representatives.

## 5. Earlier certificates, later tests and termination

For clarity we detail the use of the
[induction for successive intervals](successive.md#4-an-entrance-with-unfinished-payments).
A witness for coverage has earlier diagrams
and a simultaneous finite demand, a concrete
remaining schedule and finite payment trees
on the combined display. Some nodes use
exits still to come. The tests already
attached to that display need not hold on
arbitrary new demands. We must transport
them.

* Carry each demanded unused piece, including
  one reserved in an earlier certificate,
  through the current lift. Preserve its
  first positions on **every** retained
  piece and saved track. Take the common
  projection, including its bit and
  membership data. An active reading
  that was lost stays lost. Saved pieces
  never acquire an active cut. When an
  initial clip is moved back, make it
  after the entrance snapshots. If a
  position has a saved reading but no
  active reading it is still a demand.
* Earlier active labels have no new
  births in this interval. Their prefix
  words P follow their current initial
  parts by the same scans, with their
  own possible ends. These are additional
  tracks in the order argument. Use the
  [independent prefix and boundary rules](payment_tracks.md#3-running-a-whole-interval).
  In particular the real words and these
  copies come from a joint entrance
  demand. A real clip can leave more of
  P temporarily, or the copy can stop
  earlier. On the projected positions at
  exit the two [presence tests per piece](piece_filter.md) are exactly
  as in the old calculation. Use the
  [revised rule for earlier labels](early_cut.md#cut-at-the-entrance)
  on the enlarged demand. Clear the old flags
  chosen to disappear at entry. For remaining
  set flags intersect the copies with the real
  words at exit. Protected real words have
  had no cuts.
* For marks born here with a designated
  bounded payment use the label for this
  birth interval and that step and index.
  On the projected demands the prefix up
  to the **first** surviving mark of this
  label is unchanged. Indeed the first
  orders of marks and demanded positions
  together are the old ones. A lost copy
  does not change that assertion. This
  verifies even an old payment-tree node
  at this exit using such a bounded forward
  test. Union data agree too.
* For the subsequent concrete schedule
  use the projected positions with their
  old fillings. A selected point can have
  several pieces. Use the same selection
  on them. Their firsts on each piece
  and memberships are unchanged. Hence
  each old node sees its former lists,
  its retained reference positions on
  the specified descendant pieces and
  its comparisons. An appearance in an
  earlier piece does not count as one
  on the specified later piece. These
  are precisely the [orders used for
  pending tests](successive.md#2-the-certificates-to-preserve).

Introduce the new first labels given
by section 3 and their trees of section
4. Take all additional reservations together
by further common subdivisions. In particular
these reservations are before or after actual
placements as required, in the actual lifted
history. The tests for a child use its
parent's trigger, with the [unused piece
convention](saved_words.md#3-what-a-final-point-means-earlier).
The new label copies can stop inside emitted
lists. They need not have existed as input
to the count. Use the coverage half of
[the finite interval calculation](end_calls.md#the-interval-lemma-being-used)
with the new prefixes and the joint demand.
For invisible marks use the same real
payments as above. This restores the
induction hypothesis at the exit.

At bounded steps keep the earlier proof
with the actual marked sites and bounded
comparison. Take one first payment for
each bounded birth with ordinary payer,
using singleton families from its still
concrete continuation. The number of
bounded births was known before the
calculation. Read the tree from leaves
to root, computing the bounds at each
entrance before adding that interval's
labels. Use the maximum over finite
entrance choices. The final simultaneous
diagram includes all snapshots and
label data. Apply [the finite least
closure](saved_words.md#5-one-finite-closure)
on that diagram. No length of a payment
tree is an input to this computation.

This gives coverage. Soundness uses
the ordinary admitted selections, their
disjoint realizations and the prefix
tests, independently of the proof of
the label count. In particular the new
union argument was needed only to
show that some passing selections give
the required certificates. The finite
algorithm itself never has to recognize
an arbitrary union of families. By
[printing](bounded_choices.md#6-decision-and-return-bound)
acceptance gives a witness in the
original problem. All calculations are
finite. On rejection use zero. After
acceptance obtain the witness, restoring
the original open or pure convention.
With Q initial requests, M ≥ 1 bounding
the number of child tests of one row
and e the maximum ground-head count on
a branch of the long body, take

```text
Q Mᵉ
```

by the [local move count](tokens.md).
Take the finite sums and maxima needed
by preparation. This bound is sufficient
for a solution when one exists. There
is no assertion about the size of every
solution.

The remaining issues are coverage at
the branching heads in the syntax reduction
and the restriction on **initial** emissions.
The ordering proof here requires every
fresh ordered position to have a placement
as its parent. A compulsory leading mark
could instead precede every old position.
The present copying proof does not apply
to that rule.

## 6. Checks

Run `python3 -B cut_bound.py`. The
[control](cut_bound.py) uses seed 210069
for 500 histories of seven calls each,
with five words in two pieces each.
Three words have different regions at
their ends. An index can have placements
on several pieces. A later call uses an
index at a guard to pay the preceding
mark and can itself create a mark. The
control gives each region its leading
copy, with the remaining blocks in
different orders. The other copies are
omitted in the terminal region on the
track ending there.

In the expanded calculations there are
3,079 stops. The program checks 10,000
piece and incoming prefix orders and
5,000 prefixes for new labels. It checks
105,770 member lists, of which 5,639
are shorter at the end than their
family union. It tests 67,101 first
payment comparisons and 11,090 next
references. At 2,000 joins with cuts
it checks 46,930 surviving comparisons.

See also the [active insertion checks](cut_copies.md#7-checks)
and [partial order checks](cut_orders.md#6-checks).
These are finite tests of separate steps,
without the full diagram algorithm, the
term construction or a Lean verification.
