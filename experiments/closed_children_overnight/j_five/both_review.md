# When both arguments are available

21 December 2026 · [Scope on issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9#issuecomment-7891222314) · [Working paper](order-five-j.pdf) · [Editable LaTeX](order-five-j.tex) · [Earlier results](remaining_review.md)

**How many calls must be written on a branch?** With two slots the
[exact two-slot maximum](order-five-j.pdf#page=179) is **seven**.
The [15 requests](#fifteen-requests-force-seven) attain it.
Every proper sublist admits six. The upper bound matches at
[seven with two younger blocks](order-five-j.pdf#page=170). It also matches with
[a shared older second block](order-five-j.pdf#page=177). The
[last case](#seven-are-necessary-and-sufficient) allows different
second indices with at least one older than the root.
The exact maximum is **six** for paired strings with calls
inside the observer. This extends to certain projection
endings.
If every observer in the long supply is
applied only to the identity, **four** is sharp even with
arbitrary saving and reuse of arguments.
The exact maximum at two slots is [six without literal projections](order-five-j.pdf#page=161).
The supplies may save arbitrary arguments and make calls inside
the observer. A literal projection is a field that already
selects its left or right argument before the callback is supplied.
With [both initial directions](order-five-j.pdf#page=130), **five**
is sharp, or **three** if these directions are fixed.
Fix just one direction and **five** stays sharp, allowing
literal fields and an arbitrary other reading. The 700 classes
then have **208** maximal solvable sets. With [an immediate mate](order-five-j.pdf#page=147)
on the right and no leading guard turning left, **six** is
sharp. There are **15,808** maximal sets for this case.
If a successful tree starts on a slot with at most
[one leading direction](order-five-j.pdf#page=150), **six**
is sharp even if the next slot belongs to another block.
A leading direction is a turn just after an initial guard.
Even with both directions, **six** is sharp if there is
[a mate on either arm](order-five-j.pdf#page=156).
For [two fresh slots](#both-root-arms-use-a-fresh-slot)
the same holds if the root block is oldest or the vertical
requests meet the condition in (D6).
These results are independent of the proposed word decision.
The unrestricted maximum remains open here from three slots on.
For [grouped lists](#exact-maxima-for-grouped-lists) we now have matching bounds.

[Choosing the order partway through](#choosing-the-order-partway-through)
gives **8,806** at three slots and **more than 207 · 2^576** at four.
These are the strongest lower bounds here.
For the input side, [all three-slot classes](#counting-all-inputs-with-three-slots)
are now counted, including saved arguments.
The [shift counts](#which-shifts-can-occur-together) give the largest
sets of inside behaviours that one answer can cover.
[Ordered inputs](#when-ordered-inputs-give-a-serial-answer) have
a sharp serial bound even with general guards.
[Choosing the order after binding](#choosing-the-order-after-binding)
gives 6,853 at three slots and more than 2^578 at four.
[Delayed switches and reuse](#delayed-switches-and-reuse)
give 4,099 and 2^576 + 5 before changing the orders.
[All three exits after packing](#all-three-exits-after-packing)
give 4,095 at three slots and 2^576 − 1 at four before the switches.
[Two slots selected across branches](#two-slots-selected-across-branches)
give 2,048 at three slots and 2^575 at four with two exits. Earlier
[switches on a second arm](#switches-on-a-second-arm)
give **68** at three slots and **16,777,238** at four.
Each is the exact minimum for a specified family member.
[Three exits and two independent letters](#three-exits-and-two-independent-letters)
give 67 and 16,777,237 before the extra requests.
The earlier [two-exit examples](#several-tags-on-one-request)
give 24 and 8,227. The [grouped examples](#both-turns-after-the-guard)
force 17 and 65.

Use [Section 23.3](order-five-j.pdf#page=99) with one ground
type o of order one, the spare b and positive before tests at
`g I`, where `I = λp:o. p`. A single answer uses Y of type
`((P → P → o) → o)`, with `P = o → o → o`. Each request supplies
an expression for Y over b and g which returns the value of
every constant callback, including after shift. The answer may
use only Y, b and bound variables. We minimize the maximum
number of Y heads on any branch of its β-normal η-long body.
[Lemma 4.1](order-five-j.pdf#page=12) and the padding argument
in §23.3 reduce this exactly to one prefix and one pruned tree.
This differs from counting visits or simultaneous returns.

## Six are necessary and sufficient for paired strings

Use [the two strings](order-five-j.pdf#page=113), one for each
slot read first. Each letter is a left or right turn followed by
a new call to the same callback. A dash gives b. A guard `!`
introduces a fresh variable under g. Any word may follow it,
ending at that variable. Both outer fields ignore their arguments.
Solutions still have the full syntax of the question.

[Seven requests requiring six](order-five-j.pdf#page=111) have
a common answer (B6). With five blocks, three different first
uses of x and two of y exhaust the available blocks. The
[final conflict](order-five-j.pdf#page=113) leaves no choice for
the next slot. Rebuilding the blocks after an earlier change is
essential. The argument applies to every possible solution by
padding and pruning. Each proper sublist admits five calls.
The bare dash in row 3 is essential. Changing just that field
to `rl-` lowers the minimum to four.

For the upper bound, translate to two order-three parameters.
A first use can expose a guard. At the next use all surviving
rows have a first letter, which one call identifies. The remaining
one-letter operation needs at most one further use. This gives
three per parameter. The [simultaneous induction](order-five-j.pdf#page=116)
is important. Substituting for one parameter can place two
branches for the other in series. The proof bounds both parts
together, starting from the root.

## Which saved arguments also work?

[Projection endings](order-five-j.pdf#page=117) may return
either argument. A request can do this directly or after one
turn. This also covers a value carried through any number of
calls in the same direction before being used. The proof tests
an earlier binary slot on an actual projection when needed.
At a final use it separates a function argument and two
ground arguments. Only one of those parts matters on each row.

[Two failed substitutions](order-five-j.pdf#page=119) explain
a limit. A saved value passed through the other direction
can make two parts interact. Replacing the inner call by
application to the outer argument then loses a hit. Repeating
a direction before the final projection can also lose the
fresh variable. These examples refute that way of extending
the proof. Neither example requires seven calls.

## All productive two-slot inputs

The [two readings](order-five-j.pdf#page=119) inspect what happens
when x is read first and when y is read first. In either case
the result is one chain. If it ends in a saved argument, find
the actual binder of that occurrence, even if several other
binders come after it. This gives 39 possible readings. Also
record any field which is already a left or right projection
before the callback is supplied.

[Twenty tests](order-five-j.pdf#page=121) distinguish **4,177**
classes. The counts are 1,521 with no literal projection,
2,652 with one, and four with two. Exactly **1,708** can succeed
on their own. A [four-row example](order-five-j.pdf#page=122)
works in two calls. Removing just one literal projection while
keeping both readings makes every answer fail.

When neither field is a literal projection, [seven calls suffice](order-five-j.pdf#page=122).
For each orientation, a fourth use may select among several ground
arguments. Make sublists at that use and specialize the remaining
term separately on each. Every surviving row then has a saved
reading in that orientation. The other orientation must have a
guard and needs no fourth use. The argument below removes
one call from this upper bound.

## Adding requests to the seven rows

The [largest extension](order-five-j.pdf#page=125) of (B6)
has **1,356 classes**, counting the original seven. One
six-call tree covers all of them. Table (S6) excludes the other
352 individually solvable classes even if we allow arbitrarily
many calls. This statement includes literal projections. It
concerns lists that contain all seven rows.

The positive check normalizes one fixed answer on every
representative. The separate proof of exclusion follows the
turns forced by (B6) until a dash, a second guard or a lost
variable. It allows fresh literal turns under a younger guard.
A variable saved before that guard cannot return its new
bound variable. This leaves no scope to force seven simply
by adding requests to (B6).

## Three and five when both readings start with a direction

Fixing [both initial directions](order-five-j.pdf#page=130) selects one
of four cells. In each, every solvable list lies in one of eight
sets. The paper gives a term for each set. All have cost at
most three. The first mate and the first final demand on a
changed block determine which terms can still work. This
proof allows saved arguments and literal projections.

The nine rows of (D5) force [three distinct blocks](order-five-j.pdf#page=132).
A guard on one row protects the first change. A different
row protects the next one. A final restart must have a still
larger index. With varying directions, two calls select the
cell and three finish. For sharpness, change the orientation
of (D5) when the two turns differ. The four cells together
give 36 rows. The [four-block obstruction](order-five-j.pdf#page=132)
uses the necessary joint trace and the literal calls of the six
rows with projections in each cell. The exact maximum drops
to three if the initial turns are fixed across the list. Allowing
[immediate outcomes](order-five-j.pdf#page=133) on either side
keeps the exact maximum five. This covers 1,279 classes.
The remaining 429 have a reading that starts with a guard
and continues with at least one direction.

## If one direction is fixed

With [one fixed direction](order-five-j.pdf#page=134) and neither
initial field literal, start the fixed side at stage three.
This gives 2 + 4 − 1 = **five**. The seven rows of (K5) need
all five. A repeated call that keeps the same direction still
matters. It makes a later block strictly younger than the first.
Every deletion has a four-block answer.

Adding two rows forces a sixth call in (K6). One block can
do both the first test and the last change. The final comparison
in the proof takes place after replay restores any earlier turn
erased on the way.

The later proof for [one fixed direction with literal fields](order-five-j.pdf#page=139)
keeps this exact answer. The other reading may start with a
guard. If its first fresh test comes before the first mate, use
case Z. Otherwise use case U. Compare the first demand on a
changed block across requests. This permits arbitrary turns
and changes while waiting for that demand. The proof includes
the restart that gives the opposite turn in an earlier test.

One combination needs a stronger argument. In the two groups
A and B an argument saved before entering a guard cannot supply
its new variable. But a later save can. The proof using a
[ground variable](order-five-j.pdf#page=144) compares the
entire term at the inside level. It leaves still unused older
pairs open. A call that resets a block creates fresh names for
its new copy. Each actual first demand removes one open pair
and substitutes into all surviving copies of saves. This
forces a particular guard on the second request even with
arbitrary uses of the saved arguments.

In [the check](both_fixed.py), form 474 sets by the rules,
of which 465 are distinct. Removing contained sets leaves
one with no X of kind d, 75 further sets from U and 132 from Z.
Each has a specific five-block tree. Their union is all 700
individually solvable classes in this case. Keeping one tree
per maximal set is enough because every solved list is covered
by the proof for arbitrary length.

The argument for [probing the other direction](order-five-j.pdf#page=147)
gives six if a solution starts on a side with no leading guard
followed by a turn.

## Joining two arms

Start at `x_i` with right child `y_i`. Exclude whole first readings
`!l` and `!lr`. In particular the request `!r,-` forces these two
heads on the right. With [an immediate mate](order-five-j.pdf#page=147),
the 208 choices for the left group are independent of the 76
choices from case U and the no-d case for the right group.
The other 146 rows all start with `!` or `!r` as their whole
first reading.

Using a separate call to pick a group would give seven.
Instead, the last two blocks sometimes finish the left group
and sometimes finish the right. A third slot records either
an initial turn or a changed turn. Its two branches separate
the two groups when they both need to use those last blocks.

[The check](both_merge.py) tests each part of this six-block
tree with the other part blank. It checks the common heads
and the slot condition for every pair. The proof that
[filling preserves a hit](order-five-j.pdf#page=147) then
gives every joint answer. A fresh rigid function at each
blank must disappear from the normal form. Otherwise the
blank would leave a miss where a hit was required. This
works with all 12 slots in scope. It allows duplication,
literal fields, saves and calls under the observer.

The 15,808 pairs give incomparable sets by (F5). The example
(B6) still requires six. The condition concerns the existence
of a tree with the stated first two heads. The lower bound
allows all answers.

## Leading guards on one side

Take any successful prefix tree. Call its first slot x and its
reading X. If X starts with a guard followed by a turn, call that
a leading direction. Count `!lr` as both directions. If there is at
most [one leading direction](order-five-j.pdf#page=150), **six**
is sharp. There is no condition on the other reading Z.

A leading direction forces the next head. Either it is the mate
of x in the same block, or it tests y on another block. A fresh
x would repeat the guard. For [a fresh second slot](order-five-j.pdf#page=149),
we can group by the direction of Z if Z has no initial guard
with a turn on the rows that need this test.

When both readings can start with a guard, the two kinds of
rows constrain the same tree. On a shared turn neither fresh
test works. One of the two existing mates must come next.
Whether this is possible can depend on which block is older.
In the older case the proof needs a literal projection. In the
younger case one [pending mate](order-five-j.pdf#page=153) can
save an argument under the guard and use it after a restart.
The proof compares that mate on actual arguments.

For a concrete failed construction, the two R arms of index
three in (C6) can require [two different exits](order-five-j.pdf#page=155).
With the left tag and only the right exit, the reading pair
`lr+rl,l!r` misses. The repaired tree uses the surviving old
direction to select between the two exits.

The finite check verifies the chosen factors by direct typed
normalization. Combining them uses the filling proof of (M6).
Selecting the factors for an arbitrary successful tree is a
separate mathematical argument. No search cutoff rules out
a longer tree.

## When either root arm uses the mate

Now allow both leading directions. If either child of the
first x is the y from its own block, **six** is sharp. In
the remaining case for this result the other child of x is
a y from another block. We can put it on the left. After a
change on the right, the new visit to this left child must
work with the actual pending mate. Its original direction
may differ from the one now recorded.

There are [eight pairs of arms](order-five-j.pdf#page=157).
Classify each child of the fresh y by its first head and
which leading guards reach it. A fresh x would repeat an
x guard and a fresh y would repeat a y guard. At a meeting
one of the two mates must be first. When a reading can
save an argument, stop the comparison before a return.
A saved return needs a final demand or else the save is
still pending. The proof gives the stopping events for
each case.

In [an example with two changes](order-five-j.pdf#page=160)
both final tests need distinct exits. Two further turns
let them share the same six blocks. The [ID check](order-five-j.pdf#page=161)
covers all 7,280 choices. It normalizes their parts and
checks the common heads and absence of repeated slots for
every assembly. The passage to whole trees uses the filling
proof above. The seven requests (B6) supply the lower bound.

## Both root arms use a fresh slot

For the 680 individually solvable classes without literal
projections the maximum is **six**. This means every solvable
list has a six-call answer. Some lists are incompatible.
The same lower example (B6) applies. This result does not
use the proposed decision on words.

Here is the larger scope in (D6). Start any successful pruned
prefix at x in block i. The only remaining shape has a fresh
y on each root arm, with both directions of a leading X
and at least one leading Z. Group the rows by their first
directions. A vertical row starts X with a guard and then a
direction. Its other reading Z starts with a direction.

* If i is the oldest block, the bound holds.
* Otherwise, in each group containing a vertical row, require
  one such row with nonliteral y. When any vertical Z in this
  group changes direction, require that witness among those
  which change. The proof puts no other condition on literals.

The [comparison of two visits](order-five-j.pdf#page=162)
stops before a saved argument could be returned. The
nonliteral witness keeps all the y turns under that guard
younger than i. Thus the argument can compare them after a
switch of i, even if the other arm left some older x turns
recorded.

For a [direct check on the branches](order-five-j.pdf#page=164),
test the mate of x on a constant returning a fresh name, then on
the projection named in the request if needed. These tests
determine the outcome of every possible saved return through
that mate. The program retains all outcomes for each receiving
case. A successful check requires every one of them to work.
It checks a whole pair of branches on each row, then uses
the filling argument to put the choices together.

An [earlier slot can change the return](order-five-j.pdf#page=166).
In the five-request example the two second slots are both
younger than i. But an even older x is still recorded.
The other arm can use its y as the mate, where a direct visit
would see a fresh projection. Removing that x loses one row.
This limits the comparison. The example itself takes only
four blocks.

## Fifteen requests force seven

The [15 requests at two slots](order-five-j.pdf#page=167) in (B7)
need **seven** calls. Removing even one request permits six.
This uses a single atom and both arguments of the binary fields.
There is one saved return. Two different requests start with
a projection in one field. The equation has one order-five
unknown used 15 times.

The first x must be younger than some block. Otherwise a save
on row 15 resets everything else. The other arm would have to
enter a second guard before the saved argument could return.
In the seven-block tree, x at block 0 gets tested before this
reset. Its mate can still select the required return.

The [proof of the seventh call](order-five-j.pdf#page=169) counts
blocks after the next y. On one route the first changed x
has to preserve a guard. Another x must separate that return
from one that needs the opposite pin. A fresh y distinguishes
the two original y directions. If only those three blocks are
left, replay leaves no place for the x call on row 11.

The lower proof uses arbitrary pruned prefixes. The script
checks the seven-block tree, all 15 smaller lists after one
deletion and the equation transfer. It makes no assertion
about the fewest requests needed to force seven.

## Seven with two younger blocks

The [seven with two younger blocks](order-five-j.pdf#page=170) theorem allows any
number of blocks older than the first x. In both arms, the
first y must use a younger block. Those two blocks may be
the same. Earlier results also cover the other root shapes
outside (D6).

Only one direction of comparison can fail. In one arm an
earlier x test survives the switch. On the other side its
mate can select a different child from a fresh y test.
The [tests before and after a change](order-five-j.pdf#page=174)
give restrictions on which fields must be literal.
They also explain why saving the left child cannot help
when the fresh y would have gone left anyway.

Block 0 holds this earlier test. The new root is on block 1.
Both second tests are on block 2. The other four blocks serve
the direct and returning visits. The [checks of both columns](order-five-j.pdf#page=176)
cover the rows on pieces of the tree. The pieces agree
where both have a head. Filling the remaining holes preserves
each previous hit, even after a restart. This last step and
the choice of cases use the mathematical proof.

## A shared older second block

With [a shared older second block](order-five-j.pdf#page=177), move that test to the
front and keep the same four subtrees. When the first
reading starts with a direction this preserves the result.
There is an exception for a guard before the first turn.
The swap may let a projection use its child without entering
a second guard. A call that keeps the same direction closes
this exit. In [the proof of the swap](order-five-j.pdf#page=177)
this is the change from `*+dj` to `*d+dj` in (O3).

The new second block is younger. The construction can keep
the same second index on both arms, even when one arm has
no vertical request. Swap back and restore the automatic
rows. Four test trees illustrate the proof. Without (O3)
five results would change.

## Seven are necessary and sufficient

The [exact two-slot maximum](order-five-j.pdf#page=179) covers every
solvable list in this prefix problem. The lower example is (B7).
At two slots the search can stop after seven calls without using
the word decision in the rest of the draft.

The last case is (D6) with different second indices. At least
one precedes the root in the order of the binders. On that side
a change can erase the root record. A later change of the root
can leave the earlier record in place. Two facts handle the
asymmetry.

* The [six pairs](order-five-j.pdf#page=181) agree on tests inside
  the observer within each pair. Put the earlier fields in as
  variables. A test with constant misses can force the body to
  return the free pin before using any of those fields. This
  proves an open reduction. It still works when the real earlier
  fields include projections.
* To check [which turns survive](order-five-j.pdf#page=186), put
  a left projection and a constant miss in each untested pair.
  Replace one projection by a miss as well. The result changes
  precisely if the first test needed that projection. The proof
  substitutes the real pair in the body, in the suspended guard
  and in the later assignments. It distinguishes fresh creations
  from the copies retained in a saved argument.

The [three possible final demands](order-five-j.pdf#page=184)
distinguish a return at the root slot, a return at the earlier
change and a return after a new change. This choice applies
to rows starting on one side. Rows starting across from it can
need a different exit. In particular all four reverse exits
are included when the later C must send a dash to A in (L6).
The first version of the check omitted three of those exits.
The same trees pass after expanding the loop from 432 to 1,728.

The [adjacent example](order-five-j.pdf#page=191) uses
`lr+ll, l!r`. A first attempt reused the old slot in the
neighboring column. It gave `g (λp. b)`. The fresh test gives
`g (λp. p)`. The check also pairs each column with the same
exit choice used to assemble its neighbor.

### How the finite check works

The argument applies to arbitrary finite solutions before any
finite table is used. It gives choices of labels, indices and
bits for each group of rows. The program builds a tree for each
required choice. It tests the parts **after** resolving any
disagreement in the proposed trees. Every tested part extends
to the same assembled tree by filling spare leaves. The tests
for a column include both starting directions.

The [certificate calculation](order-five-j.pdf#page=193) uses
a trial reduction to suggest a smaller tree. It verifies the
suggestion by type checking and normalization from scratch.
For a fixed row it credits this hit only to trees containing
every prescribed slot at its exact address. The filling lemma
justifies this step. The trial reduction need not be minimal or
exact. The program checks that each removal includes the selected
tree and exhausts the required pairs. Numbers of required pairs
are larger than numbers of typed reductions.

The scripts cover the positive construction. The classification
of arbitrary starting trees, the filling lemma and the lower
bound remain ordinary mathematical arguments. The result is
specific to this one productive parameter and a spare.

## Removing the fourth request of (B6)

The [three extensions](order-five-j.pdf#page=136) in (Q3) give
a test for every list containing the other six requests.
The test allows all literal fields and saved arguments. The
maximal sets contain **1,414, 1,356 and 1,344** classes. All
three contain the same 1,323 classes in common. Their union
has 1,423. Their minima in order are **four, six and six**.

After the common first tests, the right arm must either use its
mate or test a new block. A second test there excludes all
the leading guards in group N. The first demand on a changed
mate then separates the other groups. These two arguments give
necessity for trees of any length. The script checks sufficiency
on canonical supplies by exact typed reduction.

## Five are sometimes necessary

The [seven requests](order-five-j.pdf#page=106) and tree (B5)
give a common answer. Rows 1 and 2 force two blocks whose x
appears first. Rows 4, 5 and 6 force two whose y appears first.
With just these blocks, the next mate on the right must serve
rows 4 and 7 in incompatible ways. The [replay argument](order-five-j.pdf#page=107)
checks the cases where a restart rebuilds younger blocks. It
does not assume the order of first use is the binder order.

Removing any row admits four calls. This says the list is
minimal by inclusion. A different list might force five with
fewer requests. A second shortest solution has only four
distinct blocks on its rightmost path. Multiplying five by
the number of ordered prefixes on that path would require a
new argument.

## Four suffice when the observer is always applied to I

First take ordinary direction words followed by a single
fixed outcome. A completed tree asks for the next letter of
one of two words and stops at the first end it reads. Each
direction need be used at most once in a word. The
[four-call construction](order-five-j.pdf#page=109) uses
one pair of calls for each word. One reads the current
direction. Its partner remembers the first. The [six requests](order-five-j.pdf#page=110)
in (B4) require four by a finite exhaustive argument.

For [arbitrary saved arguments](order-five-j.pdf#page=110),
replace `g I` by a ground letter. There are two tests for a
callback, according to its first slot. Each gives a chain
ending in that letter, b or an earlier bound variable. In
the third case the reconstructed chain contains neither
ground letter. Extend every path to use both fields of each
primary block. At the primary block for the hit, substitution
eliminates every b leaf. This covers references to earlier
arguments, even across several nested calls.

A call below g can require *its own* fresh variable. Treating
that application as a ground letter would lose the distinction.
Rows 1, 2, 5 and 7 of (B5) use such tests. The
[same call minima in pure equations](order-five-j.pdf#page=353)
follow by §23.4 with one unknown of order five used many times.

## Lower bounds at every arity

For m ≥ 2 take Y with m binary slots. We still count its
written uses on a branch. Put

```text
D(m) = sum of m! / j! over odd j with 3 ≤ j < m.
```

There are lists with **minimum 2 · m! + 3 + D(m)**. For two
through six slots the numbers are **7, 15, 55, 263, 1,569**.
The ratio of this earlier lower bound to m! tends to 1 + sinh(1).
We first got within one call in two steps.

1. Use [ordered tags](order-five-j.pdf#page=194), each an ordered
   choice of m−2 slots, to separate groups. Every block on
   one request expects the same tag. A smaller first mismatch
   skips that block and a larger one fails. The earlier groups
   each force four different blocks on one common path before
   the final group can act. Those blocks stay unavailable in
   the final group even after a restart. Its seven rows require
   six more. With n tags the minimum is 4(n−1)+6.
2. Use [incomplete tags](order-five-j.pdf#page=208) to start the
   final tag early. Defer the penalty in an earlier group until
   a new slot is tested beyond that final tag. Each of D(m)
   earlier starts has to finish at its own binder. The rules
   for delayed tests place those binders strictly before
   every block charged to an earlier group. The last start
   shares a binder with the final six.

At four slots the start words are 1, 2, 3, 4 and 23. Their
finishes are 12, 21, 31, 41 and 231. The first four cost
four calls. The eleven earlier groups cost 44. The final
group costs six, including the binder used for 23.
Swapping the fourth and fifth binders loses the guard
on the fourth start. This gives 54 for these 72 requests.
The proof of minimality uses the forced order of events.
The typed checks below test the witnesses and controls.

### A tag can remove one call

For the fifteen tests use a tag of length m−2, then start the
two-slot request on the two letters left over. A tag is an ordered
list of distinct letters. Each block reads it separately.

* If a [mismatch skips the block](order-five-j.pdf#page=211),
  **six** is exact for any nonempty tag. In the six-call tree a
  switch keeps an earlier skip. On the direct path the same index
  is still available to make an active test. Two requests see the
  same written position and take different turns.
* With [the last letter checked](order-five-j.pdf#page=217), the minimum
  is **seven** for every tag. After a mismatch only m−1 distinct
  letters can pass, including letters read before a switch.
  A retained block below a newer guard cannot extend that set.
  To distinguish the direct and replayed entries at an older block,
  it must pass the entire tag and the first omitted letter.
  It cannot use the other one where the two entries meet again.

The common path here stops **before** the first active query.
A mismatch there repeats even under a reset. A mismatch in a child
of that query can disappear upon switching to the other child.
The proof keeps those later blocks available.

### Combining seven calls with the earlier groups

Use [the four earlier tests](order-five-j.pdf#page=221) A, C, U and V
for each tag except the last. Leave out W. The last group itself
forbids an early use of the mate at the first y block. This forces
the fourth block of each earlier group. At three slots the first
eight blocks read the following pairs along their common path.

```text
12 12 13 13    21 21 23 23
```

Each block leaves one letter unread. All eight have already mismatched
on the fifteen requests for tag 3. They cannot supply any of the
seven further blocks. Thus these 23 requests have minimum **15**.

At four slots use tags 23 and 43 in the last two groups. End the
delays at 23. A delay at 43 would allow only one completion of 43
before the first active query. The fifteen requests force at least
two. The ten preceding groups use 40 blocks, the group for 23 uses
four and the group for 43 uses seven. The earlier delays add four,
giving **55** on 69 requests. With the delays omitted the minimum
is **51** on 59 requests. The same proof works at every higher arity.

### Exact maxima for grouped lists

With [one strict tag](order-five-j.pdf#page=223) the maximum is
**seven** for any number of slots from two up. Use any list of
productive two-slot tests after that tag. A solution gives a
two-slot solution by inserting the tag rule into the answer.
This can change the cost. In the other direction testing a tag
just inside each binder costs no extra calls.

With [all tags](order-five-j.pdf#page=223), keep A, C, U, V in each
earlier group and use the penalties of (BS). Add arbitrary
productive two-slot tests there under the same rules. Use any
nonempty two-slot list at the last tag. The maximum is
**2 · m! + 3**, or **2 · m! + 3 + D(m)** with the complete delays.

The tests in each group can be checked separately. The last list
must be solvable at two slots. In every earlier group there is one
largest set of **1,123 classes**. To test a row, require a guard
somewhere. Read x first. If it starts right, inspect the reading
for y instead. The selected reading must be a bare guard, a guard
followed by left alone, or a left turn before any guard without
a final dash. This includes the initial turns of saves.
[One four-call tree](order-five-j.pdf#page=224) covers all these
classes. The proof of exclusion applies to answers of any length.

[Deleting mismatches](order-five-j.pdf#page=215) gives more than
the maximum. The [actual cost of the last group](order-five-j.pdf#page=223)
adds exactly to four per earlier group and the cost of the delays.
Use the final list with its tag still in place. If it contains only
`(!,-)`, this summand is one. The total is then nine at three slots
and 49 at four slots with delays. Keeping all fifteen final tests
makes the summand seven.

On the common initial path, evaluate each first demand until the
first active query. A block which has already mismatched can now
only go right or fail, at both observation levels. Replacing it by
right projections preserves every hit, even in a copied or saved
term. Deleting its earlier tests changes no other block's sequence.

### Varying the earlier groups

For [independent costs](order-five-j.pdf#page=226), choose one
condition for each earlier group. The last group is still arbitrary
and nonempty. The numbers are contributions to the family maximum.

| Calls | Condition on an earlier group |
| --- | --- |
| 1 | Every first reading X is a bare guard or starts left before a guard. |
| 2 | Neither reading starts with a guard followed by a turn. |
| 3 | X never starts with a guard followed by a turn. Some second reading Z is a bare dash. |
| 4 | Include A, C, U and V as above. |

Add the chosen numbers, seven and the cost of any delays. For example
with three slots and neither reading leading in the earlier groups,
the maximum is eleven. Each group can use the last seven indices on
its side branches. The construction keeps those indices free on the
path through to the next group. A guard may require its own variable,
so a test that just routes to a fresh solution can lose that variable.
The three-call case keeps the second reading's mate available.

The penalties matter. At three slots, use one immediate hit on
the smaller remaining letter at each tag. Let each block read its
own tag and this one further letter. With only the ordinary strict
mismatch rule all six orders work. The extra penalties leave just
the order 1, 2, 3. In particular a row for tag 2 already fails on
the second letter of a block starting with 3.

### Without prescribed earlier rows

A two-slot solution needs an extra property to serve as an earlier
group. On its rightmost path each block occurs at most once. The
argument keeps track of [which block is first](order-five-j.pdf#page=228).
With delays, the penultimate group needs slot 1 first at its oldest
block. The property is sufficient as well.

The maximum **2 · m! + 3 + n** still holds
[without the four prescribed rows](order-five-j.pdf#page=229)
if earlier readings can start with a guard followed by a left turn
but never by a right turn. Here n is zero or the full D(m).
The last group is unrestricted. A second sufficient rule applies
when a dash rules out asking for the other slot first. In
[joining the two arms](order-five-j.pdf#page=230), the second
test in the right arm uses the same block that can supply an
older argument on the left. The two roles can coexist because
the intervening calls reduce with that block's fields still free.

### Both turns after the guard

Keep all m!/2 groups, the two additional penalties of (BS) where
specified, and at least one request in each group. Drop all four
prescribed rows and all direction restrictions. Each core can use
either argument, a literal projection, or a saved argument.
Write N = m!/2, p = m!/6 and n = D(m). The second and third
lines require m ≥ 4. In all lines take the maximum over solvable
lists. The columns give the resulting numbers of calls.

| Group rules | Exact maximum | m = 3 | m = 4 | m = 5 | m = 6 |
| --- | --- | ---: | ---: | ---: | ---: |
| [No delays](order-five-j.pdf#page=240) | 5N + 2 | 17 | 62 | 302 | 1,802 |
| [All delays](order-five-j.pdf#page=240) | 5N + 1 + n − p | — | 61 | 301 | 1,807 |
| [All delays and optional tests](order-five-j.pdf#page=243) | 5N + 1 + n | — | 65 | 321 | 1,927 |

**Why five?** In [nine requests per earlier group](order-five-j.pdf#page=232)
four distinct blocks must use the tag and one further letter
on the common rightmost path. The fifth block has already read
the whole tag when the first active field is reached. Its next
test is on a side branch. An actual call there on one request
must retain an older pin on another block. On a different
request a literal projection occurs at that same place. These
two tests fix the order and exclude completing the tag later.
For the [upper bound](order-five-j.pdf#page=235) two fresh
fields keep the rightmost exit available. Their order depends
on which binder is older. The remaining side branches can all
use the same last seven blocks.

**Why can requiring the delays lower the maximum?** The first
block at the penultimate tag must now be oldest. Four blocks
suffice there. Each delayed block keeps its completed word up
to this penultimate test. Exactly p of these words are full
tags. For each such group, either four blocks suffice or
the fifth can be this earlier block. In particular at four
slots all four delays can serve twice.

**Why the last line changes the answer.** One extra test for
each full tag asks for a return under the pin of the last delay.
The old block ignores its arguments and cannot return that
later pin. For the last full tag we include a restricted copy of
one ordinary row to rule out an earlier turn. These changes do
not increase the number of slots. At four slots the 61-call
construction passes the first 120 rows of the 124-row example,
then loses precisely the four tests of the return. The
65-call construction passes all of them.

[For arbitrary productive requests](order-five-j.pdf#page=245)
the last line gives a lower bound for m ≥ 4. Its ratio to m!
tends to 3/2 + sinh(1). The upper argument requires the tag
rules even if neither reading has a direction restriction.

## Several tags on one request

[The new list](order-five-j.pdf#page=245) gives an exponential lower bound.
Number the tags from 1 to n, then add a last one e. Each tag
is a sequence of m − 2 different slots. The instructions for
the two remaining slots can vary across tags in the same supply.
The number of possible tags is N = m! / 2.

For any 1 ≤ n < N a single finite list has exact minimum
**2^(n+2) + 3n + 2**. Taking n = N − 1 gives
**2^(N+1) + 3N − 1**. The first three values of this lower
bound, for three through five slots, are **24**, **8,227** and
**2,305,843,009,213,694,131**. These numbers count written calls
on one branch in long form. An arbitrary answer can be put in
prefix form without increasing this count.

1. Leave the rightmost path at one of two tests per earlier tag.
   At each later tag choose left or right. The tags chosen on
   the left give an increasing list. Each new destination needs
   [an older block than its parent](order-five-j.pdf#page=248).
   A test going right at a skipped label places its destination
   strictly after that skipped child. This separates even two
   lists that end at the same tag.
2. The last tag is also a possible destination. Its earlier blocks
   could in principle serve part of the last fifteen requests.
   [The last boundary request](order-five-j.pdf#page=250) forces
   genuine calls at positions where row 14 can project. A guard
   at the preceding tag rules out earlier blocks there. The
   strengthened seven-block argument then counts seven more.
3. [One tree](order-five-j.pdf#page=251) realizes the count.
   At three slots the two departures at label 1 use five and
   four blocks. Those at label 2 use three and two. Three further
   blocks and the last seven bring this to 24.

The proof uses the initial path, pruning and substitutions at
both levels. It is independent of the general decision on words.
The upper construction serves this particular list. An arbitrary
supply may use either slot of any pair, keep a supplied argument
or make other choices before a tag is complete.

## Three exits and two independent letters

[The three-exit lists](order-five-j.pdf#page=253) give a lower
bound of **2^(m!) + max(3, m! − 3)** for every m ≥ 2. At m = 2
use (B7). For m ≥ 3 again take n earlier tags and one final tag.
Use one symbol for each remaining letter of a later tag. This
time one request can use both symbols, even in opposite directions.

For any 1 ≤ n < m! / 2 and any subset of ℓ of the 2n optional
switch requests, the minimum is exactly
**4^(n+1) + 3 + max(0, ℓ − 4)**. This is a minimum over arbitrary
answers for the given list. The argument is independent of the
decision on words.

* On the [three exits](order-five-j.pdf#page=254), the first
  choices are left-left, left-right and right-left. The same
  physical block cannot pay for two different exits. Two tests
  for one tag can occupy distinct blocks. Testing a field after
  its opposite in the same block can lose where a fresh block
  would hit.
* [The comparison on arbitrary answers](order-five-j.pdf#page=256)
  puts a child before its parent in binder order. A demand
  skipped on the way to a later symbol comes first in that
  order. The three trees at each label lie in disjoint intervals.
  At three slots the trees cost 48 and 12 blocks at the two
  earlier labels. The last seven give **67**.
* [The realizing tree](order-five-j.pdf#page=258) tests a skipped
  symbol's mate in the direction determined by the **other**
  symbol. Always passing right fails. On the first exit take
  just eX and skip 2Y. Changing one branch at the mate of eY
  loses this request.
* [The switches](order-five-j.pdf#page=260) require separate
  positions on the rightmost path. The last seven blocks can
  supply four of these positions on a different arm. Keep any
  switch of the penultimate label among the shared positions
  to avoid repeating the last boundary guard.

The [script](both_departures.py) includes the example with
460 requests, the failed simplification and individual order
reversals. Only the proof is used for the lower bound. The
four-slot value **16,777,237** is by the formula with n = 11.
No tree of this size was generated.

## Switches on a second arm

[The stronger list](order-five-j.pdf#page=263) adds one request
at the last tag and a second version of each included switch.
The minimum is **4^(n+1) + 3 + max(0, ℓ − 3)** for n earlier
tags and ℓ switches. This is a lower bound of
**2^(m!) + max(3, m! − 2)** for unrestricted lists, m ≥ 2.

Why does it increase? The [control path](order-five-j.pdf#page=263)
turns left in the last group. All ℓ switch positions have to
occur on this same path. Four blocks on the path must be used
for the last tag, so at most three of its seven blocks are free.
The [new seven-block tree](order-five-j.pdf#page=266) frees all
three, on each of two arms. The proof permits the same switch
index on both arms.

At three slots, [five more requests](order-five-j.pdf#page=267)
raise the minimum from **67 to 68**. They rule out 67 as a
general upper bound. The [typed check](both_second_arm.py)
tests all 465 requests together. Failure of the particular old
tree alone would not prove the lower bound. That part of the proof
uses an arbitrary pruned answer. At four slots the full formula
gives **16,777,238**. Only smaller instances were run.

## Serial calls and interleaving

A serial answer tests a fresh block, then starts again without
its slots. For supplies in which every observer is applied to
the identity, the [serial maximum](order-five-j.pdf#page=267)
is exact for every m. At step i in level order a full binary
tree has m − floor(log₂ i) slots left on the path. Multiply
the first i such numbers and sum these products for i from
1 through 2^m − 1. This gives the last column.

| Slots | Lower bound with interleaving | Exact serial maximum |
| ---: | ---: | ---: |
| 1 | 1 | 1 |
| 2 | 4 (sharp) | 6 |
| 3 | 30 | 69 |
| 4 | 2,861 | 5,740 |

Any solvable list in this class admits a serial answer.
The first useful test reveals a hit or sends two rows to
different leaves. The proof inspects the actual callback
with older slots free. It allows a restart to return at
a leaf in a previously skipped branch. The
[counting proof](order-five-j.pdf#page=270) makes many lists
that cannot share an answer. One list per Boolean function
forces enough different full trees, even with arbitrary
interleaving. The ratio of the two maxima tends to one.
No exact interleaved value is given here for m ≥ 3.

A [separate bound](order-five-j.pdf#page=271) applies even
with calls inside the observer when the finite test (RP6)
holds. For q nonempty requests this costs at most 2q − 1
written calls on a branch. The second bound in (RP8) is
independent of q. The [three guarded rows](order-five-j.pdf#page=275)
cannot be solved serially. Two other supplies have the same
two first readings but react differently to a callback
that asks for a projection under the observer. This is
why (RP7) does not give the unrestricted maximum.

The [script](both_serial.py) checks examples by typed
normalization. In the two-slot example from (RP3) six
serial calls become two when interleaved. The numerical
bounds for the first four arities use integer arithmetic.
No large family of lists from (RP5) was enumerated.

## Directions fixed within each request

For [one direction per request](order-five-j.pdf#page=276) at each slot,
the sharp maximum at two slots is **four**. Different requests
may take different directions. A request may save an argument
or call the observer. Every occurrence of a field in a given
slot of that request must ignore the same argument. The answer
itself remains unrestricted.

After changing the order of the arguments within a row, the
left-path tests apply. At two slots we need only the first
starts and first completions for the two possible orders of
the letters. A first miss may become a hit at its mate.
This delay can force one binder to be older than another.
The [four binders](order-five-j.pdf#page=277) suffice by moving
an immediate completion to a younger block when needed. The
[eight oriented requests](order-five-j.pdf#page=279) force
one strict comparison on one arm and two on the other.
Together they require a chain of length four.
All eight deletions admit three calls.

With stable responses, meaning that a miss stays a miss,
the exact maximum for at most q requests with m slots is
**min(q, m!)**. For arbitrary delays, (OD2) counts the blocks
that reveal a direction and the delayed winners. Its upper
bound at three slots is **61**. The unrestricted examples
already need at least **68** there. They allow directions
to change within a request.

## Few requests can force many calls

For fixed J with both arguments available, an arbitrary number of
slots can change what a short list requires. These are exact minima
for particular lists. The maximum over all lists at the indicated
slot counts is still open.

| Requests | Slots | Minimum calls | Construction |
| ---: | ---: | ---: | --- |
| 6 | 7 | 10 | Labels |
| 7 | 8 | 19 | Labels |
| 8 | 9 | 35 | Labels |
| 10 | 10 | 126 | Labels |
| 14 | 72 | 66 | Vectors |
| 16 | 1,036 | 1,026 | Vectors |
| 18 | 1,048,598 | 1,048,578 | Vectors |

The [label construction](order-five-j.pdf#page=281) uses t tests and one
restart test. Make a label for each subset of size ceil(t / 2)
that meets both halves of a fixed partition into two nearly equal
parts. The minimum is one plus the number of labels. It is the central
binomial coefficient for odd t and one less for even t. Each label
has to appear in the scope of the same application of the reader.
The [scope argument](order-five-j.pdf#page=282) rules out internal calls.
The [encoding](order-five-j.pdf#page=283) tracks which binders remain
available when a call restarts part of the prefix.

The [vector construction](order-five-j.pdf#page=285) gives a doubly
exponential lower bound in the number of requests. Choose l ≥ 2
and k between 1 and the central binomial coefficient of l. With
2l + 6 requests and 2^k + k + 2 slots the minimum is 2^k + 2.
In [one final test](order-five-j.pdf#page=286) the observer makes
the common answer transmit each of 2^k separate inputs. Why can a
single call not serve them all? A [comparison with one other test](order-five-j.pdf#page=287)
shows that a call transmitting there can return the token for at
most one vector. The proof allows arbitrary higher calls within
the argument providing this connection.

This disproves the bound 2q − 1 for unrestricted lists of q
requests. The condition in (RP8) remains essential. These
constructions let the slot count grow. They do not prove
that a bound depending only on q is impossible.

The [worked checks](order-five-j.pdf#page=288) include all full
label lists in the table through eight requests, and vectors
through six bits. Larger entries follow from the proofs.

## Two slots selected across branches

For one productive Y with m ≥ 3 slots, allow both arguments on every test.
One [explicit list](order-five-j.pdf#page=289) needs exactly

`2^(B_m − 1)` calls, where `B_m = product of (m − j)^(2^j) for 0 ≤ j < m`.

| Slots | B_m | Available codes | Exact minimum at full capacity |
| ---: | ---: | ---: | ---: |
| 3 | 12 | 6 | 2,048 |
| 4 | 576 | 288 | 2^575 |
| 5 | 1,658,880 | 829,440 | 2^1,658,879 |

This gives a lower bound for arbitrary solvable lists. The matching
upper bound is for this family alone. It uses no assumption about
unrestricted higher-order matching.

1. Choose one code per two-slot name. With three slots, ask for
   the root and its left child. Together they give six ordered pairs.
   [Finish on the right](order-five-j.pdf#page=290) where two fields
   are still unused. More generally keep the rightmost subtree
   of depth two blank.
2. Count the enclosing binders that have an actual use in a single
   subtree. An [example with two physical calls](order-five-j.pdf#page=291)
   produces six occurrences along a branch after opening. Only two
   supply names still needed at the last test. A restart can leave
   the other binders in place but erases their use below it.
3. [Give each occurrence its own index](order-five-j.pdf#page=291).
   Keep these indices when pulling out and pruning the calls.
   The [two exits](order-five-j.pdf#page=292) force two disjoint
   lists of indices at or below one common test. The answer has
   to keep them all available at that test.
4. With s codes the minimum is 2^(2s − 1) calls. The
   [matching answer and counts](order-five-j.pdf#page=294)
   use one call per index. The minimum uses the largest number
   of calls on a branch of the long answer. See the
   [eight-call example](order-five-j.pdf#page=294) for two codes.

At three slots and all six codes, the [program](both_codes.py)
checks all 21,500 rows after decoding the pairs. It identifies the
source of each observer and checks that reversing the order of the
two indicated calls fails on 11,264 comparisons. The full packed
equations are tested through three codes. The larger numbers in
the table follow from the mathematical argument.

### Why six codes is exact

For independent productive parameters with k₁, …, kₙ binary
slots, the [exact packing test](order-five-j.pdf#page=295) is

`B(k₁) + … + B(kₙ) ≤ B(m)`.

A single m-slot parameter then recovers each original parameter
in one call. The same condition is necessary even if a decoder
may call it repeatedly. It is also necessary if the only demand
is one fixed map on tuples preserving and reflecting solvability
of every finite list. With three slots the budget is 12. One
can take six two-slot names, or five two-slot and two one-slot
names.

The [incompatibility argument](order-five-j.pdf#page=296)
counts the full trees for one call. Some lists force the answer
to use a particular one. Even with unlimited calls, one common
answer cannot serve two of those requests. With m slots the
largest family of individually possible but pairwise incompatible
requests has exactly B(m) members. Within a class that agrees
after erasing the observer, an unsolvable list has an unsolvable
sublist of at most B(m) members, and that bound is sharp.

The [checks](both_capacity.py) cover all feasible multisets
through three slots and one mixed four-slot example at capacity.
This limits the independent names we can represent, leaving
open the largest number of calls needed for general lists.

## All three exits after packing

The [three-exit proof](order-five-j.pdf#page=297) uses all s
names as starting points. Every request still supplies just one
productive Y and every test can use both arguments. At each
starting name with j later names there are three groups of
4^j calls. The sum is **4^s − 1**, including three calls at
the last name. At s = B_m / 2 the cost is **2^B_m − 1**.

The key is the [order of a surviving pair](order-five-j.pdf#page=298).
Label each use by the actual position where its binder was
introduced. A restart can erase that pair. It can never put
the old pair back into a new callback. Suppose a guard saves
a value at one index, a later test really calls again at
another, and the saved value returns below that test. If the
return stays on this path, its source must be earlier in the
original prefix. The proof checks the path requirement on
each comparison, including the case of a literal projection.

This lets us [count across different branches](order-five-j.pdf#page=299).
It does not require all the pairs to be in use at one place.
With two names the first name costs 12 calls. A boundary test
keeps a value from the twelfth call while the next three
calls are used. See the [15-call example](order-five-j.pdf#page=300).

| Slots | Names | Exact minimum in this family |
| ---: | ---: | ---: |
| 3 | 6 | 4,095 |
| 4 | 288 | 2^576 − 1 |
| 5 | 829,440 | 2^1,658,880 − 1 |

The [tests](both_three_codes.py) cover all 42,626 rows on
six names after decoding and 22,192 reversals of required
orders. They check the original terms and combined equations
through three names. The proof gives the lower bounds for
arbitrary answers to these lists. The matching upper bound
uses the stated family.

## Delayed switches and reuse

With both arguments available, an [explicit family](order-five-j.pdf#page=301)
forces more calls than the three-exit examples above. For m ≥ 3 slots let

- K = 2^(m − 2).
- C(d) = 1 + K + … + K^(d − 1), with C(0) = 0.
- D(n) be the first d with C(d) ≥ n.

Use s of the B_m / 2 two-slot codes. Each code has a first
and a second field. Choose n of the 2s − 1 fields other than
the last code's second. The new list has minimum

**4^s − 1 + D(n)** calls on a branch.

| Slots | Names | Extra tests required | Extra calls | Exact minimum |
| ---: | ---: | ---: | ---: | ---: |
| 3 | 2 | 3 | 2 | 17 |
| 3 | 6 | 11 | 4 | 4,099 |
| 4 | 288 | 575 | 6 | 2^576 + 5 |

Why do eleven tests cost only four calls? On the three-slot
example a call can expose one sequence of tests while finding
its code and another after finding it. With four calls on a
branch this allows 1 + 2 + 4 + 8 = 15 different letters. Three
calls allow only seven.

1. [Pack a sequence](order-five-j.pdf#page=301) by placing
   earlier tests in the branches used to read the code. Each
   test has a prescribed left child and continues on the right.
2. [Bound the reuse](order-five-j.pdf#page=302). During the
   right turns record which addresses the earlier blocks
   are reading. Two visits with the same position and address
   vector have the same first letter. The proof compares the
   actual histories to account for different slot labels.
3. [Delay each new test](order-five-j.pdf#page=304) until
   after the last group. One request keeps the value from
   its last call alive. The [switch comparison](order-five-j.pdf#page=304)
   forces each chosen field to occur before that value returns.
4. The [17-call example](order-five-j.pdf#page=306) shows
   how a position can serve two different letters.
   The [list checks](order-five-j.pdf#page=307) include all
   42,648 rows at six names after opening the encoding.

The [program](both_series.py) also checks typed equations and
compares two evaluations of the first letters. This proves
no upper bound of that size for arbitrary lists.

## Choosing the order after binding

In [this family](order-five-j.pdf#page=307), the minimum is
**6,853** at three slots and **more than 2^578** at four.
These are lower bounds on the unrestricted maximum. The proof
gives the exact maximum over the permitted orders in (OR2).

For example, one exit in the three-name construction must now
serve both orders of the other two names A and B. One order
needs the sequence `BBB A BBB A BBB A BBB`. Interchanging A
and B gives the other. The [common test](order-five-j.pdf#page=311)
comes before the choice, so all these calls must already be
available in a single sequence. Together they need at least
twelve As and twelve Bs. Four copies of `BBB AAA` contain both.
This raises the minimum for that list from 66 to 75.

The [word lemma](order-five-j.pdf#page=308) gives the worst
length over any number of pair orders. The
[order requests](order-five-j.pdf#page=310) let the second field of
a pair select the order after its first field has been used.
The [matching construction](order-five-j.pdf#page=312) embeds
each required sequence in a shortest common one and ignores
the unused positions on each branch.

| Names at three slots | Requests | Exact minimum | Reversed orders rejected |
| ---: | ---: | ---: | ---: |
| 1 | 13 | 4 | 2 |
| 2 | 89 | 17 | 24 |
| 3 | 538 | 75 | 189 |
| 4 | 2,864 | 330 | 1,213 |
| 5 | 16,660 | 1,522 | 7,995 |
| 6 | 78,072 | 6,853 | 41,273 |

The [program](both_orders.py) checks the source of the answer
on all these rows after decoding. It checks the combined
typed equations through three names. Forcing both choices to
take the same order fails there. For s names, (OR6) gives
[the growth rate](order-five-j.pdf#page=314) as
4^s times (¾ log base 4 of s plus a bounded term).

## Choosing the order partway through

The [cut theorem](order-five-j.pdf#page=314) gives an exact
maximum over the choices in (IC2). It is **8,806** for the six
names at three slots. With all 288 names at four slots it lies
strictly between **207 · 2^576** and **208 · 2^576**. These give
lower bounds on the unrestricted maxima. For s names the
leading term in (IC3) is ¾ · s · 4^s.

For a [74-call example](order-five-j.pdf#page=320), take one exit.
Read two symbols of one name. If both go left, use the other
field of the first test to choose the order of the two remaining
names. That branch costs 25 calls. Each other branch costs 16.
One more call supplies the lower boundary. Thus we need
25 + 3 · 16 + 1 = 74.

The [prefix witnesses](order-five-j.pdf#page=315) force the two
first tests before any choices. The [interval proof](order-five-j.pdf#page=318)
shows why the four costs add even with different stopping
points. The [selector schedule](order-five-j.pdf#page=318) keeps
all the choices available at once. It leaves the last selected
mate free to return the required variable.

| Names at three slots | Requests | Exact minimum | Reversed orders rejected |
| ---: | ---: | ---: | ---: |
| 1 | 13 | 4 | 2 |
| 2 | 74 | 17 | 24 |
| 3 | 433 | 75 | 189 |
| 4 | 2,511 | 348 | 1,309 |
| 5 | 16,313 | 1,738 | 9,563 |
| 6 | 100,710 | 8,806 | 63,513 |

The [cut checks](both_cut_orders.py) cover the table after decoding.
They also check the 74-call example as one typed equation.
Changing which continuation a choice selects, or using the
same one twice, fails. For four slots we evaluate the recurrence
only.

## Counting all inputs with three slots

The [short representative lemma](order-five-j.pdf#page=321)
works at any arity. An input may save, duplicate and call back.
To preserve its behaviour it need use its callback at most
2(2^m − 1) times on a path. This gives 14 at three slots.
The bound counts calls **in an input**. We still need a sharp
bound for calls **in the answer**.

A [reading](order-five-j.pdf#page=323) fixes the first slot and
leaves two independently chosen subtrees. For a fixed choice
of the literal initial fields, the readings can be realized
independently. At three slots each subtree has two slots left.
The [two-field argument](order-five-j.pdf#page=330) checks which
choices remain independent under a guard and after a saved return.
Two paths can need different answers even when they end at the
same variable. A test of the actual first slot separates them.

The [three-slot counts](order-five-j.pdf#page=332) include all
before results together with the inside tests of each input.
The only free names in the supplies are the spare and the observer.

| Productive input classes | Two slots | Three slots |
| --- | ---: | ---: |
| All | 4,177 | 5636963795330108410669779130688315408131337 |
| Impossible on their own | 2,469 | 764037514587820570860510400611888806933001 |
| Possible on their own | 1,708 | 4872926280742287839809268730076426601198336 |

A solvable list can only use the last row. Some pairs within that
row are incompatible. The [table calculation](both_profiles.py)
checks the earlier two-slot result. The [three-slot sum](both_input_three.py)
groups tables with the same counts, so it avoids enumerating the
last column. The [typed tests](both_input_probes.py) include a
control where deleting a repeated call loses the guard's new variable.

## Which shifts can occur together?

A shift records how an input acts inside an observer, where the
only success is returning the fresh variable. Each shift can be
described by [which part of a probe it inspects next](order-five-j.pdf#page=333).
Call it total if it passes on every complete probe. A request
with a total shift cannot succeed. All other shifts can occur
**together** in one solvable list. Choosing different inputs
with the same shifts can spoil solvability.

| Maximum number of distinct shifts | One slot | Two slots | Three slots |
| --- | ---: | ---: | ---: |
| In a list solved by one call | 1 | 85 | 204303685314405120155313331429953 |
| In any solvable list | 1 | 145 | 1209963883550693063974656340827745 |

If no single probe separates a group, every common positive test
also works on the [common part](order-five-j.pdf#page=335) of the
shifts. This gives a [first pass bound](order-five-j.pdf#page=336)
quadratic in the number of possible shifts. At three slots it
bounds the exceptional operations by less than 3.68 · 10^41.
It leaves the lengths of the intervening intervals open.
The [inside questions](order-five-j.pdf#page=339) have a
direct test with at most min(q′ − 1, C_m) calls on q′ rows.
That count is sharp for tests made in sequence.

## When ordered inputs give a serial answer

Erase the observer from each input, putting the spare in its
place. Suppose the results form a chain under **all** tests,
including those that can still supply an observer in a callback.
The [order theorem](order-five-j.pdf#page=340) then lets us use
one probe at a time. Each step finishes an initial group and
passes the other rows to the same continuation. For at most q
rows the exact worst minimum in this serial syntax is min(q, C_m).
At three slots this gives **69** with no restriction on the
guards or saved arguments, subject to that order assumption.

At two slots it suffices to order the shifts. In fact, common
ordinary first directions in each column and a chain of rank pairs
are enough. The [two-slot theorem](order-five-j.pdf#page=345)
and its [strict extension](order-five-j.pdf#page=346) give serial
cost min(q, 6) and interleaved costs 0, 1, 2, 3, 3 and 4 for at
most 0, 1, 2, 3, 4 and at least 5 rows. See the [review](ordered_review.md)
for the reduction from an arbitrary successful body, the two uses
of (F5) and the contextual holes in the lower-bound search.

At three slots, ordering the shifts alone does not suffice.
[Three ordered shifts](order-five-j.pdf#page=343) need precisely
two interleaved calls and have no serial answer at any depth.
The [row count is minimal](order-five-j.pdf#page=344).
This separates the two order assumptions. The sharp general
bound with interleaving remains open from three slots on.

## Verification

Run from this directory with Python 3.9 or later, without `-O`.

```sh
python3 -B both_five.py
python3 -B both_saved.py
python3 -B both_six.py --audit
python3 -B both_projection.py
python3 -B both_chains.py
python3 -B both_stages.py
python3 -B both_extension.py
python3 -B both_directions.py
python3 -B both_covers.py
python3 -B both_fixed.py
python3 -B both_merge.py
python3 -B both_fresh.py
python3 -B both_cross.py
python3 -B both_id.py
python3 -B both_dd.py
python3 -B both_seven.py
python3 -B both_young.py
python3 -B both_common.py
python3 -B both_old.py
python3 -B both_mixed.py
python3 -B both_ordered.py
python3 -B both_landmarks.py
python3 -B both_tag_seven.py
python3 -B both_strict.py
python3 -B both_grouped.py
python3 -B both_delete.py
python3 -B both_routing.py
python3 -B both_exit.py
python3 -B both_gates.py
python3 -B both_sharing.py
python3 -B both_five_exit.py
python3 -B both_inclusive.py
python3 -B both_departures.py
python3 -B both_second_arm.py
python3 -B both_serial.py
python3 -B both_oriented.py
python3 -B both_antichain.py
python3 -B both_vectors.py
python3 -B both_codes.py
python3 -B both_capacity.py
python3 -B both_three_codes.py
python3 -B both_series.py
python3 -B both_orders.py
python3 -B both_cut_orders.py
python3 -B both_profiles.py
python3 -B both_input_three.py
python3 -B both_input_probes.py
python3 -B both_shift_counts.py
python3 -B both_shift_serial.py
python3 -B both_monotone.py
python3 -B both_ordered_extra.py
python3 -B both_guard_order.py
```

[Checks at e1ccfe6](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/e1ccfe6bc5f0b2ae2bb7ab71939e7aebdbb63bfa) use the existing term constructors, type checker,
normalizer and [open-hole test](prefix_four.py). The plain
decision-table check uses a separate restart interpreter.

| Check | Result |
| --- | --- |
| [Fresh second slot](both_fresh.py) | 399,062 typed hits. All 7,904 pairs with the S factor, 100,539 direction pairs and 75,088 triples are compatible. Three joined examples give 3,514 further typed hits. |
| [One leading direction](both_cross.py) | 673,067 typed hits on 1,254 factors, including 5,526 double tests. The sets cover the 694 single-test classes. All 227,552 pairs agree at common heads and are pruned. Combined examples give 14,785 additional typed hits. Omitting the old selector loses the predicted row. |
| [Both second blocks older](both_old.py) | 10,692,780 required tree and row pairs on 22,014 trees. 37,831 typed hits on 2,482 smaller trees. Four full examples give 4,666 hits. |
| [One older and one younger](both_mixed.py) | 152,011,560 required pairs on 293,538 trees. 115,386 typed hits on 8,352 smaller trees. 41 full examples give 51,969 hits. One predicted miss and one hit at the neighboring A. |
| [Shared choices](both_distinct.py) and [certificate check](both_certificate.py) | The two previous checks use these files for admissible indices, construction, position checks, typing and normalization. |
| [Shared older second block](both_common.py) | 156,142 direct hits, 503,347 marked hits and 5,008 joins. The 5,280 interchange comparisons agree with (O3). |
| [Both second blocks younger](both_young.py) | 361,136 first-column hits. 1,632,552 and 108,984 hits in the other column. All 1,048 joins are pruned. Five full trees give 6,134 further hits. |
| [Seven with literal fields](both_seven.py) | 15 typed hits. One equation with 15 occurrences passes for closed and open answers. Two negative controls fail. The 15 single deletions give 210 typed hits at depth six. |
| [Two fresh slots](both_dd.py) | 3,073 pairs of adjacent parts. 904,976 constant tests and 344,256 projection tests by typed normalization. 8,205 comparisons with groups of opposite parts. 1,458 profile checks. 12,457 direct hits on nine whole examples. Five earlier-slot hits and one predicted loss. |
| [Mate on either arm](both_id.py) | 366,626 typed hits on 726 parts. All 7,280 assemblies agree on common heads and are pruned. The first assembly of each case gives 11,454 further hits in total. The union before double tests covers 1,516 rows. |
| [Joining two arms](both_merge.py) | 227,488 left and 105,396 right typed hits on the separate parts. All 15,808 pairs agree on common heads and have no repeated slot on a path. |
| [One fixed direction](both_fixed.py) | 208 trees times 700 typed tests. Exactly 113,744 hits among 145,600 cases. All membership predictions agree with direct normalization. |
| [K5, K6 and Q3](both_covers.py) | 49 deletion tests. Seven and nine requests pass with open and closed equation witnesses. The three cover trees pass exactly the advertised tests in 12,531 typed comparisons. |
| [Ordered groups](both_ordered.py) | Lengths 6, 10, 14 and 50. Every guard source checked. On 254 altered trees and rows, the scan agrees with typed evaluation. Nine incomplete tags survive a change and nine reset. |
| [Skipping after a mismatch](both_tag_seven.py) | 285 typed hits at 19 tags. Activating all blocks at the start loses rows 6 and 9 every time. |
| [Testing the last letter](both_strict.py) | 240 typed hits for all 16 tags from two to four slots. The six-call tree loses rows 6 and 9. All 151 requests and their guard sources pass on the combined examples at 15, 51 and 55 calls. The three equations accept closed and open witnesses and reject all seven controls. |
| [Left turns under a guard](both_exit.py) | 19 joint trees, four with an older second block. The two-slot checks give 16,686 hits. The three combined tests give 262. |
| [Deleting mismatches](both_delete.py) | 18 lists with 417 full tests and 227 tests after deletion. Singleton endings cost 9 and 49 in the full lists. |
| [Sharing the last seven](both_routing.py) | 19 choices with 5,433 typed hits on 347 classes. Eight combined examples give 411 hits with the three-slot and four-slot checks. Six group orders give 18 hits without the penalties and 11 with them. |
| [Earlier groups](both_grouped.py) | The four-call tree passes 1,123 classes and misses the other 3,054. All 2,246 additions at three slots and 110 at four slots pass the combined test. |
| [Shift counts](both_shift_counts.py) | All 289 two-slot shifts and 131,071 families after a fixed root. Checks the meet bound at two slots and evaluates it through four. |
| [Serial probes](both_shift_serial.py) | All suffixes of the two serial lower examples through three slots. |
| [Order and guards](both_guard_order.py) | 55,109 pairs at two slots. Three rows separating the orders at three slots, with all 16,430 inside callbacks. |
| [Input profiles](both_profiles.py) | All 4,177 two-slot classes and 36 weighted sums. |
| [Three-slot arithmetic](both_input_three.py) | Direct counts and a sum by word lengths for the same 123 field records, with and without dark hits. |
| [Input tests](both_input_probes.py) | Shared terminals, 27 flag patterns, repeated calls, guards in both fields and 45,360 tests behind a literal projection. |
| [Choosing the order at a cut](both_cut_orders.py) | 100,710 decoded rows with 63,513 reversals at six names. One 544-row typed equation for a 74-call interval example. |
| [Choosing the order](both_orders.py) | 551 families of words. Through six names, the largest example has 78,072 decoded rows with 41,273 reversals. Combined equations through three names. |
| [Delayed switches](both_series.py) | 42,648 rows on six decoded names. Four combined equations, 1,800 interleavings, ten counts and the open sequence of 575 tests. |
| [Three exits after packing](both_three_codes.py) | 42,626 decoded rows with 22,192 reversed orders at 4,095 calls. Direct terms, observer sources and three combined equations through 63 calls. |
| [Packing capacity](both_capacity.py) | All feasible arity multisets through three slots, with all full probes through four slots and a mixed example at four. |
| [Codes on other branches](both_codes.py) | 6 + 288 open recoveries and 36 repeated-call examples. Three combined equations and all 21,500 sources with 11,264 reversed orders at 2,048 calls. |
| [Label families](both_antichain.py) | Four lists with 4, 9, 18 and 34 labels. All closed and open equations pass. Moving all allocations inside, moving each of 34 selected single allocations inside, and swapping two labels give exactly the expected failures. |
| [Vector families](both_vectors.py) | Six lists with 1 to 6 bits, up to 66 calls. Four negative controls on each. All six closed and open equations pass, with the three altered solutions and spare rejected in the equation test. |
| [Directions](both_oriented.py) | Eight rows, 32 isolated responses, 48 pin tests, the four-call tree and an equation with one unknown used eight times. The three-block search fails in 123 invocations. All eight single deletions pass in three. A separate path test covers 2,144 event paths and 48,858 successful comparisons. |
| [Probe histories](both_serial.py) | 2, 54 and 16,836 typed probes through three slots. At two slots the 16 data lists give 64 hits and 64 reversed misses. At three slots another 552 checks on eight vectors. Three guards pass together but all eight first probes lose. Equal first readings give different responses under a guard. |
| [Freeing the exit](both_gates.py) | 29 choices opposite S with 7,882 hits and 246 opposite I with 142,072 hits. Another 1,462 bare or immediate tests. The 9,754 applicable sets of starting and arriving rows fit whole in the new choices, with the oldest root preserved when required. Six DD samples retain 3,331 hits. Swapping the two new tests loses two controls. |
| [Reusing a completed block](both_sharing.py) | The remaining 144 placements in the later C case give 98,464 typed hits, plus 141 bare tests. |
| [Switches on a second arm](both_second_arm.py) | 16 core hits and one literal control. At three slots 95 and 465 requests with written sources and two equations, each accepting open and closed answers and rejecting three controls. At four slots 465 head reductions and 29 selected guard sources at 262 calls. |
| [Three exits](both_departures.py) | 90, 456 and 460 three-slot requests with written guard sources and three combined equations. All accept closed and open answers and reject two controls. The 460-request four-slot test checks individual head reductions. Another 43 written sources at 261 calls and 325 individual reversals. The single wrong pass loses its request. |
| [Increasing lists](both_inclusive.py) | 652 typed requests with written guard sources. Individual reversals fail on all 220 selected controls. The four combined equations accept both open and closed answers and reject both controls. At 8,227 calls only the order of indices was checked. |
| [Five blocks](both_five_exit.py) | Nine core tests, 120 orders, 271 tagged tests with their sources. Closed and open equations pass at 17 and 65 calls. Four negative equation controls fail as required. The 61-call tree loses the four extra return tests. Only combinatorial checks above four slots. |
| [Interleaving](both_landmarks.py) | Start and tag counts at 4–7 slots. At four slots all 72 typed tests and sources pass. One equation with 72 occurrences accepts closed and open witnesses. The swapped binders and free spare fail. |
| [Classification](both_chains.py) | All 4,177 representatives, their two open readings, productivity, literal data, 39 distinct codes and both singleton tests. Four-row example and negative control. |
| [Stages](both_stages.py) | 3,978 expansions on arm pairs, 2,040 residual actions, 2,208 child replacements and 1,184 first-order tests. The expansion strictly improves 104 tests. |
| [Largest extension](both_extension.py) | 1,356 successes. Failures in the six lines of (S6) number 240, 34, 18, 10, 8 and 42. The other 2,469 classes have no guard. |
| [Both first turns](both_directions.py) | 8,928 typed tests of eight sets per cell. The single-cell check visits 162 literal partial trees at length two. At length four the joint check visits 257,971 partial trees. The five-call solution works on the equation and both controls fail. |
| [B6](both_six.py) | Six-call witness and seven deletions at five. At lengths 0–5 the search visits 1, 3, 7, 30, 542 and 112,363 partial trees with no success. At five the independent replay makes 603,283 direct checks. |
| [Projection endings](both_projection.py) | 1,404 expansions on pairs of arms and 1,404 same-direction captures at both levels. The expansion strictly improves 72 of the before tests. The two broader substitutions each turn a hit into a miss on literal terms. |
| [B5](both_five.py) | Two five-call witnesses and seven four-call deletions. At lengths 0–4 the search visits 1, 5, 21, 120 and 3,263 partial trees with no success. |
| [B4](both_five.py) | Four-call witness and six three-call deletions. At lengths 0–3 the search visits 1, 5, 73 and 23,371 partial trees with no success. |
| [Equation transfer](prefix_equation.py) | Closed and open solutions of one equation for each list pass. The two negative controls per equation fail as expected. |
| [Ordinary words](both_five.py) | All 4,232 decision tables on 25 word pairs agree with the printed trees in the restart interpreter. Four sample tables also pass all 100 literal typed checks. |
| [Saving an argument](both_saved.py) | 880 literal normalizations. Both orders of the slots, either saved argument, four chain lengths and every binding depth in each chain. |

The large product at four slots uses the explicit head evaluator
in `both_landmarks.py` with a limit of 12 million steps per term.
The closed and open witnesses took 2,933,124 and 3,062,559 steps.
The two negative controls took 5,261,970 and 149. Each individual
row is also tested by normalization and a separate evaluator.
Exhausting a limit aborts the check.

For the new 55-call equation the two witnesses took 7,436,622 and
7,723,820 steps. Swapping the first two binders of the last group and
using the spare failed in 7,470,838 and 143 steps. Swapping the last
two delays lost on the fourth delayed row. The same swap reached the
12-million-step limit on the full product. Repeating that control
with a 20-million-step limit confirmed a miss in 13,603,012 steps.
The individual four-slot cases in `both_strict.py` use explicit
head reduction, a separate evaluator and a tagged head check with
a million-step limit for the source. Some exceed the ordinary 200,000
step quotation limit. The three-slot example checks quotation as well.

Every search expands one demanded hole. A permanent miss
rules out every completion. The depth bound follows from
pruning. The checks for (B4) and (B5) try all unused pairs
at the first demanded hole. For (B6) the search uses the
long forms of the rows to find a hole with few viable
choices. The `--audit` run checks every split with the
independent open-term normalizer. For each split a literal
row forces the chosen hole. For every excluded unused slot
another direct check establishes a permanent miss. If a
normalization limit is reached the script aborts.

Two independent AI readers checked the ordinary arguments
in separate passes. One examined the forced turns and
rebuilds in (B5), then the chain reconstruction and elimination
of b. The other checked the four-call compiler, repeated
letters and the lower-bound recurrence. The latter flagged
that p can be a constant hit inside. The text now includes
this case.

For (B6) the lower-bound reviewer first tested the altered
row 3. After correcting it, the review found no contrary
tree. The paper now states the precise reset invariant and
the check retains the altered row as a control. The upper-bound
review prompted explicit inductions on substitution into a
whole term and recursive elimination. On recheck the reader
confirmed that calls after instantiation are outside the
written cost. The saved-argument review led to an explicit
statement of the comparison under binders and a check of
the constant-hit case at each level. The two failed
substitutions were checked against the formulas and literal
terms.

Separate readings of the classification and of the seven-call
bound led to stronger statements about the local projection
and the inactive guard. The review of (S6) identified two
points that needed proof. The canonical tree applies a saved
argument before the later guard. An older unused mate needs
its own reset argument. Both points are now explicit. The
readers checked the maximal sets in (D5) and the restricted
four-block search. The text states exactly when a pending
call can return. It also distinguishes a recorded projection
from a still fresh unstarred field in the joint trace.

The separate checks of (K5), (K6) and (Q3) prompted explicit
comparisons after reset, including restoration of the third
first turn, the source of the final dash and the case of a
literal projection. Several changes may precede the first test
of the other reading. The proof replays the trace from the
last creation of that block.

Two independent readings checked the cases U and Z in (F5)
and the correspondence of the tests with the script. The
text now spells out why a change before reaching the leading
mate must be younger, how first turns are restored after a
reset and where the comparison of the two supplies applies
only at the inside level.

An independent reading of (M6) checked the placement rules
and the use of (F5). It asked for the exact role of the
filling argument. The paper now proves it on rigid normal
forms and separates it from the 332,884 typed reductions
of individual parts.

For (C6) one reviewer challenged the use of an ordinary
literal y. The proof now separates the symbolic expression,
its temporary test and its actual instance. It calculates
the literal field's companion under its two lambdas. The
recheck found no surviving objection to that step. The other
reviewer compared the cases and the code. This led to checks
on all directional joins and the union of the 694 classes.
The whole proof still uses (F5), the replay argument and the
filling lemma. A short argument with a rigid variable now
proves the double guard equivalent to both single tests
on the same answer.

Two readers checked the eight cases and the construction
in (I6)–(I9). This led to an explicit stopping rule for
saved returns. The construction review checked which
choices use earlier bounds, the changes of direction,
the old and young cases, and the example with two changes.
It relied on the earlier filling and double-guard proofs.

For (D6)–(D8) two separate readings checked selection
and construction. The selection review prompted an explicit
reset for a shared second index and the stopping points of
both saved-argument comparisons. The construction review
checked the reflection of indices, the profiles and the
finite choices. The nonliteral witness, substitution at
a fresh name and preservation by filling are mathematical
parts of the argument.

For (B7) the first readings asked whether two uses
could share a written binder after a reset. The repair
tracks the common address of the subtree L. On row 12
alone, its first y precedes a fresh x and its mate without
a reset. On row 6 every restart after the x change keeps
the same two root turns. The proof compares the retained
and freshly created pairs separately. The follow-up
readings accepted these local repairs. The check of the
trees also found that each deletion witness misses its
omitted row. These are scoped checks of the counting
argument and examples. They rely on the earlier prefix
and demand lemmas.

Two readers checked the exceptional comparisons (Y1)–(Y4).
The first challenge was whether an older block might already
have been tested. The direct comparison now starts at the first
demand of the whole uniform term. The proof treats the saved
left argument by substitution of a fresh name at each demand.
It separates an unchanged-direction call from a projection.
The second challenge concerned arrival indices. The ordinary
R test still uses its arrival index. At the exceptional visit
the weaker test replaces it. Both follow-up readings accepted
the respective repairs. A separate check of (O1)–(O3) prompted
the explicit induction through the earlier calls and the map
back to each original request. These reviews use the earlier
demand and filling lemmas. They cover the new steps only.

For (D9) two readers challenged the arbitrary-tree argument.
One checked that a temporary pair of constant misses need only
be compared with the leading row. The ordinary row is tested
with the same artificial pair, then reduced with open names
before restoring its real fields. A first version of the table
was easy to read in the wrong direction. The proof now gives
the six groups as explicit pairs. In particular `+lj` and
`@lj` belong to different groups. The reader found no remaining
blocker in the open replay and retained-turn comparison.
The final text cites the birth and support arguments and
separates the starting configuration from the later records.

The other reader checked the old-side split, the first final
demand, the direction of the transfers and the change of binder
order. The follow-up found no further excluded choice in the
trees or the certificate calculation after the expansion to
four reverse exits. The reader inspected the code at
[bb5157f](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/bb5157f1c48f7214cab20bce78ea3d89ca57ab10).
The separate clean replay covered (D6)–(D9), (B7), (Y4)
and (O1)–(O3) at that revision, as far as the corresponding
programs test them. In particular the reviews rely on the
previous demand, restoration and filling arguments.

The two reviews of the higher arity examples prompted an
explicit distinction between a written tag and the tag
expected by every binder on a fixed request. The proof now
tracks both possible prefixes until they part. It dates
every charged block separately, even for a repeated word,
and gives the interval and the strict binder inequalities
that prevent reuse. It checks the skip again after a reset.
The reviews concerned the argument. The scripts check
finite examples.

The new comparisons distinguish a mismatch before the first active
query from a later one. Only the former rules out a written index
on both arms. The proof records the full prefix in each copied
child. It counts every new installation separately when comparing
two runs, then counts written indices for the lower bound.

For the tag comparisons one reader checked the comparison of the
two visits under a pin, the binder order, and the cutoff
for the last delayed test. The changes distinguish the right-only
delay from the strict mismatch rule. They align new creations
after a reset using the first-demand proof. For (DEL) the proof
now contracts unused productive calls under arbitrary older
assignments. It compares all mismatched continuations with right
projections at both levels, also under saves. The filling argument
in (GE) applies to any finite number of slots and binders.

A separate reader checked the open substitution (R7), inheritance
of the common prefix in both children, the 4,177-class table and
the use of the penalties at each of the last two tags. In particular
the extra loss on the row for d is at rank m−1. Ordinary failure at
rank m alone gives no such ordering. Both reviews rely on the
existing two-slot proofs. The three-slot and four-slot checks on
deletion cover selected final lists. They do not prove the formula
for arbitrary lists or numbers of slots.

The review of (G8) prompted a separate argument for the marker
test. The existing final request forbids a full block on the
original path before the cutoff. This fact proves success on
the marker. Only then do we use the marker to forbid a second
position of a pair in the transformed two-slot tree. The
placements in (G9) also distinguish a root with a predecessor
from the oldest root and separate the assignments on each arm.

Independent readers asked for the order comparisons in (Q7)
and the scope of the calculation in (G11). In (Q7) the fifth
block is a literal projection on one row and a genuine guard
on another. The return through i uses a call even though the
direction stays left. After revision the reader found no
remaining objection to (Q7). The two further positions j and h
are on one written path. Neither comparison needs j > k.

The upper review led to an explicit substitution at the
intervening binders, a proof of (G11) for both levels and the
whole-set checks in `both_gates.py`. The updated review found
no blocker in the upper argument for grouped lists, including
the exceptional placement. The DD sample checks are controls.
The DD bound uses the argument on arbitrary arms.

A reader also asked how the optional tests follow ordinary
requests with different segment records. The initial-path lemma
tracks the recorded prefix of each installation separately.
A replay starts all younger records at the root. The optional
test now identifies each kind of instruction up to the
nonliteral call which loses the pin. The argument for the
declared maximum is ordinary mathematics with finite positive
checks. There is no Lean verification of these results.

The review of (U4)–(U6) asked about cross-label order before
the first guard, literal restoration and other possible returns.
Row 6 rules out later x positions from the root, even before
its guard. The proof compares positions up to the field where
directions part. It spells out the intermediate call that restores
a literal and the unique source of a fresh name. The reader
found no remaining objection to these comparisons.

A separate reader checked the last seven and the positive tree.
The last boundary request now compares row 14 all the way to its
return. The q at the last tag comes from (B7). It is younger
than i there. The q in a preceding group comes from (Q5) and
is older than i. The proof also gives the needed inequality
directly from the last boundary request. The reader found no
counterexample to the revised boundary argument or the positive
construction. These were targeted AI reviews of ordinary proofs.
The equation runs were checked separately.

The single-equation check now shares environment tails and
drops an argument only if the corresponding variable is absent
from both inputs as a reference. This avoids keeping discarded
arguments alive through the entire product. The reduction budget
aborts the check on exhaustion. No negative result is inferred
from hitting a limit. The earlier product implementation used
too much memory on the larger checks. With this change, all four
affected scripts passed from the version pinned above, including
the open and closed equations for 371 requests. The latter used
37,398,150 and 35,469,466 steps, respectively. Their reversed
and spare controls failed in 41,936,261 and 747 steps.

The first review of (V1)–(V12) asked how an opposite field
behaves under a guard. The two-slot calculation before (V3)
shows exactly what is substituted. When the first field
guards, its mate returns the pin. A plus at the opposite
field is used as a first instruction only in a different
block. The mixed-letter test in (V10) rejects a single wrong
turn. An objection to exit 2 assumed the initial right and
left instructions were still present after the first call.
The y mate of a first x with a dash is disabled. The requests
that get to the return there instead use the pin or the
installed right projection.

The lower-bound review led to explicit arguments for (V6)
after the child guard, the opposite-symbol case in (V7), the
fresh initial records in the last boundary test and the common
written path in (V12). The construction orders the optional
switches before choosing the last ones to share. Without that
ordering a repeated test of the penultimate y could meet the
last boundary guard.

In the first run for (W3), the additional negative control
exhausted a separate 20 million step budget. That result was
inconclusive. The checker now gives additional controls at least
the selected product budget. The old 67-call answer failed on
step 44,806,711 with a cap of 70 million. The 68-call positive
checks took 29,008,826 and 31,045,678 steps. The other caller
using additional controls was rerun.

The second-arm review checked the two paths and the four
distinct final indices, the replacement tree and the use of
its last three indices. The proof now gives the actual
substitution at the starred mate and distinguishes calls made
before the switch from those made afterwards. Before the
switch there is no pin yet on (W2). After it a real earlier
call would discard the pin. An earlier installed projection
can still pass. The three roles occupy disjoint written arms.
A restart may visit another arm, which is why the open
substitution argument is also needed. These were targeted
AI reviews of ordinary proofs.

Two targeted AI reviews checked the probe arguments. One
asked whether the unexpanded name incurs a call and whether
a split doubles the number of histories. The paper now
separates substitution in a witness from printing an answer.
Productivity makes the very first step a substitution. It
prints no call. A split keeps the same available names on
each path. No expansion at a removed name recurs on that path.

The other review challenged the count of distinct original
indices if local assignments choose different holes. This
would invalidate a test made *after* applying arbitrary
arguments. The proof uses the open head α(t, P) on fresh
hole variables alone. A local projection is absent from
that term. The assignment can change the answer in the
selected child, but cannot select another child at operation
2. At operation 3 a leading g of the open head rules out a
before continuation for every copy of the same index. The
paper now spells out both decreases and the comparison of
first-order slots across shifts. The second reader rechecked the revised
convention and found no remaining split or pruning counterexample.
That reader also asked about nested residuals, so the text
specifies simultaneous substitution under arbitrary callbacks. The counterexample to removing (RP6)
also points to the earlier change in solvability after
dropping the literal field.

Fresh checks of the probe script and the two-slot literal
classification at [7836081](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/783608131a9fd8016e9bfe8369cb5d7769a66731)
used Python 3.12.5. The latter again found 4,177 classes
with 1,708 individually solvable.

The first targeted AI review of (OD1)–(OD4) requested
more detail on the starred field of row 5 and the possible
continuations on rows 6 and 7. The proof now tabulates the
isolated responses, checks every relevant older-binder
test, and derives the forced inequalities directly from
(*) and (O). The choice of an arm uses only projections.
The [typed tests](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/df46cfa70c88c243c620e3ea8911416d765155aa/experiments/closed_children_overnight/j_five/both_oriented.py)
also check the new table and the nonempty inner words in (T).
They passed on a clean archive at df46cfa together with
the probe tests, using Python 3.12.5.

The same review checked the revised table and found no
counterexample. The script tests (T) at level zero. Its
shift misses by the argument for (O). A second AI review
requested the precise implication from a long inner word
to a prefix. The proof now compares the two callbacks at
both levels and applies the substitution lemma under
binders. It also explains why equal words give equal
isolated responses on the same row, and how the first
two choices work across the whole tree. These were
targeted mathematical reviews, with no Lean verification.

Clean archive replay at [46a7e4c](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/46a7e4cba4dd6daa22f06fe45f482a92e523c4cb)
with Python 3.12.5 covered both label and vector checks and
the earlier direction checks. The cost uses the long body
of the solution. A check of the equation alone would not
establish minimality. That part uses the argument that
several different binders must still be in scope at one
reader, after any restart. The restart test adapts the
[earlier graph construction](graph.md), which credits
Tsukada's ring argument.

Two targeted AI reviews asked how the binder count survives
a restart, how an open reader recovers its arguments, and
whether a use of the first argument of an allocation might
escape the count. The proof gives the equations for
recovery and tracks the exact earlier tuples retained in a
stored callback. It counts binders in the syntax with free
parameters. The bit tests rule out using an allocation slot
on this prefix. During evaluation a reader can still enter
the first argument of the allocation. The relation in (DC3)
now checks that entire term, including nested calls.
One reviewer rechecked these steps and found no counterexample.
The other asked for the actual inputs of the distinguished
callback and a distinction between the syntactic count and
later evaluation. Both are now given in the proof.

At [a6ea4a9](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/a6ea4a9c409a2c68d090f7613cb9feaff3ca4ec4) a clean archive run with Python 3.12.5
checked (BC4) on all 6 and 288 codes, and all 36 choices of the
two codes in the example with six occurrences. It checked the
actual terms and combined equations through 32 calls, then the
separate pairs with the written sources through 2,048 calls.
The full runs are in the table (BC8). The vector checks also
passed.

One targeted AI review of (BC3)–(BC5) asked whether bringing
a call across the opposite arm could create an occurrence of
its slot there. The padding callbacks ignore their fresh pair.
The proof now states explicitly why the source of each surviving
test is unchanged. The review found no counterexample to the
width count after a restart.

A second targeted AI review of (BC6)–(BC7) asked for the
index map, the empty alphabet, the role of the two guard
comparisons and the step from separate names to one
parameter. The revised proof treats the empty alphabet
directly and explains why both exits use the same test.
Each list node has a separate binder even if two of them
use the same name. The coding step uses (BC4) at each
binder. The review found no counterexample.

At [ec6d60a](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/ec6d60a435befed15e1698e1f25e1e923e6122f6) the clean check
repeated the codes tests and ran the capacity checks on
1, 2, 12 and 576 full probes. At one through three slots
the 1, 3 and 49 feasible arity multisets gave 1, 4 and 295
open conversions. The four-slot mixed example has 54 names.
The program rejects over-budget inputs by the arithmetic
criterion. Necessity for all encodings uses the proof in (CP1).

A separate targeted AI review of (CP1) asked for both directions
of the list equivalence. The proof now gives the two substitutions
explicitly. It uses the decoders going into the packed context
and the encoder coming out of it.

At [0b5793a](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/0b5793a13592815313c451835ad3221d9540ff6b) the clean Python 3.12.5 run checked (TC1)
on separate names through 4,095 calls. At that size it
took 33,064,396 head steps over all positive rows, with
45,054 on the longest. The 22,192 indicated reversals
failed. At 63 calls the four combined equation controls
took 16,164,408, 16,324,399, 22,465,359 and 909 steps.
All finished within 35 million steps each. The order and
width bounds are ordinary mathematical arguments. There
was no Lean run for these changes.

An independent AI review checked (TC4)–(TC6), the match
with the written tree, the last empty alphabet and the count.
It asked for a sharper distinction between the preorder and
physical orders, an explicit mismatch action, and a convention
for the initial zero endpoint. The revision now states all
three. The count uses the order implication only where a
use below the later test is forced.

A second independent AI review challenged (TC3) under
restarts. The proof now specifies a surviving written use
of a slot, since a previously saved ground value would not
prove the order. Control 2, self and the root comparisons
can use literal first projections. The real calls proving
the order use no saved argument. On the starred parent at
exit 1 a demand for the opposite after the literal installs
a dash and loses. Neither review found a counterexample
under these conditions.

The clean Python 3.12.5 run at [31b7bd4](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/31b7bd43cb251375b4ba5e2c694d1cd9748c319b)
checked the short encoder, the open sequence conversion, the
examples for (SC3) and all the printed lists for (SC1) on
separate names. The combined equations at three slots used
4, 17 and 66 calls. At four slots the combined equation used
17 calls. Each positive answer passed in both closed and open
form. The omitted letter and spare controls failed. The budget
was 36 million head steps per combined check. At 66 calls
the slowest of the four took 12,751,117 steps.

On a separate check, evaluating every branch of an open term
exceeded the example normalizer's 200,000 steps. This was
inconclusive. For the rightmost path in (SC3), the revised
test uses direct head reduction on just that path. The limit
of 250,000 steps on the first attempt was also insufficient
at 576 letters. The completed run used two million as a cap.
It agreed with the independent scan on all ten displayed
sizes and 1,800 generated interleavings with seed 2317. The
full normal form also agreed on the two repeated-code tests.
These are checks of the argument. There was no Lean run.

Two independent AI reviews challenged (SC3) and the bridge
from Switch to Stop. The revision now compares the cursor,
partial codes and visited fields at equal steps from the
last reset. It spells out the induction after changing a
turn, including off-path records. A retained right projection
uses the current right subtree, so it cannot return to a
saved side branch. A review questioned treating `r-` as
a call. The definition and implementation both use `c[R,D]`
in first-field order. The projection is the installed field.
The reviewers checked the revised arguments and found no
counterhistory. I added their requested details on the next
unread address, the full spine and the actual right argument.

The clean Python 3.12.5 run at [3958da4](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/3958da468b9085e43f2e06dba5ba895182d35f96)
checked (OR1) on 551 small families, with independent minima
on 45 of them. A further 450 seeded families and 240 tests
of component embeddings passed. An early test with two
four-name orders caught an incorrect placement of the shared
letter in the program. It now inserts the unshared parts
of both words before that letter. All embeddings are checked.

For (OR2) the six-name run took 70,103,372 head steps on
the positive decoded rows. The longest took 49,150. At
three names the 538-row equation passed on closed and open
answers. It rejected the reversed order, spare and repeated
choice controls. The largest of those five runs took
18,751,163 steps, below the 36 million limit. No new Lean
result or independent kernel check is claimed.

An independent AI review challenged the common word in the
lower proof. Normalization uses the encoder once on free
names before inserting any request. At the one written
test, all earlier binders used in any of its branches are
free together. The revision now proves this for their union
and checks all six readings in (OR5). The reviewer checked
the repair and found no remaining counterhistory. A separate
AI review checked the word lemma, including overlap savings
and the gap after the fourth round. The text now removes
the empty and one-order cases explicitly before dividing
the remaining rounds into fours.

The clean Python 3.12.5 run at [ae2be88](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/ae2be88961b659efe6142dcafff540b62f6add08)
checked (IC1) against a direct recurrence on 546 inputs.
It checked the source of every decoded hit in the table for
(IC2) and reversed every comparison separately. The six-name
positive tests used 145,966,138 head steps, at most 47,102
in one run. Four fixed cut rules at four names gave 258,
285, 258 and 348. Two rules depend on earlier selections.

The 544-row typed equation for one interval passed with
closed and open answers at 74 calls. It failed with the two
continuations exchanged, with either one repeated and with
the spare. All six runs finished within 20,624,237 steps,
below the 36 million limit. No Lean claim is made here.

An independent AI review asked how the choices coexist,
whether they remove a later return and how a parent guard
inside the prefix survives the restart. The scheduling
argument now gives the actual order and proves that all
the projections are present together. The reviewer
rechecked the repair and found no remaining obstruction.
This is a local review of (IC1)–(IC5).

The clean Python 3.12.5 run at [1acc5b0](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/1acc5b0c0294c2c5af57b44c3a2cbea0bcbe9175)
compared 117 observations per reading at two slots, checked 36
weighted and unweighted totals and summed 123 choices for each
field in two ways. Both sums use the mathematical classification.
No search over all three-slot terms was run.

The typed checks used the existing normalizer on all 27
literal patterns, including 5,346 tests with saved arguments.
The shared terminal gave 8,672 ordinary tests and 128 guard
observations. The checks with one or two fields starting with
the second callback gave 16,048 and 8,640 comparisons. Moving
a test past a literal passed 45,360 cases. All 234 deletions
of a repeated constant pass preserved the outcome. Using
the earlier callback's fresh variable instead lost 16 hits.

Two independent AI reviews of parts of (IP1)–(IP13) asked for
explicit proofs of the weight calculation, repeated calls under
guards, and the independence of the two fields. The revised
proof separates constant passes from projections and checks
substitution in each of the four pairs of slot roots.
A follow-up review asked for an explicit induction on all
long-form heads in an active field. It now appears in (IP8).
The claims are ordinary mathematics. No Lean check of this count.

The clean Python 3.12.5 run at [e1ccfe6](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/e1ccfe6bc5f0b2ae2bb7ab71939e7aebdbb63bfa)
checked all 4,177 two-slot inputs. The 2,469 dark tables at
both levels yielded 289 distinct shifts. The intersection test
agreed on all 131,071 nonempty families at one fixed root.
The guard tests covered 20,733 passing combinations and 479,797
extensions of the quiet assignments. At three slots the typed
checks used all 244 probes on each of 70 inside and 69 before rows.
For the counterexample, 444 and 740 of the 16,430 inside tests
witnessed the two strict increases. Only 37 of 244 first probes
kept all rows alive and every one returned the same leaf across
the three rows. The two interleaved calls passed. These checks
support ordinary proofs. No Lean check of these results.

Two independent AI readers examined parts of (MS) and (OC).
In response the proof now tracks projections at copied slots
by address, checks the earlier entries of every continuing row
and explains why reaching a slot in the erased tree lifts to a
path before a guard. A separate replay of the packed example
confirmed the three pairwise solutions and the failure of every
first serial step on the full list.

Review did not cover the full paper. There is no new Lean proof, kernel
replay or Nanoda audit here.

**Beyond this family.** The grouped upper proof isolates one active
tag per request except for delay controls. Extending it to
arbitrary lists would require an argument covering interacting
tags, changes of direction and saved arguments. The subset lower
bound rules out any fixed multiple of m! as an upper bound.
