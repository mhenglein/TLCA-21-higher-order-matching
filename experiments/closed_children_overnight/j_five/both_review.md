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
The exact maximum remains open here from three slots on.

For any m ≥ 2, [the new examples](#lower-bounds-at-every-arity)
give a lower bound of **2 · m! + 2** plus the sum of m! / j!
for odd j with 3 ≤ j < m.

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
[same call minima in pure equations](order-five-j.pdf#page=212)
follow by §23.4 with one unknown of order five used many times.

## Lower bounds at every arity

For m ≥ 2 take Y with m binary slots. We still count its
written uses on a branch. Put

```text
D(m) = sum of m! / j! over odd j with 3 ≤ j < m.
```

There are lists with **minimum 2 · m! + 2 + D(m)**. For two
through six slots the numbers are **6, 14, 54, 262, 1,568**.
The ratio of this lower bound to m! tends to 1 + sinh(1).
The proof has two steps.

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
```

[Checks at bb5157f](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/bb5157f1c48f7214cab20bce78ea3d89ca57ab10) use the existing term constructors, type checker,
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

Review did not cover the full paper. There is no new Lean proof, kernel
replay or Nanoda audit here.

**Next question.** Can the extra call in (B7) survive a third slot?
The earlier construction at three slots needs 14 calls. Its final
group uses six. Replacing it by a seven-call test must preserve the
lower proof even when the last group can access earlier records.
