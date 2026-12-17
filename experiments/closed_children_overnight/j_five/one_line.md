# Keeping the order at one split

**Draft finite calculation for the [order-five investigation](argument.md).**
In [the previous calculation](link_deadlines.md) a test can
call one link to see which way to go. Now allow a whole
word of calls. One link in it can provide a place for a
test that must run before a choice at a later link in
**the same word**. One number for the position of the test
loses this distinction.

This note proves a decision for the finite data in section 1.
The [application to matching](linked_trees.md) supplies those
data. The proof keeps only **one** ordered word of places,
although different arguments may need unrelated orders.
It uses no comparison of tuples of words sharing unboundedly
many names. This is ordinary mathematics for review with
[bounded checks](one_line.py).

### Idea

A position at which the two before inputs must choose
different answers needs a split. On its A arm, after the
split, any sequence of tests can be put directly in the
argument. First authorize even **optional** splits wherever
a genuinely different choice is already being read.
The remaining common positions use no such choice.

Prove ability to make each required split separately,
assuming access to the A arms of the other splits. This
assumption concerns places to **write tests**. It gives
no new selectors. The proofs can be put together by giving
each its own blocks. At a common position we may still
need a test that would fail on B. A finite preparatory
calculation gives it a place in an argument used on A alone.
The main issue is that the same argument may be used at
several common positions. Make private copies for the first
read at each of them. The remaining reads must be harmless.
Sections 5 and 6 prove this for the entire calculation.

## 1. Finite input and exact problem

Let J be a finite set of positions. Call a set of positions
**free** according to a given downward closed family.
Allow the family to be empty. Use three forms of site.

| Form | What is written, in order |
|---|---|
| Plain | An arbitrary word of tests |
| Kept | A common word of tests |
| Split | A common word, a selector, then an arbitrary word |

The positions are the initial sites. Choose a plan from
a finite list specifying a form at each. Require the
following closure of this list. One can change any kept
position to a split. In doing so one may have to make
some other sites plain. The remaining forms are unchanged.
In the application these other sites are descendants in
one tree.

There is a finite list of block types. A block has slots s.
Tests are occurrences of slots, qualified by the particular
block. Each slot has one of three kinds.

* A **neutral** projects on both sides in the same direction.
* A **choice** projects on both sides in different directions.
* An **A test** need only work on A.

Only the first two may occur in a common word. A choice
there can transmit on both sides by using the continuation
on both of its used arms. An arbitrary word accepts all
three kinds. A selector is a choice, or is empty when
the readers of the site form a free set. One can always
use a choice even in the free case. Substituting a choice
for an empty selector is not required.

Each block type also gives a finite set of sites, called
links here. They may be nodes of a larger argument.
Each s has an ordered list ρ(s) of link sites of its
own block. Repetitions are allowed. The block has a
finite test on the lists Lⱼ of distinct slots read at
the positions j. This test can compare **all** the lists
in any computable way. It can reject or offer a finite
list of plans on the links. There is no closure condition
on these plans. A link never read at any position can
be left out. Requirements on the B side alone have to
be checked in the block test.

### A finite witness

Choose a finite sequence of blocks, numbered in order
of processing. In the term this runs from **inner to
outer**. At an initial position write words and selectors
using any blocks. In the links of block i use slots of
blocks **strictly later** than i. The writing at a site
is the same for all its readers.

Start one word at each j. Process block i as follows.

1. At j let Lⱼ list the first occurrences of slots of
   i in its word, in order and ignoring other blocks.
   Require the block test on all Lⱼ and the chosen
   plan from that test.
2. For each slot s write `U(s) = {j | s in Lⱼ}`.
   The readers of a link e of this block are
   `R(e) = ⋃ {U(s) | e in ρ(s)}`. At an initial site
   j the readers are {j}. These sets determine whether
   a selector may be empty.
3. Replace every occurrence of s of this block by the
   concatenated writings at its sites in ρ(s) order.
   Carry other blocks through unchanged.

All tests mentioned in a common word must have the
indicated kind. The question is whether there is any
finite witness. A yes should produce one.

**Two facts.** The same test repeated on a line can
be kept just once at its first occurrence. Its later
expansions insert precisely the same words, whose
first copies will still precede them. For the same
reason only the first insertion of each link on a line
matters. And a test written at a site with readers R
necessarily has `R ⊆ U(s)` for its own block. Even
if a particular occurrence is thinned, a first use
on each such line remains.

**Theorem.** This finite witness question is decidable.

## 2. Preparing the positions

In any witness we can assume that a kept position k
has non-free {k} and no choice ever appears in its
Lₖ, at any block. Indeed, if {k} is free add an empty
split after the common word. Otherwise, if the first
lists ever contain a choice x there, add x at the
end as the selector, keeping the common word.
When x is processed it has already occurred in the
expansion of the original word. This holds because
before its block only earlier blocks could have
inserted it. On expanding x the extra insertion is
also redundant. Any other initial positions required
to become plain can keep their **entire** writing
as arbitrary words, including any former selector.
Iterate, strictly decreasing the number kept.

Guess such a plan. Let K be its kept positions.
Call every other position open. An open position
has an arbitrary part, after the split if there is
one. The following finite rules govern all blocks.
Choose Lⱼ at all positions, giving U(s), the block
test and the link plan, with its sets R(e).

* No choice has any k in K in U(s).
* No split link meets K in its readers. Indeed any
  such link would either use a choice on k or make
  {k} free. Thus a link read there is plain or kept.
* For an A test s required on k in K the available
  family G of sets must contain some R with

```text
k in R     and     R ⊆ U(s).                                    (1)
```

The last rule provides a place to write the test.
A common word at k cannot use it. The written
occurrence must therefore be in some link of a
strictly earlier block. Its readers contain k and
the link must be plain. Rule (1) holds if G collects
the reader sets of all such earlier plain links.

Call a split with non-free readers R a **request R**.
One slot x of a later block must be a choice with
`R ⊆ U(x)`. For a split at an initial position use
a block later than the start. The word order will
impose a further condition at one position at a time.

## 3. Preparing the common positions

First run a finite graph without any order requirements.
A state consists of G as above and a set D of outstanding
requests. Both are families of subsets of J. Start both
empty. There are **no initial requests in this graph**.
We are preparing tests for the common positions.

On a step take any block satisfying section 2 with the
current G. Pay any subset of D using choices of this
block with the required inclusions. Remove these requests
and then add those of all new links. Adjoin to G the
reader sets of its plain links meeting K. Keep equal
sets only once. Payment happens before addition, so
a block never pays for a request of its own.

Retain as possible G every reachable state with D empty.
A finite path giving any such G can be saved. For every
R in G fix an occurrence of a plain link which supplied
it. At each step save the earlier suppliers in (1).
Also save an actual payment for each link request,
assigning a single payment to all requests grouped
together. A repeated request need not be paid at the
same step if the earlier one was already paid.

An actual witness gives one of these G's, by taking
its blocks in order. For every request the selector
gives a later payment. For example one can pay at
the first already appointed payment of any outstanding
request with the same set. That payment covers all
of them. This grouping does not change the L lists
used as input to the graph.

All later calculations use one such **fixed** G.
No increased family is needed. In the necessity
direction we can take the final G of the whole
witness. In the construction we use a separate
copy of the preparatory calculation.

## 4. Checking one split

For each non-free split of the initial plan make
a separate calculation with this G. Denote its
position by j. Only on **this** line, and only in
the common part through its selector, keep an
ordered record. Call it the front of j. All of
each open line outside the front being considered
is treated as available for direct arbitrary tests.
The other initial selectors are the responsibility
of the other calculations.

The record is a word over a finite alphabet, with
an additional set D of ordinary requests. Its symbols
are as follows.

* `N(R)` is a gap for inserting a common word,
  with readers R including j.
* `A(R)` is a gap for inserting an arbitrary word,
  with the same convention.
* `Q(R)` records a request R at its place on this
  line. Keep only the earliest outstanding Q of
  each R, with a record of the grouping when
  printing the witness.

A gap is a place for a whole word and may always
be split into more adjacent gaps of the same kind.
Start at `N({j}) Q({j})`, with D empty. Finish
when both the Q's and D are empty.

### A step

Take a block and lists as in section 2 with the
fixed G. Carry out the following finite choices.

1. Place a prefix of Lⱼ into gaps in line order.
   Several successive slots can go in one gap.
   A placement of s in a gap with readers R requires
   `R ⊆ U(s)`. In N require a neutral or choice.
   Leave any unused suffix for the arbitrary part
   of j. In particular at most the number of slots
   of this block need be placed.
2. Pay any ordinary requests by the rule in section
   3. Pay any selection of Q's in the same way but
   require the paying choice to be placed in step 1
   **strictly before** that Q in the word. Remove
   the paid requests. One choice can pay several.
3. Keep the gaps between and on either side of the
   slots placed into them. Replace these slots in
   order, reading ρ(s). At the first appearance of
   each link e in this step on the front insert the
   following list with R = R(e). Ignore subsequent
   appearances.

| Link plan | Insertion |
|---|---|
| Plain | `A(R)` |
| Kept | `N(R)` |
| Free split | `N(R) A(R)` |
| Non-free split | `N(R) Q(R) A(R)` |

4. For every link request without such a front
   insertion add R to D. Keep D as a set. Group
   outstanding Q's of the same R at the earliest
   one. Keep D separate from this grouping.

In step 3 the old gap pieces and the new links are
different places. If two distinct links are read on
one visit they give **ordered** lists, even if their
reader sets agree.

### Necessity

Follow a witness's expanded front, including the
positions where selectors are written. At the step
for a block use just the first occurrences of its
slots on this front. They are a prefix because the
arbitrary part of j follows it. When the first
copy of a slot is a selector, place its diagonal
test at the end of the associated common word,
just before the selector. This is allowed in
exactly the same common gap. At the selector
itself its second copy gives no new first uses.
If this slot already occurs earlier, use that
first occurrence instead.

For precision, a gap in this simulation represents
the remaining writing in one common or arbitrary
part of the original witness. Around a slot taken
from the gap split its remaining writing at that
occurrence. A later unselected occurrence of the
same slot can be removed, including its expansion,
since the first one gives it all. Likewise keep
only the first copy of each inserted link on this
line. At an empty global selector there is no word
to simulate. At a free split with a written choice
include that choice at the end of its common word.
When a Q is grouped or paid ahead of its original
time, the two adjacent gaps still exist, with the
same remaining words. The old selector occurrence
can still be simulated as a common test at its
own time. Thus removing a Q does not erase any
first use. Every test written at a gap satisfies
the required inclusion by section 1.

For a group of Q's with the same R, the original
selector of the earliest member pays before this
whole group. If a new earlier member joins the
group one may use its selector instead. More
explicitly, at each step pay every group whose
currently earliest member is due in that block.
The earliest member always has an original
payment still to come until it is paid. This
gives a path to success. Ordinary requests require
only the set condition.

### Decision on the word

For fixed D and an identical sequence of Q symbols,
compare records by subsequence on the gaps between
successive Q's, including the two ends. Every infinite
sequence has an increasing pair. Indeed there are
finitely many D and Q sequences, since at most one
Q of each label is kept. For a fixed choice use the
finite-alphabet case of [Higman's lemma](https://doi.org/10.1112/plms/s3-2.1.326),
keeping the Q's. To recall the proof, a bad sequence could be
chosen word by word with length minimal among choices
leaving a bad continuation. No word is empty. Choose
an infinite subsequence with the same last letter.
Keep the words before its first member, then take
the chosen words without that last letter. Any
increasing pair would lift to the old sequence.
This contradicts minimality at that first member.

Steps preserve this comparison. Use the same
placements in the corresponding gaps. All extra
gaps survive. The order of old and newly inserted
Q's, hence also the grouping, stays the same.
Success is upward closed.

Compute the records leading to success backwards.
Start with the empty word at empty D. For a given
target basis word with g gaps and blocks with at
most h slots it suffices to try predecessor words
with at most `g + h` gaps. Indeed from any step
covering the target keep just the old gaps used
for its placements and any other old gaps needed
for an embedding of the target afterwards. Keep
all Q's. Deleting the other gaps changes none of
the payments, orders, insertions or groupings.
This proves the finite bound even when the same
gap receives several placements.

Adjoin the successful predecessors to the basis
and minimize by the comparison. Repeat until
unchanged. There cannot be infinitely many strict
increases in these upward closed sets. Choosing
a newly covered word at every strict increase
would give a sequence with no increasing pair.
This proves termination and the exact backward
test. On acceptance a finite path can also be
found by ordinary forward search, now known to
terminate on that start.

## 5. Supplying the kept positions

For sufficiency fix a successful preparation and a
successful path for each of the required initial
splits. Use **disjoint blocks** for these paths.
Call the latter blocks the main blocks. Order the
main paths one after another, preserving internal
orders. Put the preparatory blocks first in time.
This means that their links can use tests from
the main paths.

Here is how to obtain the prescribed Lₖ at every
k in K. We will use no test of any choice on
these lines. A main link with such a reader has
no payment. It can still contain tests put there
for a different line. We will arrange that on k
these are repetitions.

Use a separate rational interval at each k to
specify finite orders. At k schedule the main
lists Lₖ in **reverse block order**. Give every
required first read a distinct point in its
block's interval. This is only for printing.
For a preparatory block, including a copy as
described below, the list at each k can go
anywhere in its required local order. Start
with such distinct points for the original
preparatory blocks too.

A neutral test goes directly at k. For an A test
s required on k use (1) and a **private copy**
of the earlier preparatory block giving the
selected plain link e with readers R. Write s
in that link. Use one private copy per required
first read, even when we are serving the same
s at another k. A main block can use any of
the saved suppliers for G. A preparatory block
uses suppliers from strictly earlier stages of
its own preparation, as recorded in section 3.

On each k′ in K meeting R, the copy's Lₖ′ has
a first slot whose word ρ calls e. Choose the
point of that slot as follows.

* On the requested k put it at the exact point
  wanted for s.
* On every other such k′ put it after s's
  requested point. This point exists by (1).
  For a main test use space still in its own
  main interval, after its list.

Complete all of the copy's local lists in order.
Only one point per list was specified. On a line
without a specified point the list is arbitrary
in its order. Use fresh points except for the
required identifications. Recursively arrange
the tests of this copy by the same rules. This
is finite since preparatory stages strictly
decrease. Keep copies in their original stage,
in any order within it.

For every copy pay its link requests by the
**original** answering blocks of the preparation.
These payments concern only open lines and have
strictly later stages. Copies do not need further
copies of their payers. In preparatory links with
kept readers the only writing needed is the one
test just assigned to a designated plain link
of a copy. Original preparatory blocks have no
other job on these links.

To check this construction expand the preparation
in its stage order on each kept line. At a specified
point a chain of identifications ends at an actual
direct neutral test. Its expansions in stage order
put the next test at the same point until the desired
one appears. No other chain uses that point. For
each block the first triggering slot of a designated
link is the one scheduled above. Later calls of
the link give copies of the same insertion. The
extra placements of a test for other kept lines
are strictly later than its required first read.
Thus by induction each preparatory block sees its
prescribed first list on every kept line. After this
expansion the main tests are present in their assigned
intervals. No effect has been assumed for another
line. On open lines the extra appearances must still
be checked.

## 6. Combining all the writings

Install the chosen plans on all sites. For a free
split use the empty selector. Use the recorded
choices for the other selectors, including every
request represented by a grouped payment.

For each successful word calculation write its
placed tests at the gaps where they were placed.
Initially this uses the common part of its own
initial split. On inserting a link list each
new gap corresponds to the actual common or
arbitrary part of that link. It is inserted on
just the first visit in this calculation. Hence
there is no collision of instructions to fill a
part. Distinct calculations use disjoint blocks.
Within a gap one simply splits the word around
the tests written there. Removed Q's do not
remove these places.

At each open position write **every** block's
full L list for that position directly in its
arbitrary part, in reverse block order. Include
even the slots already placed in the front.
No prepended common tests are needed on a plain
position or at a free initial split. All unused
words are empty. The tests and selectors only
refer to blocks in scope. This follows from
processing events in time order, with payments
strictly later than their requests and placements
in newly created gaps possible only in subsequent
steps.

We check the first lists. A useful preliminary
observation is that **no new reader can appear**.
For each writing of s at a site, all the intended
readers of that site are in U(s). This holds
for direct lists, (1), all placements, all
payments including grouped ones, and all copies.
Starting at the initial sites and following
expansions shows that actual reader sets are
contained in the intended ones. In particular
a request paid only on open lines cannot introduce
a choice on a kept line.

**Kept lines.** Section 5 provided the main lists
in reverse order. An additional main test here
can come only from expanding a strictly earlier
block of a main path. That earlier block's whole
interval on this line follows the test's own
interval. Its first expansions, and hence any
additional appearances from them, cannot change
the first list. More explicitly at each main
step all occurrences of its slots are at or
after the start of its interval, with the exact
assigned first list there. Its inserted tests
belong to later blocks whose intervals have
already occurred further left. The assertion
follows by induction. This also explains the
order chosen for the main intervals.

**The front of an open line.** If it has a word
calculation, only blocks of that particular path
can appear in its front through the selector.
Main paths never use each other's blocks in
their links. On expanding, every paid selector
there is a repetition. The same choice has an
actual placement earlier in that front, by the
strict Q condition and the grouping at the
earliest marker. By the time a paying block is
processed the indicated placement has been
exposed, since its gap comes from an earlier
step. In detail, keep the extra selector in
the writing until its block is reached. All
previous steps replace just their own slots.
When the selector is reached it contributes
no first use, including in later expansions.
At each step first visits to the links therefore
appear exactly in the recorded order. Repeat
visits copy the same list and may be dropped.
This proves by induction the prescribed prefix
of every block list in this front.

**The arbitrary part of an open line.** In this
part all blocks give their direct lists in reverse
order. As on a kept line, any insertion from a
block in this part goes to a later block which
already has an earlier direct list. This includes
the side appearances from private copies for (1)
and all requests without a front location. Nothing
here moves back into the front. Its prefix followed
by the full list gives just the desired L up to
first occurrences. This proves every block test
and all reader promises simultaneously.

In particular the separate initial calculations
have not presumed an answer to one another's
selector requests. Each has supplied an actual
selector in a separate set of blocks. They used
only the ability to write additional tests on
the A arms, where the construction puts them.

The finite choice of plans, the preparatory
graph, the terminating searches and this printing
argument prove the theorem. With no non-free
initial split the empty set of main blocks
already suffices. No step assumes a positive
bound on the length of the original sequence.


## 7. Controls

Run `python3 -B one_line.py`. The [checker](one_line.py)
expands unthinned raw writings, including all repeated
selectors and copies, and compares with the intended
lists. One control requires a separate split on each
of two lines and uses the other line's arbitrary part
in each case. Another uses a plain link shared by k
kept positions. Each needs all k A tests but in
different cyclic orders. With k from two to four
the checker tries all 32 initial permutations and
their rotations. The private copies place the same
test on all these lines. For each line put its own
k copies first, in the requested order. An additional
five controls use a single later choice to pay for
the copies' requests on an open position.

For the word calculation the program implements
one tracked position and one possible request
label. It checks 6,840 instances of monotonicity
and 3,072 start states against one further inverse
step on 64 pairs of block types. It also checks
the two orders used by the [matching example](linked_trees.md).
A local regression limit raises an exception on an
overrun. It cannot give a negative answer. These
small controls do not implement the entire construction.

A remaining issue in applying this calculation elsewhere
is the closure in section 1. For example giving an
arbitrary part to a position assumes that other
positions can be served without changing the sequence
of *positions themselves*. With a B-only test and
different possible stopping points on the inside
inputs this needs a separate argument.
