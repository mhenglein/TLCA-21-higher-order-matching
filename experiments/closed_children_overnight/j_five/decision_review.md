# Theorem 22.3 in both directions

20 December 2026 · [Issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9) · [Draft PDF](order-five-j.pdf) · [LaTeX](order-five-j.tex)

**Question.** Does the finite test accept exactly when there is a
finite legal paid schedule? Use the [binding rule](order-five-j.pdf#page=36)
of Section 14. The [term reduction](word_review.md) and the
[later estimate](supply_review.md) are separate arguments.

**Result of this check.** The revised [Theorem 22.3](order-five-j.pdf#page=83)
gives a construction each way. I found a missing qualification in
the insertion argument. A boundary still needed as output must
be requested in both component calculations. The example below
refutes an inference from one request alone. Both uses in the
count allow the stronger request. The finite test also checks the
route from a mark to its binder, even after losing every reading.

This is a proposed ordinary proof. The readings and tests
do not establish an unrestricted decision procedure or verify
the explicit tower bound. The application is positive αβη matching
at `J = λg:(o → o) → o. g (λv:o. v)`, of order four over one atom
of order one. The unknowns have order at most five. One substitution
serves repeated and nested uses. The general order-five
undecidability result is due to Takeshi Tsukada.

## What the test decides

Fix a finite tree with whole-word joins, individual scans and
intervals of arbitrary finite length. Use the paper's finite
tables. A scan can insert a block of new names on the first
use of an index. The block can be nonempty at a stop. Ordinary
scans have no initial ordered emission. Only allowed suffixes
can be dropped. A protected word must retain its endpoint.
Section 13.3 singles out the required last stops before this
decision. The later token variant is unnecessary here.

A gap admits a common sequence of placements. A mark needs
one variable from a later scan, called its payer. On every
word still reading it, the same index must already have been
placed strictly earlier. At that slot, placements must cover
the mark's memberships and all earlier costs. A mark that has
lost every reading and charge still needs an eligible binder.

### From acceptance to a schedule

1. The [interval theorem](order-five-j.pdf#page=45) supplies
   all requested positions together. A diagram describes orders
   of first readings and which pieces have each reading. For a
   generated key used on all its readers, [one source](order-five-j.pdf#page=48)
   means the very same bare key. Two different keys covering all
   the readers do not meet that condition.
2. Take the [payment test](order-five-j.pdf#page=64) starting
   from the empty set. A node enters only when all its new marks
   have checked bounded payments or earlier proofs. A loop that
   just promises itself never enters. Unfold first proofs with
   fresh receivers. Each child keeps its parent's comparison.
   The other bare positions can be chosen fresh. There is no
   comparison between siblings.
3. Check the [witness route](order-five-j.pdf#page=64) for each
   birth. A bounded payer must receive it in its continuing child.
   A new call at the same exit comes after the node that created
   the debt. Two tests can have identical empty word and cost data
   and still differ on scope.
4. Make [one demand](order-five-j.pdf#page=65) for this entire
   finite forest. At an exit use only the parts then present in
   its continuing child. The saved track of genuine gaps witnesses
   that the restriction is nonempty. A part added after a join
   cannot supply an earlier payment inside just one child.
5. Insert the new passing calls in execution order, each parent
   before a child at the same exit. Reserve a part just **before**
   a new mark's block. If the mark survives, the spare survives.
   A common filling can move its first earlier within the same
   piece. The child's strict test is therefore sufficient.
   Restore paid uses as repetitions of the very same receiver's
   slot. This leaves the selected firsts and the endpoints intact.

### From a schedule to acceptance

1. Preserve one finite display of the continuation and earlier
   comparisons. For each called slot reserve parts **after**
   its placements and emissions. A stop drops its own right
   residual, so only a passing prefix can be repeated. The
   [right and left reservations](order-five-j.pdf#page=77)
   serve different directions of the proof.
2. In a family of copies take the union of reservations for
   each index. The first list is the longest surviving prefix.
   The member supplying a trigger already supplied that index
   first on its word. Its old mark preceded its right residual.
   A cut retaining that residual also retains an earlier mark.
   Whole-word copies preserve this comparison on each contributing
   piece. A further payment follows the actual original assignment,
   which is strictly later.
3. Count only the first payments. Fix a single occurrence of the
   birth interval and group by destination exit, type, permitted
   directions, birth charges and surviving piece per word. A
   representative may use different copies on different words.
   They must all represent one identity. The [new receiver](order-five-j.pdf#page=80)
   is above the entire birth interval. If calls 1, 2 and 3
   respectively create a mark, pay it and create another mark,
   call 2 cannot bind the last one. A fresh copy at the exit can.
4. Use [common fillings](order-five-j.pdf#page=58) by placing the
   same index at all separate constituents. Thinning keeps the
   first triggers and union witnesses. This lets the coverage
   proof start from a history with no intermediate identifications.
   Take the requested minima at exit. Retain [old tests](order-five-j.pdf#page=81)
   on the prescribed points and filter new labels on the entire
   enlarged demand. New colours of internal keys need not equal
   old ones.
5. Compute each interval's root budget after early clearance
   and **before** adding its own new label tracks. The
   [numerical recursion](order-five-j.pdf#page=75) decreases
   dimension or uses a bounded descent at fixed dimension.
   In the passing construction an all-reader gap child is a
   full output, so the graph has the paths used by its rank.
   Stops use the two lists and the [several centres](order-five-j.pdf#page=55)
   projections. At the root a finite forest gives admission by
   induction from its leaves. No interval length is guessed.

## A boundary that must stay in the request

In [Lemma 20.2](order-five-j.pdf#page=68) insert a calculation D
at a spare c of A. On an exterior reader D has priority. Suppose
the old exterior list is `cx`. One shared gap split into c then x
in an interval with no calls suffices. If D only needs to retain x, it
might give just `x`. Following that with A's `cx` gives `xcx`.
The firsts are `xc`. Including c in D gives `cxcx`, with firsts
`cx`. This is a failure of the weaker order inference. It is
not a counterexample to the decision.

When the two splits need both boundaries, request both in advance.
At a nested insertion use a fresh private spare and consume it.
It stays distinct from every requested output and from the next
spare. This adds no rows to the count. Expand a run before its
own initial clips. A single prefix cut cannot turn `abab` into
`aa`. On each ending reader only the leading run keeps an end
in the terminal region.

## One word in both constructions

The [worked trace](order-five-j.pdf#page=84) and its
[replay](decision_trace.py) start with the abstract list
`s g m` on one side of a join. The letters s and g are gaps.
The mark m needs one red slot. A historical inclusion gives
all three the left bit. Gap h from the other child has the
right bit. The join copies the word twice, then we can cut
`sgm|sgm` at any of its seven boundaries. These are test
tables. There is no claim that a particular matching input
produces them.

A direct schedule uses a red call a at g and h to pay m.
The first a on the whole word emits a fresh blue obligation n.
A blue call b pays n, using s and another part of h when
n is read. No slot pools its charges with a different call.

For the reverse construction keep both original calls in the
base, omitting their payments. Reserve the word `bBC` at s
and `aqA` at g. Use the same lists at both appearances.
The capital letters denote positions for three fresh calls.
The spare q will precede the new block at A. With the whole
word retained, the actual lists after each step are as follows.

| Call | Remaining pieces | Unpaid sites |
| --- | --- | --- |
| a | `bBCnqAm\|bBCqAm` | m, n |
| b | `BCnqAm\|BCqAm` | m, n |
| A pays m and creates N | `BCnqN\|BCq` | n, N |
| B pays n | `CqN\|Cq` | N |
| C pays N | `q\|q` | none |

The saved display after b gives two root tests. A is before
m, and B is before n. For the further edge, C is before q.
The first trigger emits once, even with two appearances.
At an empty cut the payer of m still needs its own g and h
placements. That is a in the direct schedule and A in the replay.
The base call a keeps its original placements in the replay.
The blue sites have no readings or charges now. They still
need receivers but require no placements. The program replays
both schedules at all seven cuts. Omitting one necessary
right witness fails in 41 tests.

## Review scope

Two Codex readers examined [the earlier text](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/cbacdc6a3457259ce147e9e4d9b3c2730d8ea316/experiments/closed_children_overnight/j_five/order-five-j.tex)
independently. They asked for the receiver and the route at each
payment, the construction of a single joint demand, the case
with no reading, endpoint preservation, and explicit hypotheses
for the graph descent and the source of a bare key. The revisions
address those points. A real receiver is fresh at each use of a
finite type. It never needs an unbounded serial number in that type.

The coverage reader checked the group count and reassignment on
[the intermediate revision](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/756e89ab41d23b54ac64d83c7d560bb9e61ac5c8). A piece is fixed by the bounded
tree. A new block within it is not a new piece. A type and direction
record alone cannot stand in for an operation. Retain the [whole
representative table](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/5e4b411f93d66c13ea94d64461f0645912d4b632/experiments/closed_children_overnight/j_five/order-five-j.tex#L7393-L7410) and the colour inherited
from the parent at each step, even when an eligible mark had a
different old payer.

The soundness reader asked for an explicit rule for an invisible
mark. The [finite witness](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/5e4b411f93d66c13ea94d64461f0645912d4b632/experiments/closed_children_overnight/j_five/order-five-j.tex#L5879-L5914) now checks its route before
any word test. The [auxiliary track](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/5e4b411f93d66c13ea94d64461f0645912d4b632/experiments/closed_children_overnight/j_five/order-five-j.tex#L5337-L5372) uses separate
parts from the beginning. No genuine witness needs to undo an
identification with the special name. The [root test](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/5e4b411f93d66c13ea94d64461f0645912d4b632/experiments/closed_children_overnight/j_five/order-five-j.tex#L7664-L7677)
requires all saved ordinary labels, even after their active copies
have been removed.

Both readers checked these last changes at
[`5e4b411`](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/5e4b411f93d66c13ea94d64461f0645912d4b632) and found no remaining
objection to those repairs with the route and table conditions above.
These were targeted AI reviews. A full independent mathematical
review remains open.

## Verification

**PASS.** Ran 31 selected programs sequentially from the clean
Git export [1c4e7ce](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/1c4e7cef017ffc7056d607a689ab71b49b4c0994)
on CPython 3.12.5. Use this directory with [the parent normalizer](../check.py).
The seven new programs are deterministic. Earlier sampled tests use
the seeds in their pinned files. Each process had a 24 second limit.

```sh
python3 -B - <<'PY'
import subprocess, sys
assert __debug__
names = """
decision_trees decision_parts decision_exits decision_insert decision_keys
decision_trace decision_scope
word_sites word_blocks word_roundtrip two_pass word_joins
diagram_readings restore offers centres end_calls
piece_filter payment_tracks reference_piece early_cut payment_roots
cut_copies cut_bound successive first_label_bound
physical_firsts phase_blocks supply_binders supply_restart supply_layers
""".split()
for name in names:
    subprocess.run([sys.executable, "-B", name + ".py"], check=True, timeout=24)
PY
```

| Program | What the bounded check found |
| --- | --- |
| [decision_trees](decision_trees.py) | A direct search over outstanding debts and the least closure agreed on 8,192 questions. Both witnesses replayed for all 4,528 positive cases. The other 3,664 are negative only in this model. |
| [decision_scope](decision_scope.py) | The two tests agreed on all 14,112 trees. Checked 17,588 bindings in all 7,295 positive replays. The 6,817 negative cases separate several weaker rules. |
| [decision_trace](decision_trace.py) | The original schedule and the schedule with new calls passed at all seven cuts. Omitting the last receiver failed even when the debt had no reading or cost. |
| [decision_parts](decision_parts.py) | First orders and cuts agreed in 8,640 scans and 64,032 physical prefix cuts. Ignoring piece numbers allows 316 incorrect clearances. Only an invisible gap supplies the necessary right cost at two slots. |
| [decision_exits](decision_exits.py) | Checked 8,548 family prefixes and 28,472 cuts of joined words. In 1,120 cases the left residual would replay a stopping slot. Of 504 scope tests in one interval, 50 exclude the old payer while allowing the fresh exit call. |
| [decision_insert](decision_insert.py) | Kept all 6,144 exterior orders. Dropping the required c from D loses 4,096 comparisons. Also checked 12,288 central orders and 23,328 choices with mixed positions. |
| [decision_keys](decision_keys.py) | The rank decreases on 29,160 three-label choices with the required edges. Checked 5,964 patterns where one name occurs in several gaps. This assumes the late positions supplied by restoration. |

The direct search in the first test has two protected words, one
exit, one slot per call and fixed classes of positions. There is
room for any finite number of earlier placements in a class.
Placing each later call earlier within its classes therefore
satisfies every comparison at equal class. A step pays all eligible
old debts before adding its own. Equal remaining requirements can
share a payment. No new positions are needed to enable later calls.
These properties justify the finite direct comparison in this
model.

In the scope test there are two kinds of invisible debts. A direct
traversal binds old marks before adding a scan's side marks. It
takes unions at joins. At an interval it follows all reachable
subsets of the two kinds, so there is no cut-off on the number of
calls in this small model. Every debt of the same kind at the same
boundary can share the next binder. The other calculation admits
payment trees by stages and unfolds a fresh call per use. A separate
traversal checks the actual binders from the root down. Letting a
bounded scan bind its own side produces 3,403 false positives.
Letting it bind in a sibling produces 2,701. These counts can overlap.

The remaining programs test separate implications. There is no
implementation of the general decision here.

**PASS.** Built [the LaTeX](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/5e4b411f93d66c13ea94d64461f0645912d4b632/experiments/closed_children_overnight/j_five/order-five-j.tex)
and checked [the matching 204-page PDF](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/5e4b411f93d66c13ea94d64461f0645912d4b632/experiments/closed_children_overnight/j_five/order-five-j.pdf)
at `5e4b411f93d66c13ea94d64461f0645912d4b632`. The build from the committed source alone
gave identical PDF bytes. Tectonic 0.17.0 used its cached resources.
The bibliography is in the source.

```sh
SOURCE_DATE_EPOCH=1797724800 TZ=UTC RAYON_NUM_THREADS=1 \
  tectonic --untrusted -Z deterministic-mode --only-cached --reruns 2 \
  --keep-logs order-five-j.tex
```

| File | SHA-256 |
| --- | --- |
| LaTeX | `cba774fee558132cb8c9b1d0e36c0b395498f310855446df4c9a6d5328cc91ae` |
| PDF | `dd5a0fcd4d30c2aadc356658b3b6a0356e6c672f0bff8b2ec7ebc2dbd6ae2c5f` |

**NOT RUN.** Full repository reproduction, Lean compilation,
kernel replay and Nanoda. The new proof has no Lean theorem.

## Where this result is used

The decision in Section 23 uses only the yes or no answer. The
proof here unfolds a separate receiver for each proof occurrence.
It does not need the later claim that some receivers can be shared
or the later variant with terminal tokens. Any such sharing still
needs eligibility on **every** incoming edge. The common group
count uses the pieces present before inserting extra blocks. We did
not recheck the later estimates for the size of a whole derivation.

## From schedules to lists

The [list review](lists_review.md) checks the composition in
[Theorem 23.1](order-five-j.pdf#page=84), including empty lists.
The [basis review](basis_review.md) checks [Corollary 23.2](order-five-j.pdf#page=86)
and [Corollary 23.3](order-five-j.pdf#page=87). They use the
decision only for yes or no answers. The sharper numerical
estimates make additional claims.
