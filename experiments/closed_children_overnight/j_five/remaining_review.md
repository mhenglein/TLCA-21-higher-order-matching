# Checking the remaining sections of the fixed J draft

20 December 2026 · [Issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9#issuecomment-7888785445) · [Paper](order-five-j.pdf) · [LaTeX](order-five-j.tex) · [Earlier prefix review](prefix_review.md)

**Question.** In the pure simply typed calculus, fix one atom o of
order one and the target `J = λg:(o → o) → o. g (λv:o. v)`. Given
a left side of this type, can a single simultaneous substitution
make the two terms equal up to βη? Unknowns have order at most
five. They may repeat and nest. The target has order four.

**Status.** The draft gives a proposed ordinary proof. It includes
a decision argument and a proposed type bound for the number of
local returns needed at once. The separate argument for a fixed
tower height uses more lemmas. None of these new theorems has a
Lean proof here. The checks below include several targeted readings
by other Codex instances. They leave full independent review open.

**Changes since [the previous draft](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/fe2cbbb9c9292a4f35b4cd0f9c33e87d1c76f5c6).**
Four calls can be necessary at two slots. When all right arms are
ignored, the maximum number of calls is now given for every slot
count and list size. The sharpness argument
in §23.4 works with the same declaration in both conventions.
The short path bounds in §§23.6–7 need a spare. All patterns of
failed path tests in §25 occur. The revised count carries one
set of physical reservations through all tasks.

**Later two-slot results.** With two literal fields on different requests,
[15 requests at two slots](order-five-j.pdf#page=167) require seven calls.
Dropping any row permits six. [A seven-request list](both_review.md)
needs six calls. The bound is sharp for all supplies
[without literal projections](order-five-j.pdf#page=161), including
arbitrary argument saves and calls inside the observer. If every observer occurs as `g I`, four
is the exact maximum for this arity. For arbitrary saving and
two initial directions the exact maxima are [three and five](both_review.md).
Even for [one fixed direction with literal fields](order-five-j.pdf#page=139),
five is sharp. There are 208 maximal solvable sets.
With [an immediate mate](order-five-j.pdf#page=147) on the
right and no leading guard turning left, six is sharp.
There are 15,808 maximal sets under that condition.
If a successful tree starts on a slot with at most
[one leading direction](order-five-j.pdf#page=150), **six**
is sharp even if the next slot belongs to another block.
A leading direction is a turn just after an initial guard.
Even with both directions, **six** is sharp if there is
[a mate on either arm](order-five-j.pdf#page=156).
For [two fresh slots](both_review.md#both-root-arms-use-a-fresh-slot)
the same holds if the root block is oldest or the vertical
requests meet the condition in (D6).
Even after deleting the fourth of the seven requests in (B6),
[three extensions](order-five-j.pdf#page=136) cover the solvable
lists containing the remaining six. All three admit six calls.
The [exact two-slot maximum](order-five-j.pdf#page=179) is seven,
including literal projections, saves and observer tests.

## Four calls for two slots

The [four-block proof](order-five-j.pdf#page=103) answers the question
left at the end of the earlier prefix review. This is a separate cost
from the number of local returns at a cut. It counts the maximum
number of written uses of one productive parameter on a path of the
long answer. A spare is allowed. Each use binds a block of binary
slots. There is no other parameter. All requests are before tests.

For a worked example, use the two slots x and y, with [z] meaning
`z b b`. In binder order i < j < k < h take this body after the prefix.

```text
xᵢ [yᵢ] (xⱼ [yᵢ] (yₖ [xₖ] (yₕ [xₖ] [yᵢ])))
```

The rows A, C, V and W use the following routes. A restart at a block
changes its pair, keeps the earlier blocks and initializes every
later block again. An observer introduces a fresh variable, its pin.
To hit under the observer the calculation has to return that pin.

| Row | How the answer is reached |
| --- | --- |
| A | The first x enters the observer. It sends the new scan left. The first y returns the pin. |
| C | The first x goes left. The first y enters the observer and changes that x to right. The second x takes its left child and the first y returns the pin. |
| V | Both x queries go right and disable their y. The third block goes left and enters the observer through its x. On the next scan the fourth block turns left and reads the third block's pin. |
| W | Both x queries go right and enable their y. Both later y queries go right and disable their x. The first y now supplies the answer. |

A forces the first x and its own y on the left. On the right,
C forbids a different y and V forbids the first y. A second x is
therefore necessary. With just one block left, V must start it
at y and then use its x under the observer. W loses there.
This works independently of the proposed word decision. Every
single deletion admits a witness with three blocks or fewer.

For m slots, attach an ordered prefix of m−2 distinct indices to a
group of requests. There are m!/2 such words. A mismatch makes the
whole block project right. The [sharing formula](order-five-j.pdf#page=105)
for t > 0 distinct words, r of them with the extra row U, is

```text
minimum = 3t + max(1, r).
```

For example, with four slots there are twelve words. Without U,
one additional block on left branches serves every group and the
answer is 37. With U in every group, each group must use two blocks
of each kind on the same rightmost path. This takes 48 calls.
The [ordered tags](order-five-j.pdf#page=194) later give 50 at four
slots. The [incomplete tags](order-five-j.pdf#page=208) give 54.
A [stricter mismatch test](order-five-j.pdf#page=217) and
[combining the groups](order-five-j.pdf#page=220) in a different order
give **55** at four slots. The [proof and checks](both_review.md#lower-bounds-at-every-arity)
also explain why letting every mismatch skip loses a call.
For m ≥ 2 this earlier lower bound is **2 · m! + 3** plus the sum
of m! / j! over odd j with 3 ≤ j < m. This is sharp for the
[grouped lists](order-five-j.pdf#page=223) of (G7). The
[larger groups](both_review.md#both-turns-after-the-guard) of (Q9)–(Q11)
allow both leading directions. They force 17 at three slots,
65 at four and 321 at five. With [several tags in one request](order-five-j.pdf#page=245)
(U1) gives 24 at three and 8,227 at four. With [independent
letters](order-five-j.pdf#page=253), (V1) raises these to 67 and
16,777,237. [Requiring a switch on a second arm](order-five-j.pdf#page=263)
raises the values to **68** and **16,777,238** by (W3).
These are exact minima for specific lists. The [newer bound](order-five-j.pdf#page=289)
in (BC2) gives 2,048 and 2^575. [Keeping the order](order-five-j.pdf#page=297)
through all three exits gives 4,095 and 2^576 − 1 by (TC2).
[Delayed switches](order-five-j.pdf#page=301) raise these to **4,099** and **2^576 + 5**
by (SC2). [Choosing the order after binding](order-five-j.pdf#page=307)
raises the bounds to **6,853** and **more than 2^578** by (OR2).
The [cut theorem](order-five-j.pdf#page=314) raises them to **8,806** and
**more than 207 · 2^576** by (IC2).
The unrestricted maxima remain open at these arities.
The [three-slot counts](order-five-j.pdf#page=332) classify the inputs
with both arguments available, including saved returns.
A [first pass bound](order-five-j.pdf#page=336) counts exceptional steps
using common parts of shifts. The [order theorem](order-five-j.pdf#page=340)
gives a sharp serial count when erasures form a chain at both levels.
At two slots the [interleaved count](order-five-j.pdf#page=345) is sharp
under the weaker order on shifts alone. The [separate review](ordered_review.md)
records the proof, the extension to rank pairs and the finite checks.

## Exact cost when every right argument is ignored

A left supply may use the observer and capture earlier ground
variables. Every operation it gives the callback ignores the
second ground argument, including in nested calls. Use the same
before tests, one productive parameter, a spare and the number of
calls per branch as above.

For m slots, p = m!, the [sharp maximum](order-five-j.pdf#page=201)
over all solvable lists and the [maximum at size q](order-five-j.pdf#page=204)
over solvable lists of at most q requests are

```text
K(m)   = sum of m! / (2j)! over 0 ≤ 2j < m
F(m,q) = min(q, K(m), p + floor(max(0, q − p − 1) / 2)).
```

| Slots | Stable responses | All left supplies | First list size reaching the latter |
| ---: | ---: | ---: | ---: |
| 1 | 1 | 1 | 1 |
| 2 | 2 | 2 | 2 |
| 3 | 6 | 9 | 13 |
| 4 | 24 | 36 | 49 |
| 5 | 120 | 185 | 251 |

A stable response stays a miss on every extension of a miss.
For the larger class a miss can become a hit. At three slots
a list of eight requests needs at most six calls. The increases
come at nine, eleven and thirteen requests. This gives a direct
decision in this fragment. No bound here depends on the word
decision or on the existence of a fixed tower height.

**How the test works.** Examine the left path. Within one block
consider the letters read before each position. In isolation the
supply either passes its endpoint, hits, or misses. Find the first
non-pass a and the first hit h. The winning block must hit strictly
before any other block has a non-pass. There is at most one
candidate. Its pin must survive the part between a and h.

For each other block put its letters before a in one chain and
its letters between a and h in a second. Place one observer between
the two and end at its bound variable. Use the other block with its
own observer erased. If that [test across one observer](order-five-j.pdf#page=202)
fails, the winner must be the older binder. Combine all required
orders for all rows. A cycle rules out this path. Without a cycle,
use any order respecting the comparisons. The proof removes one
older call at a time by keeping the two chains. A stop before the
observer passes its endpoint. A stop after it loses the fresh
variable. With no stop, the separating test is exactly what is needed.

[One example with a captured argument](order-five-j.pdf#page=203)
has identical isolated tables but different results on the path
`zₛ xᵣ yₛ yᵣ`. If s is older, a restart can return a saved argument
or it can enter the observer a second time. Only the first works.
A general prohibition of restarts in this interval would be too strong.

**Why the two bounds differ.** A block with a delayed win owns
two adjacent prefixes. It completes both first. The other blocks
can be combined along chains of comparable words. Count words of
the same parity of length as m. Each delayed block uses one of
these vertices. The remaining maximal words have disjoint subtrees,
each with a spare counted vertex. This gives K(m).

For a second count, let M blocks win multiple rows. If M is positive,
the number of winning blocks is at most q − M. Leave the oldest M − 1
of those multiple winners in place. Combine the last with the
single winners in at most m! chains. Put each single winner's
letters together at its hit. The active interval of the last multiple
winner still has its old times. This gives m! + M − 1 calls.
Forcing n extra calls above m! thus takes at least m! + 2n + 1 rows.

**A matching family.** Take n short words of the counted parity
in increasing length and lexicographic order. Append a closing
word of length m − 1, avoiding the last two starts. Each has
a row that starts a delay at that word and finishes at one
more letter. Each next start falls inside the previous delay.
The preceding finish must project left on this new row. The
next start forces a restart on the previous row. This orders
all these binders. The closing delay then surrounds the other
full completions. Its block must be older than all those winners.
The first n cannot take their place.

In the [nine-call example](order-five-j.pdf#page=207), the first
four blocks have words xy, yx, zx and xzy. The other five have
xyz, yxz, yzx, zxy and zyx. Even though xy is a prefix of xyz,
using one block for both would violate the forced binder order.
There are four comparisons at starts, four delayed rows and
five comparisons on full words. Their single common witness
uses all nine calls.

The [order test](left_orders.py) and [family generator](left_landmarks.py)
can be used together. From this directory run

```sh
python3 -B - <<'PY'
from left_landmarks import family
from left_orders import binder_order
from prefix_orders import chain
from least_tables import observe
from bounded_returns import b

path, rows = family(3, 3)
order = binder_order(3, path, rows)
assert order is not None
renamed = [(order.index(i), j) for i, j in path]
term = chain(3, len(order), renamed)
assert all(observe(term(y, b), 0) for y in rows)
print(len(rows), len(order))  # 13 9
PY
```

This command checks the witness. The lower bound uses the proof.

## Sections 23.4 to 25

| Section | What the argument needs and what changed |
| --- | --- |
| [23.4](order-five-j.pdf#page=352) | The product keeps the same substituted term in all factors. First suppress the old observer on an inside request, then replace the pin by the hit. Otherwise the identity on an inside argument `g I` gives a false positive. A rigid ambient head cannot supply a fresh variable. The empty product still declares X using `(λx:A. J) X`. |
| [23.5](order-five-j.pdf#page=354) | At the first order-four occurrence, binders above it are ground. A projection needs one inside test. A before constant hit has no shifted hit. Thus one test per retained row suffices. The partition argument retains the statuses and renames every live old ground name. |
| [23.6](order-five-j.pdf#page=356) | A common dark upper bound inside allows the two-row omission argument with a spare. The lower-head count is for that convention. The return bound survives replacement of the spare at an inhabited type. |
| [23.7](order-five-j.pdf#page=357) | A partial assignment of slots to projections finds the first unassigned slot in a dark tree. Rebuilding tests the reduced behaviour. It need not reproduce the original syntax. The one-high-head bound also uses a spare. |
| [23.8](order-five-j.pdf#page=359) | Check the route to one receiving signature separately at every birth before combining charges. A stage drop also gives a finite unshared payment forest. Count both incoming and final connecting walks in a display. An argument of a hole of order at most three is a function of ground inputs, possibly none. |
| [23.9](order-five-j.pdf#page=364) | The side-query enumeration uses the earlier width theorem at the actual exposed equation. Bound each finite universe before closure and then iterate a fixed update. Termination by itself would give no primitive recursive estimate. |
| [24.1](order-five-j.pdf#page=366) | Retain the free part of the syntactic prefix before the [first trigger](order-five-j.pdf#page=367). Track each occurrence by its binder. Repeated visits cannot introduce a new earlier free letter. This includes erased calls and a trigger in an inner block before an enclosing one. |
| [24.2](order-five-j.pdf#page=370) | Raise the quiet slots and then the shifted globals. The raised inside result is dark. It cannot be constantly successful. Before, only the identity shifts to the unary identity. Lower the quiet entries on that same row. |
| [25](order-five-j.pdf#page=373) | Mark a strictly older selected binder on a path. Its second use produces a second observer. A different local or rigid head cannot supply the pin. The argument works at each depth, including distinct occurrences of an identical child. |

The [same call minima in pure equations](order-five-j.pdf#page=353)
use X of type `Uₘ → o → o`. The second argument is a ground miss.
A closed answer uses this argument wherever it would have used a
spare. Conversely collapse any extra free heads of an open answer
to this argument and form a prefix. Neither operation increases
the number of Y calls per branch. The product uses X once per
factor before reduction. This does not restrict the number of
occurrences to one.

For §23.4 this realizes each finite request set as one equation.
The minimum depth for that equation equals the minimum for the
request set. If two distinct maximal successful subsets admitted
one common witness, it would work on their union. This proves the
basis size claim. The pure convention must still test inhabitation
at the original type, including an otherwise unused declaration.

**Why the qualification in §§23.6–7 matters.** With a spare, a
successful body can leave an unused branch at b. A closed pure
body must fill it. For example, give `y : ((o → o) → o) → o` the
constant hit and `d : ((o → o) → o → o) → o` the constant miss.
Then `y (λs:o → o. b)` works. In a pure body the term under s cannot
end just by applying s. It needs a further global head. Use
`d (λu x. x)` in place of b. Both y and d have order four.
[Pure completion](order-five-j.pdf#page=358) can require one
additional head on a path, with no new local returns.

**Independence of the marked tests.** At each leaf of a nonterminal
target with closed arguments, start with its own ground variable.
For each chosen strict ancestor, wrap the leaf body in one call
of that ancestor. The selected child ignores its arguments and
returns the preceding body. Every other child returns the leaf
variable. Under the path test only the wrapper at the marked
ancestor inserts another observer. Thus [all subsets of marks](order-five-j.pdf#page=374)
are possible, including on a closed pure candidate. This proves
irredundancy for this particular conjunction. Other contexts can
still combine the tests. For the constructed candidates the
[product cost](order-five-j.pdf#page=375) is exactly 2^d observer
heads with d failures. A rejection only needs the second head.

## Sections 26 to 40

The passes on syntax, the counts on words and the costs of individual
lists have different hypotheses. The following points were checked
against the statements and their later uses.

| Section | Check and limit |
| --- | --- |
| [26](order-five-j.pdf#page=376) | A failed common choice must separate an edge between represented classes. Replay keeps the surviving head and the required tests at the outer and inner assignments. The two-vector test is necessary for the displayed split. A failed query alone cannot reject an input. |
| [27](order-five-j.pdf#page=385) | One payment must use the same receiver and slot on all tests. Earlier placements can differ by word. Tied keys move as whole comparisons and retain the order constraints through each required prefix. |
| [28](order-five-j.pdf#page=387) | Saturate every head through ground type before contracting a whole block. Any new redex has lower order. At a fixed order use the innermost such redex. Count contexts, assignments, tables, rules and first proofs separately. The height in this section still depends on the type. |
| [29](order-five-j.pdf#page=394) | Trace the first over all placements on the whole word, retaining the piece of origin. Keep the comparison together on all readers when lifting it. A union of support bits alone cannot justify an ordered comparison. |
| [30](order-five-j.pdf#page=398) | Count active words within the indicated interval. The first physical key must still be present. One cannot carry the assumption of one piece per word unaltered over a join. |
| [31](order-five-j.pdf#page=404) | The first pass is already packed into binary slots. Editing can reduce a slot to unary. The extra query has three ground parameters. Only under this restriction does the estimate of four values per slot apply. Equal literal inputs and role give the same child result even if the computations producing those inputs differ. |
| [32](order-five-j.pdf#page=407) | In extracting a marked call, erase other sources before restoring them under binders. Keep the chosen incoming edge and its required predecessors. The two-call path result uses a spare. The cut bound survives pure completion. |
| [33](order-five-j.pdf#page=415) | A final stop must be inherited or be a real stopping probe. Evidence kept on a separate track cannot serve as a usable placement. Count its cases before applying the vertex calculation. The resulting variable-height proof does not need §31 or the later forest proof. |
| [34](order-five-j.pdf#page=419) | A cut can take rows at distinct child occurrences. Count their contributions together even when two callbacks agree as terms. Distinguish the one-request return count from the number of simultaneous obligations over many requests. |
| [35](order-five-j.pdf#page=421) | The formula sums list weights with the given indexing convention. A group entirely set aside has no deferred cost. This covers the one-slot case when both full-weight records are missing. |
| [36](order-five-j.pdf#page=424) | Equal records are equal ground goals before choosing a head. The [graft](order-five-j.pdf#page=426) pairs live columns and renumbers only used arms. Copy the later head, its menus and its own fresh block. Distinct nonempty children remain distinct. Sibling costs outside the graft are unchanged. |
| [37](order-five-j.pdf#page=430) | Expand the relays and substitute earlier aliases in order before testing the forced projections. Reusing globals is allowed. A rigid head cannot return the fresh variable. The obstruction concerns shortening a specified branch, even though the list has a short answer. |
| [38](order-five-j.pdf#page=434) | Separate the written sources as required. Use representatives at the before level for the other high supplies. Agreeing only after shift would not justify the replacements. |
| [39](order-five-j.pdf#page=437) | An omitted fresh test can be refuted by a miss at that argument with the preceding literals transmitting. Restrict a decision tree row by row. Each old query costs at most once for that row. This keeps the exact count for the specified table. |
| [40](order-five-j.pdf#page=440) | In the crossed example, relatedness forces the entire unary prefix up to the last required test. It need not force the two endpoints to be equal. Distinguish the largest charge at a single node from the maximum sum at a cut. |

## Sections 41 to 48

**Which bound uses which proof?** The list decision uses
[Proposition 14.1](order-five-j.pdf#page=38) and
[Theorem 22.3](order-five-j.pdf#page=86). The first fixed height
uses the earlier last-phase calculation. The proposed height 384
uses the same supply argument but replaces the entire count of
representatives in §44. It does not insert a smaller number into
the old central calculation.

| Section | Check and limit |
| --- | --- |
| [41](order-five-j.pdf#page=444) | An original root can pay its descendants only with its own preserved reservations. Keep all certificates, including further payments, until the final simultaneous choice. |
| [42](order-five-j.pdf#page=446) | Distinguish source call, actual birth, input block and requested copy. A common filling of gap parts uses just one receiving binder and slot, even if their producers differ. Use the actual scope, type, directions and table of that receiving instruction. Check the complete union for the slot. |
| [43](order-five-j.pdf#page=452) | A return compares available diagonal gaps. Split the input into A, M and C, with leading side runs 0 and e and a fresh middle run at 0 < c < e. Trace each competing reading to a producer before it on that same piece. Keep the actual stopping token on each terminal word. |
| [44](order-five-j.pdf#page=464) | The induction for [old payments](order-five-j.pdf#page=465) keeps disjoint unused replacements from the first required snapshot. A later change replaces a whole family at that snapshot. One assignment and its ancestor persist across all later tasks. |
| [45](order-five-j.pdf#page=467) | At a [second task](order-five-j.pdf#page=469) construct a new forest. Previous copies are list elements. No copy adds a boundary test or a phase. Count a trace per prescribed end and one pivot for the current whole minimal rows. Keeping all old cuts as new boundaries would lose the estimate. |
| [46](order-five-j.pdf#page=471) | A later birth can be inserted earlier in a live word. It cannot occur in an earlier saved snapshot. On the same piece every change takes old firsts to ordered family firsts. This preserves strict comparisons and commutes with minima, including at concatenation. |
| [47](order-five-j.pdf#page=475) | For a fixed actual occurrence at most one leaf is early. Choose an earlier witness for a dropped coordinate, inherit it through later changes and sum over the remaining visible subsets. Reassign by one original identity. The reservation precedes that identity on the whole paying word. |
| [48](order-five-j.pdf#page=479) | The paper lists the scope of the tests and the parts still needing full proof review. A typed witness certifies a positive instance. Finite checks do not prove the proposed stopping bound. |

On a paying word reading an assigned mark, take the first over the
preserved reservations R for its paying slot, the chosen mark family
X and the assigned family Y. The required comparison is

```text
first(R) < first(X) ≤ first(Y).
```

Only the second comparison starts at birth piece by piece. A prefix
retaining Y also retains the earlier X on that piece. At the paying
exit an occurrence of R in an earlier piece can supply the strict
inequality. A mark with no visible occurrence still has to meet
the other slot conditions. Following the original certificate avoids
using a new reassignment as its own justification.

There are at most `a₀ + g₀ · 2^n · d*` original roots. Here a₀ counts
bounded births, g₀ counts the possible groups across phases, n bounds
the exit pieces and d* bounds the representatives for a task. Process
the visible subsets in decreasing size, including the empty set.
Unassigned descendants can lose coordinates. They cannot acquire
new ones. Use the maximum of D₀ = D₁ = 1 and
`Dₖ ≤ k! (2u)^(k−1)` for the relevant positive k, with u the uniform
leaf bound. The first fixed-height calculation allows 448 levels and rounds up to
512. Removing the earlier count of 64 levels leaves
`256 + 16 + 4 + 8 + 24 + 4 + 40 + 32 = 384` levels.
The arithmetic assumes the proof of the physical construction.

## Checks and sources

The thirteen new programs are together in the [test directory](README.md)
at [the code revision](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/af379e9345ca3c35704ca083f592047d4edc7f3c).
They use Python 3.12.5 here and the standard library. The typed
tests import [the small normalizer](../check.py). Run from this
directory with assertions enabled.

| Program | Observed result |
| --- | --- |
| [prefix_four.py](prefix_four.py) | All 32 sublists have minima distributed as 1, 10, 10, 9, 2 at lengths zero through four. ACVW rejects all shorter lengths after 147 partial trees in total. The planted witnesses have 4, 12 and 48 blocks. |
| [prefix_sharing.py](prefix_sharing.py) | 59 lists, 757 required hits, 93 failed omitted tests, 706 source checks. In 21 lists several groups share the extra block. |
| [left_orders.py](left_orders.py) | 29,924 predictions compared with full terms. Of 8,720 hits, 515 use a delay. In 84 failures the relative order of the binders matters. 23,414 successful applications after two separate compressions. Includes captured ground names, an order cycle and its repair. |
| [left_landmarks.py](left_landmarks.py) | All 470 choices of the step above m! for m from three to six. For three and four slots, 489 typed hits, 375 rejected swaps, 62 source labels. For five and six slots, positions only. |
| [equation_roundtrip.py](equation_roundtrip.py) | 1,152 individual factors, 465 hits, 1,728 ordered open products and 432 parenthesized triples. Includes an extra ambient atom, a dummy declaration and a control omitting erasure. |
| [prefix_equation.py](prefix_equation.py) | Seven pure products. All seven closed solutions hit and seven controls fail. On five products the small normalizer also checks open terms with a rigid name at an extra atom. At 49 and 60 factors direct normalization hit the work and recursion limits respectively. The iterative head checker decides the closed trials. |
| [completion_checks.py](completion_checks.py) | Six pure or spare completions at cost zero. Reconstructed all 48 reduced dark trees in the chosen shapes. Compared 24 applications of a term with repeated reads. |
| [first_trigger.py](first_trigger.py) | 7,048 term normalizations, 4,516 with free older readings, 3,905 with repeated readings and 390 with the pin as endpoint. Includes a bounded exhaustive check on smaller words. Seed 210241. |
| [marked_patterns.py](marked_patterns.py) | 318 patterns on nine targets of orders 4, 6, 8 and 14. Exhausted the subsets on seven targets. Checked 2,206 marked answers and 627 product head tests. Full normalization and a second model check for 603 products with at most seven failures. |
| [child_cuts.py](child_cuts.py) | 307 positive list sizes across four shapes and 1,749 callback trials. The full four-callback list costs 652 at the immediate cut when each nonempty inside word defers its first letter. Forgetting indices would give 260. Checked 1,600 pairs of long arguments, 1,080 arity changes and 180 wrong-arm controls. |
| [graft_records.py](graft_records.py) | 1,600 pairs including 1,016 changes of arity. 9,600 typed successes and 3,200 failures with wrong maps. Example cuts go from 8 to 5 and from 11 to 8. These are costs of particular proofs. |
| [palette_stages.py](palette_stages.py) | 240 displays through stage five. 27,227 activations include 9,013 with both signs as prerequisites and 4,169 delayed activations. 378,732 strict comparisons. Assumes the single-production rule. Seed 210017. |
| [retained_roots.py](retained_roots.py) | 48 histories, 1,184 changes, 254 tasks, 49 invisible tasks, 61,389 original certificate checks and 214,638 payments. In 159,636 the reservation was on an earlier piece. 477 roots retained from 552. Assumes local supply, admissibility and eligibility. Seed 214447. |

The four-call search starts with a distinct unresolved marker at
each open leaf. Normalize the current partial term on every row.
An incorrect rigid head already loses. At a demanded marker, b
would fail, so refine it at each unused pair of block and slot
on that path. Regenerate the whole candidate at each refinement.
A restart sees the same filling. There is no assumed correspondence
of independent runs at two copies of the same address. The search
at two slots uses pruning. The general lower bound uses the
mathematical argument in the paper.

The side-query step uses the earlier [cellular width theorem](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/84808738914e3e5f81035f26f0ffc2361899a8b0/formal/CellDecision.lean#L36)
and [allowance](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/84808738914e3e5f81035f26f0ffc2361899a8b0/formal/Mould.lean#L11) based on
Vincent Padovani's work. Check the rigid shell on the displayed
equation before invoking the theorem. The [earlier product lemma](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/84808738914e3e5f81035f26f0ffc2361899a8b0/research/fixed_target/FixedWordChild.lean#L152)
is for closed terms. The paper gives its own argument with ambient
rigid heads. The path reduction develops the [earlier proposal](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9#issuecomment-7720432236).
The opposite transfer and the [hardness classification](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/84808738914e3e5f81035f26f0ffc2361899a8b0/research/fixed_target/FixedAll.lean#L47)
are earlier project work building on Takeshi Tsukada. The new
positive argument does not use Stirling's size estimate. It says
nothing positive about unrestricted targets or several atoms.

## Review and handoff

The [earlier word review](word_review.md), [decision review](decision_review.md),
[list review](lists_review.md), [basis review](basis_review.md) and
[budget review](least_review.md) record the preceding checks.
The [supply review](supply_review.md) describes the earlier repair
of the two steps raised on [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9#issuecomment-7876219025).

Two read-only Codex readers examined parts of the previous and revised
arguments. These were targeted reviews at intermediate stages. They
did not check every line of the final file or formally verify it.

* A proposed objection to the ground-binder claim used an ill-typed
  term. At order at most four the leading parameters have order at
  most three. Each of their arguments has order at most two, hence
  binds only ground names. The reviewer withdrew that objection.
* The reviewer of §§15–22 checked the revised [mixed prerequisites](order-five-j.pdf#page=56),
  scope of the receiving instruction, nested priority and the signature
  count. A positive event can have negative prerequisites. Its own
  witness supplies them at a strictly smaller stage. A pending negative
  event retains its private records until the control returns.
* The reading of §§23–25 called for exact tests on rigid free names
  and a proof of the trigger rule with the older letters still free.
  The revision states when the first inner trigger discards the rest
  of an arm. The later enclosing trigger cannot reappear by erasure.
* The review of §§41–47 questioned the repeated use of old certificates
  and of the forest size bound. The new task invariant and fresh forest
  argument address these objections. It also prompted the distinction
  between insertion into a live list and changing a saved snapshot.
* A recheck of §§31 and 35–37 accepted the induction on nested
  uses of a single literal, the injection from pairs of input index
  and child, and the typed arm changes. The possible type mismatch
  in §37 was a clash of two bound names. The revision writes κ
  for the argument of e and keeps c for the different argument of y.
* One reader checked the new four-call obstruction and asked about
  rebuilt blocks and departures from the rightmost path. The recheck
  found no surviving counterexample after the explicit inductions up
  to the first turn and on each of the two continuations. A new
  observer introduces a different pin and cannot supply a lost one.
* The same reader checked the revised execution and payment steps of
  §§41–47 on the assumptions for legal schedules. In particular an
  isolated central invocation does not by itself give first separation.
  The proof uses the enclosing orders. A comparison on a whole word
  can use a reservation from an earlier piece.
* For the exact left bounds, one reader checked the orders of the
  delayed rows, the injection into the counted vertices and the
  first size at which each new cost occurs. The reader asked why
  the rank minima preserve a winner's entire interval, and when
  moving a string can change an older call's test. The expanded
  proof treats the moved winner, an unchanged winner and the
  remaining multiple winner separately. The recheck found no
  further objection there or in the transfer to a pure equation,
  given the product and prefix lemmas. The SHA-256 of this reading
  copy of the LaTeX was
  `2f5670e48ae76ca6932a5964bceae3747a7b440308c0c595c0c7a7269f5cadfe`.
* The other reader independently asked how one path can serve all
  the moves and which assignments are used when testing an older
  binder. The [final test](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/f0ae0344c40f5580687900b530179a1f287f2a4d/experiments/closed_children_overnight/j_five/order-five-j.tex#L10315-L10336)
  itself has no free slots. To remove the block, test every
  denotable assignment at both levels. The [rank argument](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/f0ae0344c40f5580687900b530179a1f287f2a4d/experiments/closed_children_overnight/j_five/order-five-j.tex#L10460-L10512)
  keeps the whole winning interval. Even [one child](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/f0ae0344c40f5580687900b530179a1f287f2a4d/experiments/closed_children_overnight/j_five/order-five-j.tex#L10553-L10594)
  at the last step is free when the parent has an immediate owner.
  The [disjoint intervals](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/f0ae0344c40f5580687900b530179a1f287f2a4d/experiments/closed_children_overnight/j_five/order-five-j.tex#L10615-L10707)
  work for all rows. This reader accepted these repairs on the
  committed source. That recheck did not cover the lower bound.

## Repeating this check

**PASS on the draft branch.** I ran the 101 Python entry points
below from a clean export of [the code commit](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/af379e9345ca3c35704ca083f592047d4edc7f3c).
That includes every Python file linked in the PDF. Of those 101
runs, 98 printed test results. Three support modules
(`least_tables`, `least_budget`, `prefix_orders`) exit without
a report. Their functions are exercised by other checks in this list.
Use Python 3.12.5, with assertions enabled. From the directory
containing the paper, the exact no-argument runs are

```sh
python3 -B - <<'PY'
import subprocess, sys
names = """
prefix_move prefix_checks prefix_boundary prefix_three least_compare
least_checks least_basis route_cost triangular_cost basis_checks
basis_five basis_cost basis_budget cut_peak listed_weights
lists_prepare lists_fields lists_replay lists_menus uniform
rows support origins one_class bounded_returns
budget_reference word_replay decision_trees decision_parts decision_exits
decision_insert decision_keys decision_trace decision_scope word_sites
word_blocks word_roundtrip two_pass word_joins diagram_readings
restore offers centres end_calls piece_filter
payment_tracks reference_piece early_cut payment_roots cut_copies
cut_bound successive first_label_bound physical_firsts phase_blocks
supply_binders supply_restart supply_layers path_height graft_records
return_blocks one_count supply_nested supply_classes threshold_rows
witness_cuts path_query path_split least_tables least_budget
prefix_orders removal return_bound closed_paths terminal
paired_query address_budget slot_profiles type_tower prefix_origins
active_words two_calls mixed_gate end_tokens sharp_returns
one_branch lags gate_order shared_slots equation_roundtrip
completion_checks marked_patterns first_trigger retained_roots prefix_four
palette_stages prefix_sharing child_cuts left_landmarks left_orders
prefix_equation
""".split()
assert len(set(names)) == len(names) == 101
for name in names:
    subprocess.run([sys.executable, "-B", name + ".py"], check=True, timeout=24)
PY
```

The timeout is a local limit per process. Some tests intentionally
exercise rejection or a search limit. A limit gives no negative
decision. The random left tests use paths with seeds 2021236 and
2021237 and nested supplies with seeds 0 through 63 at each arity.
See the scripts for the other fixed inputs and work limits.

**Paper.** The [source](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/f0ae0344c40f5580687900b530179a1f287f2a4d/experiments/closed_children_overnight/j_five/order-five-j.tex)
and [reading copy](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/f0ae0344c40f5580687900b530179a1f287f2a4d/experiments/closed_children_overnight/j_five/order-five-j.pdf)
are together at [the paper commit](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/f0ae0344c40f5580687900b530179a1f287f2a4d).
The file includes its own bibliography. In an empty directory
containing only the source, with the TeX bundle cached, I used
Tectonic 0.17.0 as follows.

```sh
SOURCE_DATE_EPOCH=1797724800 TZ=UTC RAYON_NUM_THREADS=1 \
  tectonic --untrusted -Z deterministic-mode --only-cached --reruns 2 \
  --keep-logs order-five-j.tex
shasum -a 256 order-five-j.tex order-five-j.pdf
```

The new build matched the committed PDF byte for byte.
The 249 pages have no undefined references, duplicate labels
or overfull boxes in the build log. I checked the page links against
the text with `pdftotext` 26.06.0 and inspected selected rendered
pages using `pdftoppm` 26.11.0.
The SHA-256 digests for this build are

```text
15f39b992a02f5a0265546e7c145e4f4527551a01d8811019ccfa2447084803f  order-five-j.tex
d7147e972607f91ed966ac6fb6485d23b7ba635f61a48a4428942b056d9f8811  order-five-j.pdf
```

**NOT RUN.** The repository-wide checks, Lean builds, kernel replay
and Nanoda audit were outside this paper and Python change. There
is no `scripts/reproduce.py` at this revision. The local checks do
not constitute repository certification or full proof verification.

**Where to resume.** For the general fixed-J decision, check that
the first-position construction covers an arbitrary legal history
and produces one realization meeting every saved demand. For the
sharper height, recheck the same construction after earlier tasks
have changed the physical history. For the separate prefix problem,
the exact maximum when both arguments can be used is open here
from three slots on. The [later proof](both_review.md#seven-are-necessary-and-sufficient)
gives the sharp maximum of seven at two slots.
Six suffices when neither initial field is a literal projection. The earlier negative result
at general targets is unchanged.
