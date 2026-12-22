# Order five at a fixed target

[Working paper (PDF)](order-five-j.pdf) · [Editable LaTeX](order-five-j.tex) · [Issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9)

**Question.** With one ground type of order one, can we decide
positive βη matching at `J = λg.g (λv.v)` for unknowns of order
at most five? The target itself has order four. Use one simultaneous
substitution. Occurrences can repeat and nest.

**Status.** The paper proposes a decision for this fixed target.
[Theorem 23.1](order-five-j.pdf#page=87) decides lists given the
word argument. The [finite basis](order-five-j.pdf#page=89)
and [Corollary 23.3](order-five-j.pdf#page=90) then bound simultaneous
returns for each unknown. This is an ordinary proof draft.
[The review through Section 48](remaining_review.md) records the
repairs, checks and limits. Full independent review and Lean
verification are open. Takeshi Tsukada proved undecidability
at order five for general targets.

**How many calls?** In [Section 23.3](order-five-j.pdf#page=99),
one productive parameter takes a callback with m binary slots. A call
is a written use on a branch of the long answer. With a spare,
the [exact two-slot maximum](order-five-j.pdf#page=179) is **seven**.
We now force **8,806** calls at three slots and **more than 207 · 2^576**
at four. The [cut theorem](order-five-j.pdf#page=314) gives an
[exact maximum for the new family](both_review.md#choosing-the-order-partway-through).
The [input count](both_review.md#counting-all-inputs-with-three-slots)
is about 5.64 · 10^42 productive classes at three slots.
The [short representative lemma](order-five-j.pdf#page=321) bounds
the depth of callbacks within each input.
We also count [which shifts can occur together](both_review.md#which-shifts-can-occur-together).
For [ordered erasures](both_review.md#when-ordered-inputs-give-a-serial-answer)
the sharp serial maximum at three slots is 69. Ordering only the
shifts allows a three-row counterexample at three slots.
At two slots, [ordered shifts](order-five-j.pdf#page=345) suffice.
For at most 1, 2, 3, 4 and 5 or more requests, the sharp
interleaved costs are **1, 2, 3, 3, 4**. The serial maximum
is **min(q, 6)**. The [proof review](ordered_review.md) gives
a weaker order condition, the direct reduction from arbitrary
solutions and the roles of the finite checks.
The earlier [choice of orders](order-five-j.pdf#page=307) gives (OR2), an
[exact maximum for this family](both_review.md#choosing-the-order-after-binding).
The [bound using delayed switches](order-five-j.pdf#page=301)
is **2^B_m − 1 + D(B_m − 1)** for m ≥ 3. Here B_m is the
product of (m − j)^(2^j) for j from zero to m − 1.
[D counts the extra calls](both_review.md#delayed-switches-and-reuse)
needed to fit a sequence of tests. One finite list per arity
has precisely this minimum. The unrestricted maximum
remains open from three slots on. The [earlier bound](order-five-j.pdf#page=263)
gives 68 and 16,777,238 respectively. With three slots the
[capacity theorem](order-five-j.pdf#page=295) permits exactly
six independent two-slot names, even with repeated calls.

With [few requests](both_review.md#few-requests-can-force-many-calls)
and a growing slot count, eight requests force **35 calls** and
ten force **126**. Another [vector construction](order-five-j.pdf#page=285)
forces doubly exponential growth in the list size. This rules
out the bound 2q − 1 without a restriction on the supplies.

When each observer receives only the identity, the
[serial maximum](order-five-j.pdf#page=267) is **69** at
three slots and **5,740** at four. With interleaving the
[estimates](both_review.md#serial-calls-and-interleaving)
are asymptotically sharp. A [separate bound](order-five-j.pdf#page=271)
allows calls inside the observer under condition (RP6).

For [directions fixed within each request](both_review.md#directions-fixed-within-each-request)
the maximum at two slots is **four**. The [eight oriented requests](order-five-j.pdf#page=279)
force four even though each arm alone needs at most three.
With stable responses, (OD2) and the preceding argument give
an exact maximum of **min(q, m!)** for at most q requests.

The [15 requests at two slots](order-five-j.pdf#page=167) attain seven.
Every proper sublist admits six. Only two requests have a field
that starts as a projection. The [proof of the seventh call](order-five-j.pdf#page=169)
counts the different blocks that a single return must retain.
For the earlier [seven requests requiring six](order-five-j.pdf#page=111)
every proper sublist admits five.
The [paired strings](order-five-j.pdf#page=113) allow calls inside
the observer. Their exact maximum is **six**. This extends to
[some saved arguments](order-five-j.pdf#page=117). The
[largest extension](order-five-j.pdf#page=125) containing these
seven requests has 1,356 classes. One six-call tree covers them all.
Deleting the fourth request leaves [three extensions](order-five-j.pdf#page=136)
maximal under inclusion. Their exact minima are **four, six and six**.
If every observer in each long two-slot supply occurs as `g I`, the
[four-call construction](order-five-j.pdf#page=109) and
[six requests](order-five-j.pdf#page=110) prove that the
maximum is **four**. This includes [arbitrary saved arguments](order-five-j.pdf#page=110).
The [two readings](order-five-j.pdf#page=119) and any literal
projections give [4,177 classes](order-five-j.pdf#page=121),
1,708 individually solvable.
The exact maximum at two slots is [six without literal projections](order-five-j.pdf#page=161).
The supplies may save arbitrary arguments and make calls inside
the observer. A literal projection is a field that already
selects its left or right argument before the callback is supplied.
When [both initial directions](order-five-j.pdf#page=130)
exist, the exact maximum is **five**. If the two directions
are fixed across all requests, it is **three**. These two results
include literal projections. Allowing
[immediate outcomes](order-five-j.pdf#page=133) keeps five sharp.
This covers 1,279 classes. The case of
[one fixed direction with literal fields](order-five-j.pdf#page=139)
has 700 classes. Here **five** is sharp even if the other
reading is arbitrary. There are 208 maximal solvable sets.
The argument for [probing the other direction](order-five-j.pdf#page=147)
gives six if the first reading never starts with a guard
followed by a turn. With [an immediate mate](order-five-j.pdf#page=147)
on the right and no leading guard turning left, **six** is
sharp. There are 15,808 maximal sets with this condition.
If a successful tree starts on a slot with at most
[one leading direction](order-five-j.pdf#page=150), **six**
is sharp even if the next slot belongs to another block.
A leading direction is a turn just after an initial guard.
Even with both directions, **six** is sharp if there is
[a mate on either arm](order-five-j.pdf#page=156).
For [two fresh slots](both_review.md#both-root-arms-use-a-fresh-slot)
the same holds if the root block is oldest or the vertical
requests meet the condition in (D6).
The proof of [seven with two younger blocks](order-five-j.pdf#page=170)
allows arbitrarily many earlier blocks. Seven also suffice
with [a shared older second block](order-five-j.pdf#page=177).
The [last two-slot cases](both_review.md#seven-are-necessary-and-sufficient)
use different second indices. They give a [direct finite decision](order-five-j.pdf#page=194)
for these lists, independent of the word argument. The exact maximum
for three or more slots remains open here.
See the [proof checks and limits](both_review.md).

The earlier [four calls for two slots](order-five-j.pdf#page=103)
are already necessary for four requests.
For m ≥ 2 the [five requests per word](order-five-j.pdf#page=103)
give lists whose least length is **2 · m!**.
[Omitting a request](order-five-j.pdf#page=105)
lets several words share a call. With [ordered tags](order-five-j.pdf#page=194)
we can force two more. With [incomplete tags](order-five-j.pdf#page=208)
we can add m! / j! for every odd j with 3 ≤ j < m.
A [stricter mismatch test](order-five-j.pdf#page=217) preserves the
seventh call for the last group. By [combining the groups](order-five-j.pdf#page=220)
we first forced **7, 15, 55, 263, 1,569** calls at two through six slots.
These are [exact maxima for grouped lists](order-five-j.pdf#page=223)
with four prescribed tests in each earlier group. The
[extra requests](both_review.md#exact-maxima-for-grouped-lists)
can use both arguments and save them. For arbitrary lists these
are lower bounds from three slots on. The [cost of a given final list](order-five-j.pdf#page=223)
adds exactly to the earlier costs. Other families allow
[one to four calls per earlier group](order-five-j.pdf#page=226).
[No prescribed rows](order-five-j.pdf#page=229) are needed when
immediate turns under a guard in earlier groups go left.
With [both guard turns](order-five-j.pdf#page=235) and arbitrary
cores the [undelayed maximum](order-five-j.pdf#page=240) is
**5 · m! / 2 + 2** for these groups. With the [additional
tests](both_review.md#both-turns-after-the-guard) the lower
bounds at two through six slots are **7, 17, 65, 321, 1,927**.
These examples do not use the word decision.

**Exact answer when every slot ignores its right argument.**
The [sharp maximum](order-five-j.pdf#page=201) over solvable lists
is the sum of m! / (2j)! for 0 ≤ 2j < m. The first five values
are **1, 2, 9, 36, 185**. At three slots it takes thirteen requests
to force nine calls. The [maximum at size q](order-five-j.pdf#page=204)
gives every step. For [stable responses](order-five-j.pdf#page=200)
the answer is min(q, m!). These proofs do not depend on the word
decision. See the [example and checks](remaining_review.md#exact-cost-when-every-right-argument-is-ignored)
and the [earlier prefix review](prefix_review.md).
Adding a ground parameter realizes the
[same call minima in pure equations](order-five-j.pdf#page=353)
with one repeated unknown of order five.

**A shorter term can cost more.** In the [order-five example](order-five-j.pdf#page=91),
13 requests force seven simultaneous returns at the least depth of
three. A term of depth five needs only five returns, the minimum at
any depth. For [three of the requests](order-five-j.pdf#page=94),
the least peak falls from three to two to one at depths three, five
and seven. These counts keep distinct initial indices even when
later tests coincide. [Testing all three at the first level](basis_review.md#depth-and-simultaneous-returns-can-differ)
preserves every answer and raises the least peak to three.
See the [basis and cut review](basis_review.md).

**The least budget.** [Section 23.2](order-five-j.pdf#page=95)
tests a given budget without the word decision. It counts each
written child separately, even when several children give the same
state. Finding a sufficient budget for the whole type still uses
the earlier decision. In the [three-term comparison](order-five-j.pdf#page=98)
two collections cover all 13,184 accepted lists at the example type.
Both have worst cost five.
The deeper collection saves one return on exactly 512 lists.
The [budget review](least_review.md) gives the argument and tests.

The [list review](lists_review.md) checks both directions of the
decision given the earlier word results. Test for a closed inhabitant
at the original type. The packed type has none. A [direct example](order-five-j.pdf#page=88)
shows how two requests can each succeed and still have no common answer.

The [word decision](order-five-j.pdf#page=86) gives
both constructions. From an accepting diagram it builds one schedule
with a fresh binder for each call. The [receiver scope](order-five-j.pdf#page=65)
test applies even to a mark with no readings or charges.
From a legal schedule it builds a finite set of payment trees.
The [insertion](order-five-j.pdf#page=71) proof now asks
both copies to preserve any boundary position needed
later. Keeping it in just one can reverse the order on another reader.
The [copied word](order-five-j.pdf#page=87) shows why a cost can
survive even an empty cut. See the [decision review and tests](decision_review.md).

The [reduction to words](order-five-j.pdf#page=38) treats finite
witnesses. In [two nested scans](order-five-j.pdf#page=43) the
same local slot number and directions refer to different binders.
Using the wrong one loses a required answer. See the
[worked example](order-five-j.pdf#page=41) and
[reduction review](word_review.md).

**Earlier repair.** The [two earlier readings](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9#issuecomment-7876219025)
asked how one physical filling can work on every reader, and why one
new birth can lead in only one region. The revision traces each birth
separately. It keeps divided portions in their own orders and puts
the full leading group before every competing restart there.
Two independent Codex readers accepted the repair within their
[reviewed sections](supply_review.md).

**Proposed ordinary proof for review.** Sections 2–14 of the
paper reduce the problem to finite choices and repetitions on
ordered lists. Sections 15–22 propose a decision for the lists.
Section 23 gives the requested bound. For each unknown type A,
compute the finite set of requests, decide its subsets and take a
least-depth body for each maximal successful subset. With N tests,
branching at most M and maximum chosen depth H, **N M^H** rows
suffice across any cut. For an answer of depth h ≥ 1 on q distinct
initial requests, the new induction gives at most `q (M^(h−1) − 1)`
local returns. Decide the subsets before searching for terms.
[Section 23.4](order-five-j.pdf#page=352) realizes each test set as
one equation with the same declaration, also for the empty set.
This proves sharpness of the depth and the basis size under the
stated conventions.

**Proposed sufficient bound for J.** For a type A with l arrows,
[Theorem 46.1](order-five-j.pdf#page=471) gives **t₃₈₄(65 + 2l)**,
where t₀(x) = x and tᵢ₊₁(x) = 2^tᵢ(x). This bounds simultaneous
local returns across a cut, even across branches. It also bounds
total rows after identifying duplicate requests and the required
depth of a solution. The height stays fixed as the type grows.
The estimate is too large for practical search.

**How the new count works.** Track each obligation at its first
position on each piece of a word. Split the pieces into regions.
If different copies come first on different pieces, one comparison
can already be settled before working on the remaining pieces.
For a group read on k ≥ 1 pieces and a uniform bound r on final
regions per task, [Proposition 47.2](order-five-j.pdf#page=476)
uses at most **k! (2r)ᵏ⁻¹** representatives. This is a count of
representatives in the proof, separate from the total return budget.

**Read the supply argument.** Start with [one filling](order-five-j.pdf#page=448)
and [simultaneous supply](order-five-j.pdf#page=452).
At a [return](order-five-j.pdf#page=456) the suffix may come first
inside its own group on another reader. The [enclosing order](order-five-j.pdf#page=458)
puts that entire group after the requested supply there.
This matters for [first separation](order-five-j.pdf#page=473).
See the [two orders of three names](order-five-j.pdf#page=474)
and [why the representative can change](order-five-j.pdf#page=475).

The [binder test](supply_binders.py) checks 100 typed pairs and
rejects pooling the same slot number across distinct calls.
The [restart test](supply_restart.py) checks 53,192 competing readings.
Reversing the enclosing priority lets one physical birth lead twice.
The [two-return test](supply_nested.py) catches a surviving token
from the wrong call in all 48 faulty histories.
The [saved positions test](supply_layers.py) detects 123 wrong slot
answers if earlier charges are recomputed after a cut. The [recursive
test](supply_classes.py) checks a single choice of representative across
all relevant readers through 681 changes of the lists.

The [first-position test](physical_firsts.py) checks 1,920 scans
on 640 displays, including saved pieces, stops and invisible costs.
The [comparison test](threshold_rows.py) checks 818,828 choices
on 382 groups. Of 252 cases from the two physical examples, 48
needed finer regions for the comparison. The finite checks cannot
prove the uniform supply of those regions.

[Proof of payment](order-five-j.pdf#page=476) distinguishes two orders.
Each piece needs an earlier or equal mark to carry the comparison
through a join. At payment an earlier slot anywhere in the whole
word suffices. The [test through two changes](witness_cuts.py) checks
150,011 final prefixes from 3,600 original pairs of orders.
[Section 47.4](order-five-j.pdf#page=478) gives the limits of the tests.

**Earlier arguments.** [Theorem 41.1](order-five-j.pdf#page=444)
gives **t₅₁₂(65 + 2l)**. Both fixed heights use [Lemma 43.1](order-five-j.pdf#page=452).
The [earlier last phase](order-five-j.pdf#page=464) uses a different
recursion. [Section 45](order-five-j.pdf#page=467) gives the arithmetic.
The [test with two stops](phase_blocks.py) includes legal individual
choices that give the wrong result on four of five words. The
[return test](return_blocks.py) checks 225 orders and 2,025 comparisons
after a join. The [earlier comparison checks](one_count.py) include
480 small displays. The variable-height proof in Section 33 is separate.

**Two requests can require exactly 4f.** Here f is the worst cost
for one request at the given type. Taking the worst case over
types with that value of f, [Corollary 39.2](order-five-j.pdf#page=440)
matches the general upper bound for pairs. The sharp example
forces one call to split the requests into two branches. Each
branch still needs an answer. This and the next results are
ordinary arguments independent of the decision on words.

**When is a series of calls enough?** [Theorem 38.1](order-five-j.pdf#page=434)
gives a greedy test when no selector separates the erased inputs
and different groups use distinct written sources. Disjoint
sets of possible answering parameters force this last condition.
Otherwise two groups can need the very same occurrence.
See the [test and examples](gate_order.py).

**Exact costs for any number q of requests.** In the table of
[Section 39](order-five-j.pdf#page=437) each callback takes one
operation. A decision tree computes the optimum even when the
solution can nest calls. The worst finite cost is **f q(q+1)/2**
with [one exit](triangular_cost.py) and **f (q²+3q−2)/2** with
[several exits](route_cost.py). With several operations on one
callback, [Section 40](order-five-j.pdf#page=440) gives an exact
cost when the order is forced. In a second family nesting saves
an unbounded amount. The [smallest example](shared_slots.py)
lowers four to three.

**Why the choice of answer matters.** [Theorem 37.1](order-five-j.pdf#page=430)
gives six fixed requests and **one branch** with a successful answer
at every depth. From depth three on, no single substitution for
the locals of the displayed answer takes it to any other such cut.
Even independent replacements at each written use fail. Changing
one arm gives answers that do shorten this way. This rules out
one stopping rule. The starting list itself has a short solution.
See [typed checks](one_branch.py) and the earlier [different-branch
example](lags.md). The proof does not use the interval calculation.

**Sharp counts independent of the word proof.** [Theorem 34.1](order-five-j.pdf#page=419)
gives the exact worst cost f for one request. In a callback,
sort the slot arities from largest to smallest. Count one node,
then all arms, then all pairs of successive arms, down to the
last slot. Add the counts per global and take the maximum.
With l arrows in A, **(1+f)⁵ ≤ 4ˡ**, with sharp exponential rate.
The [tests](sharp_returns.py) include the forcing input. In the
general depth estimate one can replace M by 1+f. A callback with
four binary slots changes M from 109 to 16.

**An exact budget for every list size.** [Theorem 35.1](order-five-j.pdf#page=422)
takes one parameter with m callbacks, each receiving one operation
of any positive arity. With a spare, add the q largest weights
in the theorem. For m = 1, 2, 3, 4 the worst budgets over all q
are **2, 16, 102, 652**. These count the original request index.
The paper also gives the answer with indices forgotten, and the
pure variant with one extra ground argument always supplied
a miss. See the [weight calculator](listed_weights.py).

**Checking a budget.** [Theorem 36.1](order-five-j.pdf#page=424)
bounds the depth from q and a given k independently of all
arities. Each proof has at most q+k leaves carrying tests. After
redundant reads are removed, a local variable without a hit is
needed only at a fork. [The program](bounded_returns.py) searches
prepared lists at a chosen cap. It gives a term and its least
budget through the cap, `EMPTY_AT_CAP` or `UNKNOWN`. A separate
normalizer checks successes. A [direct implementation](budget_reference.py)
agrees on 59 small cases using the same input tables. The program
finds the exact costs four at one node and seven across branches
on the three-request example below. It does not set a general cap.
The [round calculation](least_budget.py) uses
[separately generated callback tables](least_tables.py) and checks
the same 59 cases. It can require one term to meet
[several list budgets](least_basis.py). A term must use the
[same source](least_review.md#one-source-for-a-common-term) on
inputs that agree after removing all sources. Its proof may use
different tests for each list.

**A direct count for every list at J.** Theorem 23.14 and Corollary
23.15 give a proposed primitive recursive bound, computed before
testing any payment tree. In the final diagram one call can pay
many parents. Put its keys earlier on every shared entry. A demand
for p points costs at most C(p+1) calls in that base calculation.
If F counts possible payment requests and v bounds placements per
call, **L = F + C(1 + vF)** bounds the size before substitution.
For m slots and template depth d, use D = d max(1,mL) and
E = 2^(D^L)−1, taking maxima as in the paper. At most **Q(M^E−1)**
local returns then suffice across any cut for Q requests, also in
the pure convention. This still depends on the word argument.
The [checks](return_bound.py) cover relative positions, sharing,
the arithmetic and depth after substitution on small examples.

**A number from the type alone.** [Theorem 33.1](order-five-j.pdf#page=415)
gives a shorter formula. Write `t_0(x) = x` and
`t_(i+1)(x) = 2^t_i(x)`. If A has l arrows, set x = 65 + 2l.
The proposed budget is **t_h(x)** with **h = t_4(l+1)**.
With m packed slots one can use **h = t_4(1 + min(l,2m))**.
This also bounds all rows after identifying duplicate initial
requests. The [calculator and checks](end_tokens.py) include a
smaller height depending only on the number of distinct shifts.

**What changed.** Record a successful stop at the end of its
own word. Keep that position when checking if an obligation
disappeared. A separate protected list distinguishes these
positions from usable gaps. This lets all calls between two
joins count as one interval. It replaces the separate scans
of [Section 13.3](order-five-j.pdf#page=35) in this version.
[Theorem 31.1](order-five-j.pdf#page=404) gives the earlier
[path estimate](path_height.py) using shared tests, and
[Theorem 28.1](order-five-j.pdf#page=387) an
[estimate](type_tower.py) without sharing. All three are too
large for practical enumeration.

**Inside the count.** In [Section 27](order-five-j.pdf#page=385)
each saved prefix ends between entries. A call can serve both
first and later payments. See the [comparison tests](slot_profiles.py).
[Section 29](order-five-j.pdf#page=394) tracks old prefixes by
[where each reading started](prefix_origins.py). A mark born in
the current interval still needs a separate test.
[Section 30](order-five-j.pdf#page=398) counts changes on the
readers that leave. In one two-reader calculation the
[upper estimate](first_label_bound.py) falls from 17,825,307,256,352
first labels to 2,720. [Theorem 30.2](order-five-j.pdf#page=401)
counts [whole words after the first step](active_words.py). With
two words of two pieces each, that changes the estimate from
25,872,752 to 3,576. These comparisons use abstract parameters.
All these proposed bounds rely on the proof in Sections 15–22.

**Two arbitrary requests.** [Theorem 32.1](order-five-j.pdf#page=407)
gives a short independent proof. A solution with a spare needs
at most **two parameter calls per path**. At most **4(M−1)** local
returns suffice across a cut, including after pure replacement.
The [examples](order-five-j.pdf#page=411) include one parameter
that needs two calls. A directed edge from t to u means one term
answers t and passes a fresh variable through on the erased u.
When the erased tuples cannot be told apart, one literal call
suffices for any such edge. If there are no edges at all, one
call suffices for any solvable list. The [finite checks](two_calls.py)
include 47,458 reduced endings for two nested calls and test
where a separate selector is needed.

**More requests.** [Theorem 32.9](order-five-j.pdf#page=412)
treats Q pairwise inseparable dark tuples with at most one
incoming edge per request. The search uses at most **(2Q−1)M**
rows at a node with a replacement step. The [conversion](order-five-j.pdf#page=413)
gives an explicit bound in the original rules. The [replacement
checks](mixed_gate.py) include a failure with two incoming edges.
Neither short proof needs the calculation on words.

**A direct bound without the word argument.** Section 6.3 treats
any list of Q requests agreeing after erasure and shifting at
parameters of orders three and four. Ground and first-order parameters
can vary freely. A solution needs at most one higher head along
each path with a spare. At most `Q(M−1)` local returns suffice across
any cut, also after removing the spare. See the [tests](one_class.py).
The proof also corrects the statement after the common-leaf lemma in
[the earlier draft](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/d91c4f6df4905858108d53cbf877e630227fefcb/experiments/closed_children_overnight/j_five/order-five-j.tex#L1451-L1454).
Within one full class two quiet projections at a slot always agree,
even under the binder. One request can still miss where another projects.

**Removing order-four inputs.** Sections 23.5–23.7 give a finite
test for removing all order-four parameters across sublists, later
levels and extra lower parameters. This gives a direct budget using
partitions of the requests. With a spare, two requests allow removal
of dark order-four inputs with a common dark upper bound inside.
With k the maximum lower arity or one, at most `Q(2k−1)` local returns
then suffice. When the order-four shifts agree and all sources can
be taken at order four, one order-four application per path suffices
with a spare. [Pure completion](order-five-j.pdf#page=358) can require
one more head. It adds no local returns. These results allow varying
order-three inputs.

**Where removal fails.** Section 24.2 fixes one dark order-four
parameter and its two supplies. They agree inside. For every k ≥ 1
a list of k+2 before requests needs that parameter even though every
proper sublist works without it. The exact peak is four local returns
at a node and `3k+4` across a cut. The first example needs seven.
The [checks](removal.py) compare two calculations on all 2,025
ordered pairs at the example callback type and test the family
at seven sizes. Neither this result nor removal uses the word argument.

**First pass.** Sections 2–8 give a smaller count independent of
the later word calculation. If the packed requests have r distinct
values after shifting inside, at most `r+(r−2)2^(r−1)+1` calls per path
need separate treatment for r ≥ 1. The first three bounds are 1, 3
and 8. Even equal shifts can need different tests under the binder.
See the [source and replay checks](origins.py). This count alone
does not bound the length of the intervening sequences.

**Counting only incomparable values.** Section 26 changes the test to
read the outer and fresh arguments together. If the dark values form
a chain, there are no failed tests. In general, on top of r strict
losses it suffices to count `|B|−1` failures for each set B of two or
more pairwise incomparable values. A graph on B can reduce this count.
The [terminal slot tests](terminal.py) identify exactly where omitting
the query loses a return under the binder. A [four-slot pair](address_budget.py)
needs the fresh arguments for the given split. After changing one
return, even the [two-vector test](paired_query.py) fails. Both lists
have a different solution. Recompute later costs for this variant
before choosing a smaller final budget.

**Separate results.** Section 24 gives a family with exactly
`k³−1` local returns across a cut for `2k−1` initial requests,
under the specified list rules. See [cut checks](cut_peak.py)
and the [earlier one-node count](sharp.md). Section 25 reduces every
pure one-atom target with closed arguments at every depth to tests at J.
For a nonterminal target, each subset of the [marked paths](closed_paths.md)
can fail on its own closed pure candidate, even for repeated identical
children. See the
[typed tests](closed_paths.py) and [failure patterns](marked_patterns.py).
Both arguments are independent of the proposed decision on words.
Their use to locate the first hard order for these targets depends
on the decision.

**Review scope.** The [reduction review](word_review.md) covers the
passage between terms and finite schedules. The [decision review](decision_review.md)
covers the finite calculation for those schedules. The
[list review](lists_review.md) checks how those results decide a
common answer for one unknown. The [basis review](basis_review.md)
checks how that decision gives a bound for each type. The
[budget review](least_review.md) checks how to minimize it under
the stated rules. The [prefix review](prefix_review.md) covers the
different cost of the repeated parameter. The [supply review](supply_review.md)
covers selected steps in the later count. The [remaining checks](remaining_review.md)
cover the later sections and the proof steps they use.
The draft uses the project's
[projection decision](../../../formal/CellDecision.lean#L50) based on
Vincent Padovani's work. It does not use Stirling's size argument.
Takeshi Tsukada proved general fifth-order undecidability. These
fixed-target results would leave that theorem unchanged.

Use Tectonic 0.17.0 in this directory. The source includes its
bibliography and needs no other local files.

```sh
SOURCE_DATE_EPOCH=1797724800 TZ=UTC RAYON_NUM_THREADS=1 \
  tectonic --untrusted -Z deterministic-mode --reruns 2 order-five-j.tex
python3 -B word_replay.py
python3 -B word_roundtrip.py
python3 -B word_blocks.py
python3 -B word_sites.py
python3 -B decision_keys.py
python3 -B decision_parts.py
python3 -B decision_trees.py
python3 -B decision_exits.py
python3 -B decision_insert.py
python3 -B decision_trace.py
python3 -B decision_scope.py
python3 -B lists_prepare.py
python3 -B lists_fields.py
python3 -B lists_replay.py
python3 -B lists_menus.py
python3 -B basis_checks.py
python3 -B basis_five.py
python3 -B basis_cost.py
python3 -B basis_budget.py
python3 -B least_checks.py
python3 -B least_basis.py
python3 -B least_compare.py
python3 -B prefix_move.py
python3 -B prefix_three.py
python3 -B prefix_four.py
python3 -B prefix_sharing.py
python3 -B left_orders.py
python3 -B left_landmarks.py
python3 -B equation_roundtrip.py
python3 -B prefix_equation.py
python3 -B completion_checks.py
python3 -B first_trigger.py
python3 -B marked_patterns.py
python3 -B palette_stages.py
python3 -B graft_records.py
python3 -B child_cuts.py
python3 -B retained_roots.py
python3 -B prefix_boundary.py
python3 -B prefix_checks.py
python3 -B supply_binders.py
python3 -B supply_restart.py
python3 -B supply_nested.py
python3 -B supply_layers.py
python3 -B supply_classes.py
python3 -B physical_firsts.py
python3 -B witness_cuts.py
python3 -B threshold_rows.py
python3 -B threshold_rows.py '(((o -> o -> o) -> (o -> o -> o) -> (o -> o -> o) -> (o -> o -> o) -> o) -> o) -> o'
python3 -B one_count.py
python3 -B one_count.py '(((o -> o -> o) -> (o -> o -> o) -> (o -> o -> o) -> (o -> o -> o) -> o) -> o) -> o'
python3 -B phase_blocks.py
python3 -B return_blocks.py
python3 -B bounded_returns.py
python3 -B budget_reference.py
python3 -B one_branch.py
python3 -B gate_order.py
python3 -B triangular_cost.py
python3 -B route_cost.py
python3 -B shared_slots.py
python3 -B sharp_returns.py
python3 -B listed_weights.py
python3 -B origins.py
python3 -B one_class.py
python3 -B removal.py
python3 -B return_bound.py
python3 -B cut_peak.py
python3 -B closed_paths.py
python3 -B terminal.py
python3 -B paired_query.py
python3 -B address_budget.py
python3 -B slot_profiles.py
python3 -B type_tower.py
python3 -B prefix_origins.py
python3 -B first_label_bound.py
python3 -B first_label_bound.py 2 2 2 1 1 1 1 1
python3 -B active_words.py
python3 -B active_words.py 2 2 2 1 1 1 1 1 2
python3 -B two_calls.py
python3 -B mixed_gate.py
python3 -B path_height.py
python3 -B path_height.py '(((o -> o -> o) -> (o -> o -> o) -> (o -> o -> o) -> (o -> o -> o) -> o) -> o) -> o' --q 2 --r 2
python3 -B end_tokens.py
python3 -B end_tokens.py '(((o -> o -> o) -> (o -> o -> o) -> (o -> o -> o) -> (o -> o -> o) -> o) -> o) -> o' --r 2
```

The last command gives order 5, size 29, five packed slots and
the uniform expression `t_h(93)` for `h = t_4(11)`. Here M = 109.
For two distinct shifts the height is 8,480. With just two
requests the much shorter bound of Section 32 applies.
The experiments test parts of the proof.
For the same type, `threshold_rows.py` gives `t_384(93)` and
`one_count.py` gives the earlier `t_512(93)`. [Section 45.3](order-five-j.pdf#page=470),
[Section 47.4](order-five-j.pdf#page=478) and [Section 48](order-five-j.pdf#page=479)
give the scope.

For a prepared list, run this example from the same directory.
Here `g` is the free observer and the unknown takes one parameter
of its type. A cap of zero excludes the list. At one the program
builds a pure witness. The Python files need [the typed normalizer](../check.py).

```sh
python3 -B - <<'PY'
from bounded_returns import BEFORE, G, g, run
for k in (0, 1):
    r = run([G], [(BEFORE, [g])], k, pure=True)
    print(k, r.status, r.minimum)
PY
```

This does not implement preparation of general equations. For the original derivation
see [the two passes](two_pass.md), [stopping words](cut_bound.md)
and the [three corrections](two_pass.md#7-checks-and-review-questions).
The paper consolidates these steps and takes precedence over the
earlier notes where their hypotheses differ.

## Earlier steps

The scope and open questions below refer to each earlier step.

**A test on the packed input alone.**
[The first probe](packed_heads.md) is empty on all
unbounded heads needed after taking the single prefix
and choosing the restart preferences. This removes
the separate empty-probe assumption in this form.
[One compatible slot](packed_heads.md#2-restart-and-the-designated-copy)
can also separate before requests. The [remaining
Exit case](packed_heads.md#4-a-remaining-pattern)
is still open in this argument.

**Stops inside ordinary calls.**
[The sufficient return bound](cut_bound.md) now permits
ordinary stops with arbitrary emissions at an index.
[A copy can replace the end](cut_copies.md) on one word
and lose the whole region on another. [The count](cut_orders.md)
uses a repeated gap only when it contains every relevant
end. The Exit and empty-probe conditions remain.
See [the exact scope](cut_bound.md#1-statement-and-hypotheses)
and [the checks](cut_bound.md#6-checks).

**Several passing intervals, with no bound on the gaps between them.**
[The diagram estimate](diagram_readings.md) uses the
possible orders of the input instead of its length.
[Carrying earlier payments](successive.md) gives a
computable sufficient return bound through the bounded
tree. It still requires the Exit, passing and empty-probe
conditions. See [the exact scope](successive.md#1-scope)
and [the comparison tests](successive.md#8-checks).

**Passing intervals with any number of readings.**
[The return bound](many_readings.md) uses the first
position of a cut on each word, even when different
copies supply it. A smaller comparison can replace
each chosen mark by an earlier one. The proof needs
a bound on entry gaps, pass throughout the interval,
and the stated Exit and empty-probe conditions.
See the [three-word example](many_readings.md#8-three-word-example-and-checks)
and the [recurrence](many_readings.md#6-an-effective-recurrence).

**Two readings per mark with any number of other words.**
[The count](outside_words.md) now allows a gap to be
read also on words where a direct replay would change
the order. [Supplying the other words](copy_regions.md)
uses independently ordered copies of whole regions.
This requires passing and a bound on all entry gaps,
besides the conditions on the syntax reduction.
See [the ordering checks](copy_regions.md#7-checks)
and [the counting checks](outside_words.md#5-checks).

**Arbitrary nesting on two ordered words.**
[Replaying a suffix](suffix_copies.md) removes the
width hypothesis for passing intervals with two
ordered words, or [the stated reader restrictions](suffix_copies.md#1-scope).
The bound depends on the starting gaps. The Exit
and empty-probe conditions still apply. See the
[checks and the extra-reader obstruction](suffix_copies.md#7-checks-and-an-extra-reader).

**Unboundedly many demands inside one insertion.**
[Combining payments across copies](early_axes.md)
allows arbitrary depth when different readings of
a single shared mark come from separate placements
in a bounded list of entry gaps. The proof also
allows a width bound on just the readings tied
in one placement. It uses [word orders saved at
interval exits](saved_words.md) to follow further
payments across intervals. See the [hypotheses](early_axes.md#1-scope-and-ties)
and [remaining cases](early_axes.md#6-controls-and-limit).

**A bound with several readers of the same obligation.**
[Interleaving copies](order_copies.md) and
[moving whole insertions at exit](move_copies.md)
work when the triggers of shared marks come from
boundedly many entry gaps. The positions in a gap
are unbounded. The proof allows conflicting orders
and retains the Exit and empty-probe assumptions.

**Two words can require many first payers.**
[The least count is N](payment_width.md) on growing
starting words, even with two fixed passing tables
and one initial mark. This leaves a bound depending
on the input open.

**Unbounded chains with changing readers.**
[First payers and further payments](payment_roots.md)
give a computable sufficient return bound if every
ordinary mark starts on at most one ordered word.
This permits arbitrary slot orders and changes of
reader. It retains the Exit and empty-probe conditions.
The general bound at J remains open.

**Some cyclic chains can be shortened.**
[Two reductions](payment_cycles.md) let a later payer
take over, sometimes after combining parts of two calls.
They give a finite sufficient test allowing cycles.
[Two fixed tables](payment_cycles.md#6-how-far-the-positions-can-matter)
need exactly n−1 links on growing input words. This
lower bound concerns the word problem.

**A bound from the length of payment chains.**
[One prefix per paying slot](payment_tracks.md)
tests any number of debts together. [Counting chains](payment_depth.md)
reduces the remaining payment question to a bound
on chains *within* an interval. The acyclic test
suffices even when a needed position lies outside
the call that created the debt. [Two equal profiles](payment_depth.md#example-requiring-different-plans)
can still need distinct later payers. The unrestricted
bound remains open.

**Arbitrary orders and emissions at stops.**
[Selections at the end of an interval](end_calls.md)
give a computable sufficient bound when the new
debts pass a finite test. The test uses a saved
piece after each placement, even one that stops.
See the [example with opposing orders](end_calls.md#one-control-combining-the-effects)
and the [limits](end_calls.md#7-consequence-and-limits).
The general bound at J remains open.

**One payment with different routes to its readers.**
[Advancing prefixes](prefix_payments.md) extends
the bound using integer positions. It allows
earlier gaps before a guard if a finite test
can supply the payment by repeating calls.
The [two-track control](prefix_payments.md#different-routes-to-the-same-payment)
uses different intermediate steps to put the
same index early on both tracks. A failed
test gives no negative matching verdict.

**A limit of making independent copies.**
[Three tests](two_orders.md) rule out
always separating two positions by extra
calls. Every pair has a short witness.
The proof uses an inclusion between the sets
of letters read in opposite orders. It
leaves open other ways to keep a shared gap.

**When one call cannot locate a gap.**
[A local problem on the selected positions](local_calls.md)
tests whether extra calls can supply independent copies
of a gap. This gives a sufficient return bound with
arbitrary stops on the stated class. The
[mixed example](local_calls.md#5-several-positions-at-one-slot)
can be handled with two extra calls despite the
absence of a selector. The general question remains.

**A bound allowing a shared gap in unrelated places.**
[Integer positions through joins and cuts](integer_joins.md)
give a computable sufficient bound at J under the
Exit and local emission tests. An [order-five
example](integer_joins.md#7-a-placement-the-selector-cannot-handle)
has two unrelated parents and no selector.
The result has separate limits at earlier costs
and at stops that produce new names.

**Passing calls without a selector.**
[Integer positions](integer_points.md)
give a decision test for one interval where a
gap can come from several unrelated places.
Coverage uses the stated order and guard
conditions. The proof uses the tree automata
of Demri and Quaas.

**Locating a shared site.**
[Two copies of a call](locate_site.md)
can distinguish the first uses of one slot
at different positions. The return bound
now permits crossing sites with no readings
confined to U, or with the stated selector.
An [earlier slot](locate_site.md#a-miss-under-g-and-an-earlier-answer)
can answer even when that slot is missed
under g. Exit and some mixed cases remain.

**A return bound for simultaneous choices.**
[The order-five argument](bounded_choices.md)
gives a sufficient computable bound under the
Exit and single-parent tests. It allows repeated
stops and an unbounded number of debts, with
one binder meeting all readings of a required
choice. [Two equal lists of indices](bounded_choices.md#one-site-from-different-places)
can still fail the second test. The unrestricted
bound at J remains open in this work.

**From one interval to several children.**
[Joining the words](word_joins.md) gives
a decision for a finite tree of the intervals
below, with support checks after shared fillings.
Some lists can be kept as sets.
The transfer to order five is given above.

**One final tuple for every outstanding debt.**
[Shared positions](shared_positions.md) gives
a backwards test through arbitrarily many stops
under a condition on where new gaps are made.
It lets one final test use the same positions
for every unpaid debt. The condition on gaps applies
to the ordered tracks of an ordinary operation.

**A decision for one interval of choices.**
[Paying one mark at a time](separate_payments.md)
handles arbitrarily many simultaneous debts in
a passing interval with the stated block test.
The proof still compares all tracks of one
debt together. The new calculation above
handles a bounded tree of joins.

**A word problem for repeated choices.**
[One direction per input](choice_words.md)
replaces each long run of calls by word
operations under the stated Exit condition.
One binding can meet several deadlines. The
number of bindings is still unbounded. This
also [corrects the Exit split](paid_path.md#exits).
A visit to the other arm can come after
the first visit to the winning arm.

**Which inputs need the same reply?** [A test on earlier
choices](reply_inputs.md) keeps only the inputs that
need the same change of arm. It handles the five-input
cycle below even with [an extra input changing the
first choice](reply_inputs.md#five-inputs). A [six-input example](reply_inputs.md#six-inputs)
still has a cycle even though it has a solution.

**An order on the before inputs.** [Recovering choices](choice_order.md)
gives a sufficient bound without restricting the order of
inside readings when the graph is acyclic and the Exit test
passes. The [examples](choice_order.md#5-opposite-orders-and-a-cycle)
include opposite orders handled by the more precise reply
test, and a cycle that defeats the order test.

**A shorter saved path when an earlier choice is missing.**
[How far to save a path](paid_path.md) gives a sufficient
bound with arbitrary arities under finite tests on exits
and on the order of prior checks. In a [six-request example](paid_path.md#7-two-possible-lengths)
two inputs cannot be told apart on the globals. Requiring
the longer path on both gives two tests that no term
can answer together. The shorter path suffices.

**Several branching slots and an arbitrary number of inputs.**
[Reading a specified branch](first_child.md) gives a computable
sufficient bound when each global binding branching slots takes
one callback and passes the test in section 1. Only the inputs with possible
departures need to be distinguished at that global. In
particular one exceptional input per global is allowed,
with arbitrary supplies there. The [examples](first_child.md#7-two-positions-using-the-same-binary-slot)
include two opposite uses of the same slot.

**A final argument needed only on B.**
[The endpoint test](b_only.md) gives a computable
sufficient bound without final coverage. It keeps
the other linked tree conditions and checks a
further finite implication at constant hits.
[Two instances](b_only.md#6-three-four-row-examples)
differ at just one inside call. One needs one
block. The other has no solution.

**Several links for a single choice.** [The linked
trees argument](linked_trees.md) allows functional
links and final arguments. It gives a sufficient
return bound for two before inputs under the root,
chain, comparison and final coverage tests.
[One line at a time](one_line.md) handles the
order of several links read by one projection.
In [a four-row family](linked_trees.md#6-reversing-two-calls-changes-the-answer)
reversing two calls changes the answer for all
witnesses.

**When the choice itself needs a link on A.**
[Paying for a shared choice in time](link_deadlines.md)
gives a sufficient bound with one distinct link read
per A projection and the stated first-order inputs.
The [order test](ordered_events.md) compares the
positions of tests separately from the order of calls.
In a four-row example a unary test must run before a
choice even though it would fail on B.

**Counting positions inside the argument trees.**
[First reads in a tree](branch_sites.md) gives a
return bound when the final test and the links
can themselves take functions. It permits calls
inside arguments to the same function. The proof
still needs specific before forms and a comparison
between the inside inputs and one before input.

**Several linked arguments in one call.** A [finite
comparison](slot_graph.md) with one before input gives a
decision and a sufficient return bound for a larger
family. The supplied inside terms may copy their argument
and use p. One six-row example needs three calls.

**Several choices and missing calls.** [The graph of
remaining choices](mask_graph.md) gives a decision,
an exact least chain length and a computable return
bound for any nonempty list of the indicated calls.
The final tests can have arbitrary first-order trees.
In one example four unary positions need five calls.

**A shortest path with opposite orders.** For the
[parameter family in the distance argument](distance.md)
the shortest distance d is exactly the least length
of the chain to F. Every witness needs at least d
simultaneous local returns. One uses at most
`2 + r 2^d` at each node for r inside inputs.
Four requests suffice to force arbitrarily large d
as the arity at F grows. No readings of the witness
are prescribed.

**Checking a saved choice earlier.**
[An earlier check](early_check.md) gives a sufficient
return bound with two before erasures under a finite
test. On an alternating family one history rule
creates a label at every step. Checking each input
at its own earlier unary takes at most four labels
and five placements.

**Different requirements at a shared arm.**
[The component argument](components.md) gives a
sufficient return bound with two before erasures
under a finite test. It allows one input to require
an earlier choice at an arm where another needs none.
Only dependencies on cycles need the inheritance check.

**Rechecking the same slots in different orders.**
[A simultaneous comparison](simultaneous.md) gives a
computable sufficient return bound with two before
erasures under a finite graph test. It handles two
opposite orders leading to the same arm. Cycles of
precedence among the slots are allowed.

**The exact number of returns for two fixed readings.**
[Counting the cut](return_count.md) gives a least total of
k + 2^k − 1 simultaneous local rows using the single-source
rules with equal rows identified. Discarding weaker rows
there gives 2k. One added unary check changes the least
total to two. This fixes the readings in the first two
counts. The input itself has a short solution.

**Limits of keeping the same readings.**
[Two opposite orders](opposite_cut.md) give an exact minimum
on first-order storage with prescribed readings. Five fixed
rows force k branching functions together at a specified cut.
Inserting one unary check per word brings the cost down to one.
[An alternating chain](alternating.md) needs a fresh branching
function at every step even with coordinated changes to all
links. One moving function suffices there. Neither counts
the least simultaneous returns for the input.

**Replaying a test when its prerequisites pass.**
[The dependency argument](forest.md) gives a
bound with two before erasures and any inside
count under a finite condition. It uses no initial
saved choices. The sets of inputs that survive
on the two arms can overlap. A well-quasi-order
bounds the number of choices stored.

**Reusing the joint call on a new return.**
[Rechecking an earlier choice](recheck.md) removes
the extra quiet assumption below. Two initial
conditional choices suffice for two before erasures
and two groups of inside inputs, allowing arbitrary
other supplies. Their availability remains a condition.

**When both groups use the same arm.**
[Two conditional choices](anchors.md) give a bound
for two before erasures and two groups of inside
inputs under two finite hypotheses. They allow
arbitrary probe orders and late use of older variables.
A fixed global selector provably fails in one example.

**Changing the order in both directions.**
[Waiting for a particular arm](arm_monitor.md)
gives a return bound at J with two before erasures
and arbitrary inside count under a finite test.
There is a three-call example with alternating
dependencies. Sharing the same arm can defeat the test.

**When two inputs need the same unary slot.**
[Comparing older variables](ordered_tags.md) gives a
bound for two before erasures and two groups of inside
inputs, with at most one unary in the continuing
callback and two finite conditions. One group can
read a branching slot before that unary while the
other reads it after. Opposite demands across calls
can still defeat the priority test.

**Paying only through the prefix that can be read.**
[Prefix costs](prefix_cost.md) remove the requirement
to reach the active callback with its siblings missed.
This also handles the previous two-slot scan failure.
Sharing an earlier unary can still defeat the new test.

**Any number of distinguishable inside inputs.** With two
before erasures, [a choice on each subset](vectors.md)
bounds simultaneous returns under a finite test on
the supplies. A later branch may read an older choice
which the first branch never consulted. The test can
still fail on one binary and one unary slot.

**A choice on some returns.** For two before erasures
and two sets of inside inputs, [domains of earlier
choices](domains.md) allow a unary slot to miss before.
Three inside tests suffice. The argument gives a
finite bound by keeping both earlier directions after
the first change. It includes a case where no choice
works on a whole set of returns.

**Two distinguishable sets of inside inputs.** At J with
two before erasures, [a choice for each set](individual.md)
gives a return bound under two finite tests on the
supplied functions. This allows any two inside inputs
when those tests pass. The example needs a choice
which no fixed global expression can give.

**At `J = λg.g (λx.x)`, [saving only through the first
branching slot](short_save.md) gives a return bound for two
erased before inputs when no pair of erased initial inside
inputs can return opposite holes.** This allows arbitrary
callbacks, slot arities and numbers of requests. There is
no separation test between the two sets of inputs.

**At the same target, [two slots per branching
callback](diagonal.md) now have a computable return bound
with arbitrary supplies and request counts.** Each
parameter binding a branching slot must take one
callback with at most two slots in total. Both slots
can branch and have different arities. This covers
all 285 productive binary and unary tables together.
[A second slot chosen by the first arm](routes.md)
extends this to arbitrarily many slots under a finite
restriction test. [Three slots and a return under g](routes.md#6-why-the-test-matters)
explain why the direct extension can lose the bound
variable. [Testing the unary prefix](prefix_unaries.md)
repairs that failure for one branching slot and any
number of unaries under a separate word test.
[Three demands on one unary](asymmetric.md) defeat
that particular choice of auxiliary. Saving a different
vector gives a bound for arbitrary mixtures of the
displayed supplies, even with opposite choices of f
under g. [Replaying one arm](arm_tags.md) gives a
separate test for arbitrary unary words, including
answers that stop at different positions. In the
[24-supply family](arm_tags.md#7-example-and-limit)
the direct replay and the saved unary each cover
cases missed by the other. [Taking the whole outer answer
at the first departure](first_exit.md) covers both examples
where an arm grows under g, with arbitrarily many slots
under a path test. If the first departure itself occurs
under g the double call can fail. [An earlier arm](previous_arm.md)
can choose between the two replies. This handles both
departures together under a further test. One reflected
example prevents the required common reply. [Recovering
the common tree](common_arm.md) handles that example
as well when the first arm passes a probe test.
[Remembering the earlier test](saved_test.md) handles
supplies that can miss as well as change direction.
It gives a bound when the dependencies between
saved choices have no cycle and the all-main test passes.
[Using a variable still read before g](visible.md)
handles cycles as well under a new finite test. With
one T it allows any number of A′ requests.
[Answering a return with the fresh unary](turnaround.md)
removes the one-T limit in that family and allows both
reflections. Two further supplies need incompatible replies.
[Two before inputs that cannot return opposite holes](union_probe.md)
give a return bound with **arbitrary inside inputs**,
callback counts and slot arities. A [three-input
example](union_probe.md#6-two-checks-and-a-limit) shows
where this proof needs another step.
[Several callbacks](siblings.md) can use a common
saved block even when the other arguments change a miss
to a hit. [Changing the other arguments at storage](outer_siblings.md)
also handles a change to a projection. With two erased
before inputs the displayed type family allows any
number of separate one-slot callbacks beside a larger
callback with one branching slot.
[The first different slot](first_difference.md) gives
a separate test for any number of before and inside inputs.
Conflicting directions may be chosen when the paths before
g differ before either recorded word ends.
[Reading the same older variable](common_need.md)
gives a different bound with two erased before inputs
when the other callbacks bind many slots. This uses a
test of when a name can still pass on inside inputs.
The unrestricted case remains open.
[One repeated call and a final binary tree](uniform.md)
reduce the full question to the least required prefix length
for one productive parameter with m binary slots. This gives
an equivalent bound to seek. [Restarting a callback](retry.md)
handles arbitrary arities and numbers of callbacks when
no two requests can first use a slot under g with conflicting
projections. Every retained branching slot in a least-price
extended answer must face an actual conflict there.
[Changing the answer at the first loss](older.md) removes
the source condition in the [earlier count](late.md).
The test on reads alone gives a bound for arbitrary
arities and callback counts. It permits **251 of 285**
productive binary and unary tables together, including
all eight missed by the next test.
[Four fixed requests](lost.md) show why that proof needs
to follow the reads. With [six ordered tests](mirrors.md),
even changing every side term can leave an unbounded
count when the main expression is fixed.
[Testing the first slot and saving a pair](filtering.md)
gives a bound with arbitrary request counts and two
positive slot arities under a probe test on the supplies.
This permits lists from **277 of 285** productive
binary and unary tables in any combination. It
includes all 170 with a forced change of direction.
[Two slots and a callback starting with g](bare.md)
give a bound with **any number of before requests**
if one slot need never pass the bound x at this
start. The argument permits several callbacks,
different positive arities and arbitrary inside inputs.
[Two before requests with arbitrary inside inputs](duo.md)
now have a bound when each global that binds a branching
slot takes one callback with just one such slot. The
slot may have any arity. [Two branching slots](twoslots.md)
are also covered when they are the only slots of
that callback. The two arities may be different.
[Opposite choices at one written use](sites.md) give a
bound even with conflicting projections if the erased
before inputs involved in conflicts read paths. The
original inside inputs are unrestricted.
[Testing the callback on projections](samples.md) gives a
bound of n order-four sites for n requests in an
extended language, for lists passing a
finite inside test with multiple callbacks and slots.
[At most three different erased inputs](three_inputs.md)
now have a computable bound. This includes any three prepared
requests, with arbitrary supplies and conflicting projections.
[One branching slot](anchor.md) gives
a computable bound for lists drawn from 229 of the 285 dark
productive tables with one binary and one unary slot. With
three basic supplies present, the other 56 prevent every
replacement of the indicated form.
[Two rules at one call](mixture.md) give a
bound that allows forced changes of branch and missed
binary slots on different requests. [An extra outer call](ray.md) handles a single
callback per order-four parameter with arbitrary slot arities
and arbitrary inside inputs. It requires a finite test for
projection disagreements within each before request.
[Four small probes](catalogue.md) decide that condition for
one binary and one unary slot. [A family of callbacks](support.md)
shows why extra calls alone cannot keep one common projection
pattern for all the inside tests of a fixed continuation.
[One common erasure before](common.md) gives a
computable sufficient bound against arbitrary inside inputs.
This includes one before test. [Different erasures](colours.md)
are covered under a finite test on the new slots, automatically
for any number of callbacks with only unary and ground slots.
[Saving older selectors](cache.md) also covers a family with
conflicting projections and a miss, even with repeated restarts.
[Comparing a return with its origin](aligned.md) removes the
limit on how many requests can use the same restart index.
[Combining two readings](merge.md) allows chains of restarts
and the same index in a direct call and a restart.
Two simultaneous tests at J have a stopping argument.
For a different target, the two closed tests of
[issue 7](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/7)
have a decision argument for the full input format.

These are ordinary mathematical arguments for independent review
on a worker branch for [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).
The Python checks are bounded. The [reduction](word_review.md),
[decision](decision_review.md), [list](lists_review.md) and
[supply](supply_review.md) reviews cover selected arguments only.
No Lean verification or integration of
these results is claimed. Use one atom
of order one, arrows of order `max(1+domain order, range order)`
and αβη equality. A witness may use its formal parameters arbitrarily often.
Input occurrences and equality tests are counted separately.

## What to read first

| Question | Draft result and principal check |
|---|---|
| Two closed applications `Z F = a` and `Z G = cⁿ a` with supplies over a,c through order four | [Decision for every input n](powers.md), including zero and one. Check the repeated-slot accounting and the simultaneous induction on size and row count. [Program](powers.py) |
| An older variable read by the other arguments | [Sharing an earlier choice](common_need.md) handles variable siblings even when the fixed sibling test fails. [Checks](common_need.py) include four inputs and a later loss. |
| A choice made by the written argument | [The first different slot](first_difference.md) handles multiple large callbacks under a test on early paths. [Checks](first_difference.py) cover 1,994 ordered pairs of incomparable words and a limit on three inputs. |
| A larger callback and any number of one-slot callbacks | [Fixed arguments at storage](outer_siblings.md) and [a factored projection](outer_siblings.md#2-a-projection-with-a-unary-guard). [Checks](outer_siblings.py) include 226,366 reuse comparisons. |
| Calls with several arguments | [Test the fresh constant first](siblings.md) when other callbacks can change an inside answer. [Checks](siblings.py) include the failure when another argument enables a projection. |
| An older choice needed on an early unary | [Paying through the reached prefix](prefix_cost.md) includes an input which misses even at a constant callback with bottom siblings. [Checks](prefix_cost.py) cover preliminary probes and changing domains. |
| Many distinguishable inside inputs and a later dependency | [Vectors of directions](vectors.md) use separate records per subset. [Checks](vectors.py) include 130,052 comparisons, five typed requests and a failed certificate. |
| A choice that works on only some returns | [Domains](domains.md) permit missing unary identities. [Checks](domains.py) include two generations of choices and 16,900 order tests. |
| Two sets of inside inputs with a separation between them allowed | [A choice for each set](individual.md) with two finite conditions on calls. [Checks](individual.py) cover an earlier miss, a ternary slot and 55,968 comparisons with two saved blocks. |
| Two erased before inputs, no separation among erased initial inside inputs | [Save a longer path and reuse its first choice](short_save.md). [Checks](short_save.py) include two calls, a failed longer reuse and 33,328 reuse comparisons. |
| Two erased before inputs with no separating query, any inside inputs | [Union of erased trees](union_probe.md) handles multiple callbacks and arbitrary slots. [Checks](union_probe.py) include 63,504 pairs and a third input needing the same variable under g. |
| When the other arm uses a letter hidden by g | [Answer the return](turnaround.md). All 26 displayed supplies can occur together, with repetitions. [Checks](turnaround.py) include 1,672 successful applications and two controls. |
| When the earlier test can fail in both directions | [Read a visible older variable](visible.md). A finite graph tracks which requests can still be told apart. [Checks](visible.py) include a three-call example and two failed alternatives. |
| When an earlier branching slot can miss | [Use the test that succeeded there](saved_test.md). A graph bounds the number of replacements. [Checks](saved_test.py) include a failure after an intervening call. |
| When a pruning hides the saved stop | [Restore the older choices](common_arm.md). The reflected examples now pass together. [Checks](common_arm.py) include retaining and dropping an older raw selector. |
| When departures before and below g occur together | [Choose using a previous arm](previous_arm.md). One raw slot per pattern of early choices and a limit on the common reply. [Program](previous_arm.py) |
| When another branch is taken before g | [First departure](first_exit.md). A split with arbitrarily many slots and no need to predict how far a return will go. [Checks](first_exit.py) include two returns through the first arm and five losses below g. |
| When the saved arm has to pass more letters on a later call | [Save through the last visited position](arm_tags.md). Check the longer tests on early stops, re-entry through a different arm and the failure with growth under g. [Program](arm_tags.py) |
| When one unary is needed before f, after f and first under g | [Let the saved unary answer first](asymmetric.md). A family of computable bounds and a three-row obstruction to the earlier requirements. [Checks](asymmetric.py) |
| One branching slot with any number of unaries | [Test a unary by plugging a constant into the branching slot](prefix_unaries.md). Check first use under g, the two copies at a change of direction and reuse with shorter prefixes. [Checks](prefix_unaries.py) |
| Many slots with one more slot used per first arm | [Restriction test and count](routes.md). Every arm can be essential even when only two slots are supplied on each call. [Checks](routes.py) |
| Two slots with no probe condition | [Use the direct probe only when the saved and fresh projections differ](diagonal.md). Check the case where just one alternative needs g, the literal variant and the sufficient lists at a repeat. [Checks](diagonal.py) |
| Two ground tests at J | [Decision for fixed supplies](two.md). This includes two equations with one occurrence each under the stated normalization. Check how different local returns are merged. [Program](two.py) |
| At most three erased inputs, any number of requests | [Moving a before class inside](three_inputs.md) allows conflicting projections and separated inside inputs. [Checks](three_inputs.py) |
| Can the extra source test below be dropped? | [A bound on older variables at the first loss](older.md) removes it by changing the witness. [Checks](older.py) cover quiet choices after pruning, two-site moves and all pairs of quiet assignments in the example through five steps. |
| Can every conflict be counted at the first decrease? | [Fixed requests](lost.md) lose one per call without a possible earlier move. [Forcing different names](mirrors.md) survives arbitrary changes to side terms. Moving the tests to the terminal avoids the lower bound. [Checks](lost.py) and [ordered tests](mirrors.py) |
| Opposite choices made only under g | [Counting at the last conflict](late.md) permits 251 of the 285 productive binary and unary tables for the read test, including all eight missed by the next probe. This first proof also tests sources or paths. [Checks](late.py) include unboundedly many incomparable sites in longer solutions of one fixed list. |
| Two slots per callback, both possibly branching, one callback per higher parameter | [Test whether the second slot also works alone](filtering.md) for a bound with any number of requests. [Checks](filtering.py) include saving once for two calls in either order and three simplifications that lose hits. |
| Two slots and any number of requests | [Using a probe after the first slot](bare.md) works if one slot is never required at a leading g. [Checks](bare.py) include two products at J and the cases lost in each orientation. |
| Two before requests, any inside requests, two branching slots alone | [A fresh test before the saved selector](twoslots.md) handles the obstruction below. [Checks](twoslots.py) include a loss on removing that test. |
| Two before requests, arbitrary inside requests, one branching slot in a single callback | [Choosing between restarting and saving](duo.md) has no restriction on supplies. [Checks](duo.py) include a two-slot obstruction to the local alternatives. |
| Two before requests and one inside request | [Replaying one word](outsider.md) needs no agreement assumption. At the cut with two separable inside inputs, at most 14 inside tests suffice in the template. [Checks](outsider.py) |
| Three initial requests with no separation between dark inputs | [A common tree with at most two splits](forks.md) permits conflicting projections. [Checks](forks.py) |
| Three initial requests with compatible before projections | [A computable bound allowing either level](triple.md). Two separable inside inputs at a mixed cut with at least two before rows need at most seven inside tests. [Checks](triple.py) |
| One before test with inside requests using at most two more global tuples | [At most three inside tests after compression](one.md). Different low-order local inputs are allowed. [Checks](one.py) and [a sharp limit on word substitution](triangle.md). [Three inputs also defeat a global comparison of cuts](lags.md) |
| One before test with many mutually distinguishable inside inputs | [At most `r+1` ordinary higher heads on the before path](transmission.md) if no erased inside input separates from the erased before input. Covers the three tracks above. [Checks](transmission.py) |
| One common erasure before, unrestricted inside inputs | [Two unary probes](probes.md) suffice when each order-four global takes one callback with at most two functional slots. A finite test permits other types. [Checks](probes.py) |
| Disagreeing before projections on a common list of inside requests | [Routing at the first disagreement](pivot.md). Unrestricted projections for two before requests. For more, disagreement requires no miss. A separate finite test restricts the inside inputs. [Checks](pivot.py) |
| Any number of before and inside tests when each relevant inside input reads a path | [Finite test on the inside inputs](paths.md). Repeated calls and distinct projections are allowed. [Checks](paths.py). The next row improves the bound. |
| Each inside input reads a path, or the before inputs read paths through g with the compatibility test | [At most `q n` inside tests after compression](guards.md). One before input passing this path test allows arbitrary inside inputs. [Checks](guards.py) |
| One before test, any number of inside inputs, either one arbitrary input among path inputs or separate orders of argument blocks | [Stopping by tree comparison](orders.md), also with several before requests under a menu condition. [Checks](orders.py) |
| Can both sides read across branches? | [At most `r` higher calls before a decrease](spine.md) under a finite test on the before supplies alone. The `r` inside requests are arbitrary. A second test permits more calls with returns. [Checks](spine.py) |
| Several callbacks per order-four parameter, each with one functional slot and any ground slots | [Bound for arbitrary input tuples](focus.md). At most `max(0,2q−1)` order-four sites with added ground operations for q before requests. [Checks](focus.py) |
| Can ground queries for proper subsets suffice? | [One row per inside input after reduction](heads.md). No callback restriction. Includes different before inputs under a finite test. [Checks](heads.py) |
| Can opposite directions at many sites add up? | [Counting pairs of reading paths](sites.md) gives a bound of `q + E K²` promotions under a condition just on the before requests. [Checks](sites.py) include cutting subtrees and moving a subset of requests inside. |
| Is there an inside-only test for a stopping bound with many slots? | [Full trees of projections](samples.md) handle arbitrary ground slots, re-entry and several callbacks. [Checks](samples.py) compare an exact larger test and a three-row obstruction. |
| Can a newer selector replace an older one? | [One variable per conflicting pattern](registers.md) under a finite test. Bounds live slots only. [Checks](registers.py) include a lost inside test despite three successful complete applications. |
| When can a call keep a branching slot? | [First use under g](retry.md) must force different projections between two requests in a minimum-price extended answer. The finite sufficient test allows arbitrary types through order five. [Checks](retry.py) |
| One branching slot with unary and ground companions | [A sufficient test](anchor.md) at any branching arity. With one unary companion and the basic supplies, the test is exact for common replacement. [Checks](anchor.py) include a three-request obstruction. |
| One common formula for many different binary and unary inputs | [Replacing one call with two branches](arms.md) handles 140 tables with a forced change of branch. [Checks](arms.py) compare 7,109 positive cases. |
| How simple can the full question be made? | [One parameter and one prefix](uniform.md), including an exact family of least depths. [Checks](uniform.py) compare the encoding, normalization and terminal test. |
| Can the inside inputs behave arbitrarily with many different before requests? | [One path and an extra outer call](ray.md) for single callbacks under a before test. [Checks](ray.py) include 3,360 typed applications and a forced disagreement. |
| What forces a change of branch with one binary and one unary slot? | [An exact criterion with four probes](catalogue.md). The [calculation](catalogue.py) checks 285 productive dark supplies jointly at both levels. |
| Can a forced change of branch coexist with a missing selector? | [A bound by mixing two rules](mixture.md) on different requests at one parameter. [Checks](mixture.py) include a four-request example sensitive to the order of the two unary operations. |
| Can more calls keep one pattern of projections? | [A fixed continuation can require all 2ⁿ patterns](support.md) at n binary slots, even from one inside request. [Checks](support.py) also verify a shorter solution that bypasses the continuation. |
| Can a control use several restarts with different slot arities? | [A bound for chains of calls](merge.md), including [a case where the saved guard cannot work](merge.md#4-an-obstruction-to-the-previous-guard). [Checks](merge.py) include 113 chain patterns. |
| Can several before requests use the same restart? | [A bound from the original before path](aligned.md) for arbitrary repetitions, with a finite test on other operations. [Checks](aligned.py) include a forced change of branch. |
| Can the older binary slots help at a later disagreement? | [Use one block per record](cache.md), including [direct calls and restarts](cache.md#4-direct-calls-and-restarts). [Keeping higher-arity slots](promote.md) at a bounded number of steps. [Guard checks](cache.py) and [typed checks](promote.py). |
| Different erasures before, many callbacks and inside requests | [Unary interfaces and a computable bound](colours.md) under the agreement test or a weaker guard test. [Word pairs](paired.md) allow re-entry. [Guard tests](colours.py) and [typed comparisons](paired.py). |
| One common erasure before with arbitrary stops and passing orders | [Computable bound](common.md). [Keep an unwanted reading until it loses](offers.md) and transfer the whole passing calculation. [Typed and projection checks](common.py), [prefix checks](offers.py). |
| Can passing readers disagree at a single site? | [Opposite orders and cycles](faces.md), then [arbitrary passing lists](restore.md) including shared names with other readers. Gives a bound with a common erasure and no ordinary noninitial stops. [Gap tests](faces.py) and [restoration checks](restore.py). |
| Can several earlier choices pull in opposite directions? | [Two scheduled copies per request](loops.md) suffice with common erasure before and compatible orders among passes. There is no condition on stopping lists. [Checks](loops.py) include typed trade-offs and nested requests at shared events. |
| What if copying a name is blocked by another reader? | [Choose a latest earlier reading](latest.md). A single extra reading at a shared site suffices under the pass test, even in reverse order. [Finite descriptions for both directions](runs.md), [typed checks](latest.py) and [walk checks](runs.py). |
| Can a stop and a pass read a pair in opposite orders? | [Separate readers by copying a letter](copies.md) under a finite test. Includes the earlier antichain histories and a family with re-entry. [Checks](copies.py) include a four-request example requiring a higher call before the source. |
| Can two stops give opposite lists? | [Allow arbitrary disagreements between stops](turns.md) with a common erasure, compatible passing lists and no reversed pair between a stop and a pass. [Checks](turns.py) include a typed antichain for reversing a pointer inequality. |
| Can several names be emitted together through stops? | [A bound for compatible lists](lists.md) with common erasure before. [Words with pointers](pointers.md) compare earlier readings by a one-sided inequality. [List checks](lists.py) and [pointer checks](pointers.py) |
| Can stopping and continuing inputs share a single new name at one placement? | [Follow the tied readers](centres.md). Arbitrary events, one new name per ordinary step and a common erasure before. At most `n(n−1)` changes of tied readers on n tracks per interval. [Checks](centres.py) |
| Can several inputs need repeated stops? | [Use separate words after the cuts](tails.md) under two tests on emissions at one placement. Includes an exact count `m(n−2)+2` of callback ancestors and a false positive for splitting a shared stop. [Checks](tails.py) |
| Can the only unprotected input need several ordered events before a hit? | [Repeat indices on earlier copies](shadows.md). Arbitrary arity for a callback with one unary side argument. Several side arguments under a list test. [Checks](shadows.py) |
| Can a new name appear as the only unprotected input stops? | [Follow one position through repeated stops](cursor.md) with two indices and one new name under the stated probe tests. Order may matter everywhere. A family needs exactly `n−1` moves. [Checks](cursor.py) |
| Can some input orders be dropped while the others still disagree? | [Use labels for protected inputs](labels.md) and ordered positions on the rest. Includes opposite outputs at the same event and a five-request example requiring an earlier call. [Checks](labels.py) |
| How much order must be stored? | [Mark at most `r+r²K` positions on each qualifying input](marks.md). Decision with one arbitrary remaining word, or more under a separate test. Allows opposing lists at a stop. [Checks](marks.py) |
| Can one input prevent a hit on another? | [Protecting inputs and a finite support test](protect.md) decide a family with many opposing readings. A change of order gives a false positive for the support test alone. [Checks](protect.py) |
| Can a call emit a name as it stops? | [Keep the last gate and identify copies](gates.md). This covers a mix of opposite orders and names emitted on stops. A two-input example still fails the local test. [Checks](gates.py) |
| Can one name appear inside different old names on different inputs? | [Finite closure of positions](dense.md), including arbitrary opposite orders. Requires a common erasure, no fresh name at a noninitial dark stop and compatible orders at an individual firing. [Checks](dense.py) |
| Can several inputs use the same new name late? | [Block test and decision](blocks.md) for shared names at either end or inside one common old position. A two-input obstruction remains for different positions. [Checks](blocks.py) |
| What can one earlier call change? | [Exact reverse search and stopping criterion](insertion.md) with common erasure before. Each preceding head can have a different exceptional input reading across branches. [Checks](insertion.py) |
| Can we restrict just the possible sources of g? | [Finite last-call test](source.md) with a bound if each possible source reads one path. Other heads unrestricted. Common erasure before. [Checks](source.py) |
| Can two maximal words replace two inside inputs? | [A one-letter prefix can force n+3 tests](zigzag.md) for word edits. A different body uses three. [Checks](zigzag.py) |
| How many calls are needed before the source? | [First-order queries and the first failure with two inside requests](joint.md). Even an entirely dark higher parameter can be essential. [Checks](joint.py) |
| How many returns suffice with unary and ground slots? | [Original bound](factor.md) below `2N 2^N` for N>0 and k=2. A stronger rule gives a quadratic bound. [Checks](factor.py) |
| Can two unary slots force exponential growth? | [Exactly `2^n+2n−1` local returns](reverse.md) in the original rules with n+1 before requests and one inside. [Checks](reverse.py) |
| Can two unary slots force a quadratic peak with one before request? | [An exact quadratic minimum](incidence.md) of `n²−n+1` simultaneous returns from 2n requests for n ≥ 3. [Checks](incidence.py) |
| Can the original search bound local returns using only the starting row count and order? | [No. Seven rows can force a peak of exactly `6k−1` returns](sharp.md) as callback arity k grows. [Checks](sharp.py) |
| Arbitrary occurrences at J | [Two levels of tests](rows.md), [one continuing source](tokens.md), [two sufficient criteria](nested.md). The earlier notes left the general count open. See the [subsequent draft](order-five-j.pdf#page=444). |
| Exact agreement on Church numerals in every pure context | [Decision through input order four](unbounded.md). This covers part of [issue 8](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/8), which has no input order bound. [Program](unbounded.py) |
| Which sets of signed differences between two outputs can be tested? | [Exact criterion for pure inputs through order four](differences.md). Test that the integer gcd argument only uses nonnegative sums when printing witnesses. [Program for periodic tails](differences.py) |
| Two prescribed positive lengths | [All minimal positive unequal pairs](positive.md), including the exact pair (1,2). [The pair (1,3)](chains.md) on pure inputs with at most three functional slots per callback. Check the wait at an early exit and the length bound over all chain witnesses. [Step tests](chains.py) |
| Can a test follow actual first predecessors? | [The first-entry walk](walk.md) tests every site of one chain, even with overlapping calls. [Checks](walk.py). The walk can omit other sites. |
| Can a graph encoded at J enforce a correspondence solution? | [Three lengths](clock.md) synchronize one path if the clock positions form a line. The compiled tests fail to force it. [Exact criterion and fixed counterexample](lookahead.md). [Program](lookahead.py) |

See [the longer index and initial obstruction](argument.md) for
the remaining arguments, examples and links. The graph construction
adapts [Takeshi Tsukada's word and ring tests](https://hexagonmath.org/pdf/2612.02069v1#page=33)
and the project's [identity-child product](../../../research/fixed_target/child.md).
The difference classification uses the
[Diophantine representation theorem](https://www.mathnet.ru/eng/dan35274).
The notes identify the prior results and the steps to review.

## Run the small checks

From the repository root, run any linked program with
`python3 -B`. The [reduction checks](word_review.md),
[decision checks](decision_review.md), [list checks](lists_review.md),
[basis checks](basis_review.md), [budget checks](least_review.md#verification),
[prefix checks](prefix_review.md#verification) and [supply checks](supply_review.md) used Python 3.12.5.
The older command below covers the entire directory with the standard
library. It includes the parent calibration
and skips files starting with an underscore, which are
imported by the tests. Each script has its own time limit.
A limit or an exception gives no negative mathematical verdict.

```sh
python3 -B - <<'PY'
from pathlib import Path
import subprocess, sys
root = Path("experiments/closed_children_overnight/j_five")
assert (root / "argument.md").is_file()
for f in [root.parent / "check.py", *sorted(root.glob("*.py"))]:
    if not f.name.startswith("_"):
        subprocess.run([sys.executable, "-B", str(f)], check=True, timeout=24)
PY
```

## Where to resume

Start with the [section-by-section review](remaining_review.md).
The key independent check is the passage from an arbitrary
physical history to a new one preserving every old payment. Read
[the task induction](order-five-j.pdf#page=465) and
[the forest bound](order-five-j.pdf#page=469) beside
[Proposition 47.2](order-five-j.pdf#page=476). The shorter route to
a decision through [Theorem 22.3](order-five-j.pdf#page=86) uses
[Proposition 14.1](order-five-j.pdf#page=38) and has no fixed-height
requirement. Keep these dependencies separate.

For the proposed fixed height, see the [supply review](supply_review.md),
the [order at an exterior](order-five-j.pdf#page=458) and
[transport through a join](order-five-j.pdf#page=474).

Check [combining separate schedules](one_line.md#6-combining-all-the-writings)
and [the word extraction](linked_trees.md#4-why-arbitrary-successful-syntax-gives-these-data)
for a choice depending on several earlier tests.
Try admitting a final argument needed only on B.
The [one-mark calculation](link_deadlines.md) has
an obstruction in the [two-link example](linked_trees.md#6-reversing-two-calls-changes-the-answer).

Check the comparison at [all preceding slots](simultaneous.md#4-the-comparison),
including those used on a shift. Check the [separate
requirements](components.md#3-why-the-comparison-works)
and the [earlier check](early_check.md#3-a-finite-test-for-placing-the-checks).
Try [interleaved readings](alternating.md#2-the-positive-direction)
where neither input has a slot to itself.

Try moving the checks in [the fixed readings](opposite_cut.md#5-examples-and-scope)
while preserving the other demands. Distinguish the number of
[fresh functions](alternating.md#5-the-fresh-function-is-necessary)
from the number kept together.

At J with two before erasures check [the tests in a new
arm](recheck.md#the-new-test), especially when the indices
seeing a projection shrink. Try removing [the two initial
calls](anchors.md#two-initial-calls). Check [the same-arm failure](arm_monitor.md#5-a-remaining-obstruction) and [the priority count](ordered_tags.md#6-counting-saved-choices).
Also check [inheritance on
a subset](vectors.md#6-how-many-labels-are-possible).
The [prefix version](prefix_cost.md)
handles the previous failure. Check what happens when
two inputs need the same unary and only one needs
a particular saved choice.
For more before erasures, check [using the saved pair again](diagonal.md#6-keeping-the-pair-for-later-uses)
and the step from [records to a return bound](diagonal.md#7-the-bound).
Try [the return through three slots](routes.md#6-why-the-test-matters)
when the last call revisits an earlier arm. Also review the transfer of whole passing calculations in
[the prefix lemma](offers.md) and the [projection argument](common.md#4-the-projection-argument).
For different erasures before, check the [binding of the older names](colours.md#precise-invariant-for-the-older-names)
and the [use of several pieces](promote.md#5-keeping-several-pieces-in-a-word).
[Three successful requests](silent.md) need left, right and miss
at a step with no global selector. [Saving a slot](cache.md) handles
this example. [The prefix lemma](aligned.md) handles further
misses. [Combining tests](merge.md) handles a change of branch
in the fresh block. Check [which older tests can still be used](merge.md#5-what-remains)
and whether cycles of conflicting projections can be bounded.
A different approach would force
consistent symbols at equal remaining distances in the graph
experiment. First recipients
need not compose. The counterexample leaves that gap even when
minimum positions agree at every future distance.

For the separate fixed pair (1,3), a fourth functional slot may
put an early exit between two positions that both contribute on
the second input. The one-sided sequence of cuts does not yet
cover such exits. The chain result has step checks, while
[the executable search](_three.py) implements the earlier
[two-slot proof](three.md) and its two wider sufficient cases.
