# Shortening a chain of payments

**A finite test permitting cycles.** At order five and
the target J it is enough under the stated assumptions
to bound the [length of payment chains](payment_depth.md).
Here we give two ways of doing that. A later payer can
replace an earlier one when the comparisons propagate.
Alternatively, a call can keep some of its own slots
and take the remaining slots of a later call. In this
second case the later payer need not be early enough
on any reader.

The test is sufficient. A [family below](#6-how-far-the-positions-can-matter)
has the same two tables for every n, yet needs height
n−1. This is a lower bound for the word rules with
growing initial words. It does not disprove a computable
bound depending on the input.

This is a mathematical draft for [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).
There is no assertion that all the tests pass for J.

## 1. Setting

Use the [previous conditions](payment_depth.md#1-the-parameter)
on o of order one, arrow order
`max(1 + domain order, range order)`, αβη and
capture-free simultaneous substitutions. The unknowns
have order at most five with repetitions. The target
`J = λg:(o → o) → o.g (λv:o.v)` has order four.
Keep the Exit condition and the restriction on ordinary
empty probes. The finite tree with ordinary intervals
comes from [the word reduction](bounded_choices.md#2-the-finite-tree-of-operations).

Use [end profiles](payment_depth.md#2-a-finite-set-of-plans)
in one ordinary interval. They have only passing
indices. Such a profile e gives the operation, directions,
first-index lists on all ordered tracks, presence on
sets, bit unions and placement flags. The table specifies
the fresh sites and the index triggering each new ordered
reading. All these data range over finite sets. They do
not include the actual positions. Use the table rules
that inspect the stated data only.

We will apply the following calculation to a given
finite history, without having to find it first.
Reserve [one piece after each placement](end_calls.md#residual-lemma).
An ordinary mark paid in this interval is kept
passively until the end, with any losses of readings
by stops and cuts. Thus the original ordinary payments
are postponed, without changing any of the old
selections. Let F be this end layout of gaps,
including the reservations, and the old pending marks.
Keep even a mark having no further readings.
Other pending marks have payers beyond this interval.
Do not move those payments for now.

A demand consists of the following data.

* Its label requirement L specifies a set of eligible
  pairs (e,s), a profile and paying slot. This tests
  type, directions, sets and bits as in [the payment
  rule](bounded_choices.md#placing-indices-and-paying-marks).
* It has a set D of ordered readers. Include in L
  the requirement that s occurs on all of D. On
  each t in D the demand has a deadline on t.
  The first s must be **strictly earlier** there.

The finite part of the demand is (L,D). We can use
all possible incoming demands or an overestimate.
The deadlines themselves will not occur in the
finite test.

## 2. Trees of selections on one layout

Consider a finite forest, with a tree for every
mark whose ordinary payment we postponed.
The incoming deadlines at a root are the positions
of that passive mark in F. At a node take a
selection of gaps from F of some eligible pair
(e,s), early enough on the required readers.
One placement per gap suffices after subdivision.

For each new mark m of e, define a child demand by
its required label and actual ordered readers in e.
Its deadline on such a reader is the **first position
of the trigger** of m in this selection. Require one
of the following.

1. A child tree meeting this demand.
2. A pending original mark with an actual payer
   beyond the interval whose obligation suffices.
   In detail use an original mark with the same
   type and direction requirements, covering the
   set memberships and bits, read on at least those
   readers and positioned strictly before these
   deadlines on them. This option will use the
   assigned later payer of that mark.

In 2 the copying of that later payment is justified
by the [comparison through later steps](payment_depth.md#new-marks-of-the-repetitions).
In particular, if there is no ordered reading, exposure
on sets and historical bits still matter. We do not
allow a fictitious payer just because m has disappeared.

### Existence from the old schedule

Take the payer of each postponed mark. Use its
reserved end selection, and follow its own assignments
in the same way. A reservation of the old paying
index is before the passive mark whenever the latter
is still read. This follows from the original payment
comparison and preservation of the reservation while
that mark survives. In the end variant, every mark
newly read at a trigger was originally read **before**
the reservation at that trigger. Indeed every earlier
placement also survived on that word. No cut could
remove the old reading while retaining the reservation.
Set and bit data at birth are unchanged. So the old
mark, paid within the interval or beyond it, provides
the required witness for this new demand. Following
payments within the interval terminates because their
original times increase.

Make all the selections disjoint in F. A repeated
reference in this finite unfolding uses a new
piece of every reservation, with common subdivisions
on all readers. A strict comparison through a passive
mark stays strict. One can freeze F after making these
subdivisions. For our minimization it suffices to
allow subsets of these positions. No effectiveness
or size assumption on F is being made here.

### Printing any such forest

Run a node before its children. Distinct selections
use disjoint positions of F. Each step passes,
with its prescribed first-index lists and union
data. Its new marks lie within the respective
trigger positions. A child with its first s
strictly earlier on each required reader pays
the mark. Case 2 forwards the new payment to the
given later slot. All old positions used by the
rest of the schedule and every later support
test are preserved in projection onto the old
names. Every new mark with an external witness
keeps the same comparison or loses a reading,
by the same join and cut argument cited above.
It does not enlarge the bit or membership costs
of the authorized index.

Use the procedure on consecutive intervals from
leaves to root. In the next interval include all
actual extra marks whose payments were forwarded.
Their chosen payers there are legal by the argument
just given. No previously processed interval acquires
a further internal edge. If every tree so obtained
has at most h nodes on one branch, the resulting
same-interval payment height, in **edges**, is
at most h. There can be one initial edge to a
root from an original ordinary birth. This is
why we count nodes of the forest, not just its
internal edges.

## 3. Two reductions in a smallest forest

Take a forest of section 2 with as few nodes as
possible on the chosen F. Follow a branch down it.
A node records (L,D), the eligible pair (e,s) used,
and, unless it is the last node, the mark m whose
payment leads to the next node. Write p(i,t) for
the first position of slot i on track t at this
node. A mark has at most one trigger on t. Write
r(m,t) for its index when present. The comparison of first indices within a track
is known from e.

### Keeping an earlier comparison

Take an earlier node and its incoming (L,D). On
an edge of the branch say this particular demand
**continues** if on every t in D the outgoing
mark m is read, s is present, and r(m,t) is at
or before s in this node's first-index list.
Here s is the slot of the current node. The next
node's paying position on t is then strictly
before p(r(m,t),t), which is at most p(s,t).

If the demand continues on all edges to a strict
descendant whose pair belongs to L, that descendant
and its subtree suffice for the earlier request.
All required ordered comparisons follow by
transitivity, with the other tests supplied by L.
Discard the intermediate choices and unwanted
branches. This contradicts minimality. The same
argument with empty D has no order condition at all.

### Taking the earlier slots of one selection

For e and s compute the least set S of indices
satisfying the following conditions.

1. Put s in S.
2. With any index in S put all its predecessors
   on **every** first-index list of e in S.

Use these two sufficient conditions for cutting a path
at this node.

* The outgoing m has no trigger in S.
* Every other mark with a trigger in S has only one
  ordered reader.

**Lemma.** Under these conditions there is no strict
descendant with the same pair (e,s).

**Proof.** Otherwise take the **entire** later selection
and add all placements of indices in S from the earlier
one. On each track the additions have a first-index
list that is a prefix of the prescribed list. By the
[prefix union lemma](prefix_payments.md#2-the-finite-prefix-test)
the combined selection has exactly the prescribed
first lists. Indeed every occurrence of an index has
each required predecessor before it in its own
contribution. The union, set and presence data for
each index are unchanged. The incoming s is at least
as early on every required reader.

For any mark with all triggers outside S the new
deadlines are exactly those of the later selection.
Use that selection's payment proof for it. In
particular use the later proof for m. For a mark
with a trigger in S the new deadline is the earlier
of the two positions on its single reader. Use the
payment proof for the selection giving that position.
This includes the option of an external witness.

Keep the resulting node in place of the earlier
one. For each obligation use just the subtree or
witness chosen above. Any earlier subtree kept
is off the path through m. The later subtrees
are disjoint from it and from each other. All
the remaining positions came from disjoint
selections of F. At least one node has been saved.
This contradicts minimality.

Two cautions are important. Deleting the S
placements of the later selection could put the
two groups in the wrong order. Also if an
off-path mark had two readers its two earliest
triggers might come from *different* selections.
Neither old payment proof need work then.

### More general finite test

There is a useful alternative sufficient check.
Keep at each node a finite description of its
selection in addition to (e,s). This gives the
indices at the individual placements, their
supports and costs, and their orders on all
readers. Thin to first occurrences on ordered
words and witnesses for memberships, bits and
flags. The usual finite bound still applies.
This loses neither any first-position comparison
nor any eligibility. Use the check for a proposed
earlier node with outgoing mark m and a proposed
later node with the same profile e.

Enumerate all interleavings of the two selections
on their shared readers, keeping their own
comparisons. One placement has its same index on
all readers. For **each** interleaving require a
selection from the union giving profile e and
satisfying the following.

1. Its s of the earlier node is no later than
   the earlier node's first s on D.
2. The trigger for m is no earlier on every
   reader than that of the later node.
3. For each other mark, choose either node.
   Its triggers on **all** its readers must be
   no earlier in the proposed selection than
   in that chosen node.

The proposed selection can depend on the interleaving.
One may retain just the first and union witnesses
afterwards. A finite overestimate of possible
interleavings suffices. With a test on placements
one can even try reassigning the indices to the
available positions, recomputing the full profile
and requiring the stated equality of profiles.

These conditions give the same contradiction
by the disjoint subtree proof. They also allow
a different incoming paying index at the later
node, since its own incoming obligation is
discarded in the edit. The elementary sufficient
check above already covers equal (e,s) with
arbitrary numbers of outgoing obligations
entirely outside S.

## 4. Testing a finite graph

Form a finite alphabet of node descriptions from
section 3. Include a terminal option instead of m.
A nonterminal m has to be an actual new mark of e.
Allow a next node whose incoming (L,D) is the one
specified by this m and whose pair is eligible.
Do not test actual positions. For a first node one
can allow every possible incoming (L,D).
One can intersect these tests with necessary
conditions, provided they cover the forest used
in section 2 **after** its minimization. In
particular there is no chronological constraint
from the original times of the two selections.

Read a branch with the following finite memory,
initially empty.

* Save the pairs (L,D) of all earlier nodes for
  which the comparison has continued along
  every edge since that node. On entry reject
  if the new paying pair belongs to any saved L.
  Before leaving, add this node's incoming
  demand. Retain just those that continue
  through its chosen outgoing mark.
* Also save the earlier node descriptions
  where a cut by the second test is possible.
  On entry reject a forbidden later node.
  For the elementary test it suffices to save
  the pairs (e,s) at which the two stated
  conditions hold. For the general test one
  can store the set of forbidden future
  descriptions. No continuance check is
  needed for this memory.

There are only finitely many labels and subsets
of the two finite memories. Count terminals as
nodes too. Check the finite graph of reachable
nonrejected states for cycles, excluding states
with no possible path to a terminal if desired.
With no such cycle take as h the maximum number
of nodes read on an accepting path, allowing
zero when none exist. A count of states with
an extra one for a separately read terminal
also suffices. A cycle just makes the test
inconclusive.

**Theorem.** If this finite test gives a bound
for every required ordinary interval, a sufficient
bound on simultaneous local returns at J is
computable under section 1.

**Proof.** Every path of a smallest forest
avoids both reductions. Therefore it satisfies
the bound in the graph of that interval.
Section 2 gives a paid schedule with the
resulting same-interval height bound. Use
the maximum over intervals, then [the
decision using plans](payment_depth.md#4-the-decision-and-count).
This permits zero on rejection. After a yes
restore the [pure or open convention](uniform.md#1-scope-and-the-spare),
obtain a long witness and take `Q Mᵉ`, with
Q the list size, M ≥ 1 bounding child tests
from one row, and e maximum ground head count
on a branch, as in that proof. This final
enumeration after a positive decision does
not require advice about a given solution.

## 5. A class with unrestricted cycles of roles

For example, in one interval suppose every
new ordinary mark is read on **one and the
same single ordered track** t. More generally
allow no reading for some marks. Suppose also
that each end profile has a common order of
its indices extending the first lists on
all tracks. The order can vary between
profiles. Other tracks need not be absent.
There is no order condition on new **gaps**
at a trigger. Here the elementary test
suffices without any acyclicity requirement
on payments.

Indeed in an infinite surviving path the
incoming demands after the first have
readers contained in {t}. At every edge
where s is read on t and either m is
absent there or its trigger follows s
in that list, the second test applies. In the latter case both
indices occur there and all predecessors
of s in the closure precede s in the
common order. Thus the later index cannot
be in S. This proves the assertion when
s occurs on t.

For precision, an empty incoming demand
on ordered tracks could allow s to be
absent on t. There cannot be infinitely
many nodes with empty D: a repeated
eligible (L,D) of that kind is always
rejected by the first memory. After
a finite initial segment all incoming
demands in an infinite path would have
D = {t}, requiring presence of s on t.
Only finitely many edges can invoke the
second test since each forbids all later
uses of its pair. Hence in the remaining
tail the comparison continues through
every edge on t. Repetition of a pair
(e,s) now contradicts the first memory.
This excludes an infinite surviving path.
A finite graph with a reachable cycle
would have one.

The elementary argument also works when
different marks use different single
readers, provided every edge on which
the second test does not apply continues
the incoming comparison and the same
persistence holds along a tail. The finite
graph is the precise test. The example
shows why the result is not limited to
acyclic dependencies.

## 6. How far the positions can matter

The order condition on indices in section 5
cannot just be dropped from that argument.
Here is an exact least height for a family
of finite word inputs. There are two ordered
readers t,u with no cuts. Use four sets as
colours α,β,γ,δ, with each name in its
one specified set. No extra front gap is
available in this example. Take n ≥ 2.
Use initial names as follows.

* X₁,…,Xₙ₋₁ have colour α, Xₙ has
  colour γ and Y₁,…,Yₙ₋₁ have colour β.
  All of these gaps occur on both tracks.
* A fixed initial debt Z on t alone and
  its accompanying gaps G₀,K₀ have
  colour δ.

The orders are

```text
t    X₁ G₀ Z K₀  X₂ Y₁  X₃ Y₂  ...  Xₙ Yₙ₋₁
u    Y₁ X₁       Y₂ X₂  ...  Yₙ₋₁ Xₙ₋₁  Xₙ .
```

Use just the two tables below, with exact
first lists and colour unions. Repeated
placements and free splits are allowed.

| Call | t | u | Colour by index | Emission |
| --- | --- | --- | --- | --- |
| A | z x y | y z | z takes α, x takes δ, y takes β | G m K at first y on t only |
| B | z x | z | z takes γ, x takes δ | none |

Each new triple is of colour δ. The only
payers for Z and every m are x of A or
B. No other obligation is imposed. In
particular all ordinary marks have the
same single reader and have private gaps.
The first lists of A do not extend to
a common order.

**Claim.** The least chain height is n−1.

**Upper bound.** For i from 1 through n−1
use A with z at Xᵢ and y at Yᵢ. Use x at
the guard of the current debt, initially
G₀, then the guard just made on the
preceding call. Xᵢ precedes that guard
on t, and the guard precedes Yᵢ. On u
the order is y z. Pay the current debt.
Then use B with z at Xₙ and x at the
last guard. The chain of ordinary calls
is n−1 A's followed by B. Z was an
initial debt. The chain has n−1 edges.

**Lower bound.** Give Z level 0. A fresh
m inserted at a piece of Yⱼ has level j.
There is no new source of colours α,β,γ,
so these locations stay well defined
through arbitrary repeated placements.
This remains true with common fillings:
a placement in a minimum uses its
constituents, subject to the same
single-colour requirement.

Suppose A pays at level d. The first z
at Xᵢ has to precede the paying x on t,
hence the mark, so i ≤ d+1. The order
of the X's is the same on both lists.
The first z on u therefore also uses
Xᵢ. The first y at Yⱼ on u must precede
it, so j ≤ i. The Y's likewise have
one order on both lists. The new m
on t has level j ≤ d+1. This uses
only the required first lists, not a
unique placement of any slot.

B can pay only at level at least n−1,
since Xₙ must precede the paying x.
In a finite successful run follow the
payer of Z, then the payer of the new
m whenever that call is A. Time strictly
increases, so the chain ends in B.
At least n−1 A calls are required.
This proves the claim.

Thus a uniform height bound on just the
table library and number of readers
is impossible for these word problems.
The initial layouts grow with n. The
argument does not preclude a bound using
those layouts, and does not exhibit a
matching instance forcing exactly these
tables or restricting all additional
term operations.

## 7. Checks

Run `python3 -B payment_cycles.py`.
The [program](payment_cycles.py) checks
two cyclic roles, retaining just the
current compatible pair in the propagation
test, a weaker comparison. The graph gives
a bound of three there. The graph of
section 6 still admits a cycle. It checks
51 choices of cut with 6,312 interleaved
selections and the order of the winning
indices. For the lower bound it checks
the attaining lengths 1 through 64 and
92,238 comparisons allowing extra
placements on the original X and Y lines.
These are finite controls, not an
implementation of the full test or
a verification in Lean.

An unresolved step is to use restrictions
on how many *different positions* can
witness repeated incompatible comparisons
when the initial pieces themselves come
from earlier calls. The example distinguishes
this from bounding how many different
first-index lists can occur.
