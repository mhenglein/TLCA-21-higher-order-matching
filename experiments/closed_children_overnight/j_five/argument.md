# Order five for the identity child

Draft for [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9#issuecomment-7729385009),
based on [947cac0](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/947cac02b4c1243a24502b100711f39eeb9ccf7e).
This is a separate investigation from the earlier calibration count.

**Current argument.** [Read the working paper](order-five-j.pdf)
or [edit the LaTeX](order-five-j.tex). See section 23 for a
type-dependent bound, section 24 for [exact cut costs](cut_peak.py)
and section 25 for the [transfer to closed arguments](closed_paths.md).
[Build and scope](README.md). The decision proof is a draft for review.

**Earlier proposed general bound at J.**
[A blocked query gives a common path that can be read again](path_query.md).
[Separate by the first wrong child](path_split.md) when the
queries succeed. [Use actual entries first, then words](two_pass.md).
This is a proposed ordinary proof, including the earlier
decision on words with stops. It has no Lean verification.
See the [checks and review questions](two_pass.md#7-checks-and-review-questions).

## Earlier arguments

**Packed heads and restart.**
[The initial hole can be chosen on all continuing
requests](packed_heads.md) when they use one restart
state. This leaves a sufficient syntax test for the
return bound. See [the typed checks](packed_heads.py).

**Stops in ordinary intervals.**
[Copy at the surviving piece](cut_copies.md#the-insertion-rule)
and [count with partial readings](cut_orders.md).
The [resulting bound](cut_bound.md) retains the Exit
and ordinary empty-probe conditions. See [the scan](cut_copies.py),
[ordering](cut_orders.py) and [transfer](cut_bound.py) controls.

**Passing intervals through joins.**
[The estimate from a finite diagram](diagram_readings.md)
removes the entry-length bound with [labels introduced at
birth](successive.md#3-introducing-labels-and-computing-the-count).
See the [diagram](diagram_readings.py) and
[transfer](successive.py) controls.

**Arbitrarily many readers of one mark.**
[Split using the projected cut](many_readings.md#2-a-cut-that-survives-a-lift).
The [induction](many_readings.md#6-an-effective-recurrence)
bounds first payments under the passing and entry
conditions, using [the supply lemma](copy_regions.md).
See the [comparison checks](many_readings.py).

**Gaps can have additional readers.**
[Supply from the other words](copy_regions.md) and
[a count for two readings per mark](outside_words.md)
handle a return that would change a slot order
elsewhere. See the [supply checks](copy_regions.py)
and [counting tests](outside_words.py).

**Two ordered words with unbounded opposition.**
[Replaying from a later start](suffix_copies.md)
bounds the first payments inside one placement
with arbitrarily deep descendants. See the
[conditions](suffix_copies.md#1-scope) on readers,
passing and entry gaps, and [checks](suffix_copies.py).

**Combining families of payments.**
[Saved words](saved_words.md) allow further
payment trees to cross interval boundaries.
[The earliest positions on different readers](early_axes.md)
can now come from several copies of one plan.
For internal ties we use just their own width.
The [saved position controls](saved_words.py)
and [order checks](early_axes.py) are separate.

**Moving insertions in a bounded list of gaps.**
[An order lemma](order_copies.md) puts copies of
a calculation in one order per line. [Replaying
those copies](move_copies.md) can bound first
payments even with shared marks at unrelated
positions. See the [order checks](order_copies.py)
and [simulation with cuts](move_copies.py).

**A lower bound on first payers.**
[Two ordered words](payment_width.md) force both
a lower and an upper limit on how many calls remain
after each birth. This forces N separate first
payments, even with the completion trees below.
See the [finite checks](payment_width.py).

**Bounding the first payers.**
[A finite closure](payment_roots.md) handles
arbitrarily long payment chains after the original
debts have been assigned to boundedly many payers.
One initial ordered reader per ordinary mark suffices.
This allows different readers and conflicting orders.
The [checks](payment_roots.py) include the family of
growing layouts below.

**Two reductions for cyclic payments.**
[Shortening chains](payment_cycles.md)
uses end selections on a common layout. Some
cycles pass the finite test, including one
fixed reader of the new marks with compatible
index orders. The [checks](payment_cycles.py)
include a family of exact least heights.

**Payment chains.**
[Prefix copies](payment_tracks.md) handle a bounded
number of payers, with [tests of independent cuts](payment_tracks.py).
[Combining plans](payment_depth.md) then needs only
a bound on the length of payment chains in one interval.
The [checks](payment_depth.py) include a control for
a failure of merging calls with different plans.

**Saving positions past a stop.**
[Passing calls at the end](end_calls.md)
combine the prefix test with the calculation
allowing arbitrary orders and stops. This
gives a sufficient bound under a rank test,
without a one-parent or first-guard test.
The [checks](end_calls.py) cover residuals,
lost memberships, and a stop with new names.

**Earlier costs before a guard.**
[Prefix additions](prefix_payments.md)
give a finite sufficient test for paying
a mark across several readers, even
through joins. The [checks](prefix_payments.py)
include the least-key obstruction, a
payment needing two different routes,
and the extra debts of the repeated calls.

**Three tests, every pair possible.**
[Opposite orders](two_orders.md) give an
obstruction to the local test below.
[Checks](two_orders.py) include the
deletion witnesses and the two induction
steps involving a nested call. This
concerns one local transformation.

**A local decision using extra calls.**
[Abstracting the selected positions](local_calls.md)
gives another sufficient test for the order-five
bound. It uses the unary-interface procedure
on a fixed finite problem. The [checks](local_calls.py)
include paid choices, repeated placements of a slot
and the example with no selector below.

**An order-five bound via integer positions.**
[The transfer to J](integer_joins.md)
covers a bounded tree with arbitrarily many
ordinary calls and payments across joins.
It needs the Exit condition, a restriction
on stops and two ordering conditions.
The [checks](integer_joins.py) include
256,000 combinations of cuts and lists
and an entry with no selector.

**Several parents in a passing interval.**
[Integer positions](integer_points.md)
allow a payment to use the very gap whose
creation requires the payment. The [checks](integer_points.py)
include 26,244 pairs of orders and deadlines.
See the conditions on guards and emissions.

**Two probes for one site.**
[Finding the placement](locate_site.md)
weakens the one-parent restriction below.
The [examples](locate_site.py) include
two first readings of one index in opposite
orders. Some U-only readings can still
defeat the test. The Exit condition remains.

**A computable bound on the simultaneous returns.**
[The input tests and proof](bounded_choices.md)
use the Exit test and one parent per new gap
on the ordered words. This is conditional.
[Typed probes](bounded_choices.py) include
512 tests of side use and a crossing despite
identical orders of the indices.

**Combining the decisions.**
[Joining the words](word_joins.md)
allows one name on several lists of a child,
shared fillings and new memberships under g.
Its [checks](word_joins.py) include 76,832
support cases and 4,650 typed readings.
The result is on the stated word operations.

**Common choices after repeated stops.**
[The backwards test](shared_positions.md)
handles common final positions if new gaps
have one parent or come from the front.
Its [checks](shared_positions.py) include
3,136 runs where one move cannot work.
The calculation uses the separate questions
below between changes of the traced positions.

**One question per outstanding choice.**
[Separate payments](separate_payments.md)
gives a terminating calculation for a passing
interval under a finite test on insertions.
The [checks](separate_payments.py) compare
742 two-track cases with a direct search.
This does not yet decide the full word problem.

**A direction per input, with a cost for using it.**
[The word reduction](choice_words.md) replaces a
previous branching choice by a unary letter and
its intended direction. A split must be supplied
by one earlier binder on all the tracks reading
it. Deciding all these obligations remains open.
The [checks](choice_words.py) include an Exit that
returns to its first arm. This corrects the earlier
Exit criterion in the next three notes.

**A different set of inputs per reply.**
[The dependency graph](reply_inputs.md) gives a sufficient
bound even after one more input defeats the common
tree test. The [checks](reply_inputs.py) include 128 open readings and
a harder six-input example where both arrows remain.

**An order on the before inputs.** [A uniform query](choice_order.md)
gives a sufficient condition on first visits, uses
under g and departures. Its
[checks](choice_order.py) include 60,032 preserved edges
and a solvable instance that does not pass the condition.

**Saving just part of the path.**
[The earlier choices](paid_path.md) give a sufficient
bound with two finite tests, even in a case where one
shared reply to the full demands provably fails. The
[checks](paid_path.py) include 8,856 tagged readings and
9,106 sufficient lists.

**A test at a single address.**
[The first-child proof](first_child.md) recovers choices
made under g using a tree on earlier variables. It gives
a computable bound when every global binding branching
slots takes one callback and the inputs requiring competing
branches there can be distinguished. The [checks](first_child.py)
include 6,140 typed traces and 347,073 comparisons of tests.

**A B-only argument at the final call.**
[Testing a stop](b_only.md) removes final coverage
under an extra endpoint implication. The [examples](b_only.py)
include a hit from a link and 658 guard assignments
where retaining the longer word gives a strict lower bound.

**A projection reading several links.**
[An ordered word of link visits](linked_trees.md)
and [one ordered line per split](one_line.md)
give a bound with two before inputs under the
stated coverage and supply tests. The [checks](one_line.py)
include common positions needing opposite orders.
The [example family](linked_trees.py) includes
a pair differing only in which of two links is used first.

**Choices depending on links on both sides.**
[Paying in time](link_deadlines.md) gives an ordinary
proof for first-order links under a single-link condition.
It uses a [finite order game](ordered_events.md) and
private copies of earlier calls. The [typed controls](link_deadlines.py)
include an example requiring two calls. The [order checks](ordered_events.py)
compare 1,278 systems with small finite models.

**Calls inside calls.** [The argument trees](branch_sites.md)
give a sufficient bound when earlier choices can be
needed below a common test of a functional argument.
The [checks](branch_sites.py) include two addresses in
one link and repeated calls to one final argument.

**Several tests in one argument.** [A single comparison
with the before call](slot_graph.md) gives all required
prefix tests by marking one leaf. The [checks](slot_graph.py)
include an example needing two separate earlier choices
at the same call.

**Several earlier choices together.** The [graph
on sets of positions](mask_graph.md) allows any
selection of the displayed calls and arbitrary terminal
trees with g at their before roots. [Checks](mask_graph.py)
include two links and a terminal choice sharing one call.

**When the input determines the length of the chain.**
[The distance theorem](distance.md) gives an exact
decision for a family of alternating demands, and
lower and upper bounds on simultaneous returns
across unrestricted witnesses. [Checks](distance.py)
include a bounded comparison with a second search.

**Checking an earlier choice before the arm.**
[The placement test](early_check.md) handles some
alternating requirements with two before erasures.
The [local checks](early_check.py) include a typed
family, a comparison of histories and a failed
simplification of the shift rule.

**Separate costs at one arm.** [The component test](components.md)
only needs inheritance for dependencies on cycles.
With two before erasures it gives a computable sufficient
return bound, including the family with one distinguished
inside input stated there. [Checks](components.py)
include 648 typed probes and a history where unrestricted
use of this comparison would keep making labels.

**One replay in different orders.** [A simultaneous
comparison](simultaneous.md) permits cycles among the
preceding slots by comparing all their requirements
together. The bound applies under two finite checks
with at most two before erasures. [Checks](simultaneous.py)
include 35 typed rows and 2,856 histories.

**Counting single-source returns.** [A formula](return_count.md)
counts the local rows themselves for the cut below, even
when arbitrary first-order inputs replace the written choices.
[Checks](return_count.py) use 192 possible moves and 3,240
word and assignment pairs.

**How many choices do fixed readings require?**
[The cut calculation](opposite_cut.md) proves an exact minimum
even allowing arbitrary computed first-order functions.
[Checks](opposite_cut.py) include 609 typed rows and 512 small
systems of sets. [The four-row chain](alternating.md) forces
a new branching function at each link, even if all links can
change together. [Checks](alternating.py) include 268 typed
rows. These are obstructions for specified forms of the
witness. Both inputs have short solutions.

**Earlier choices with prerequisites.** [Replaying
a test](forest.md) gives a sufficient condition
and a computable bound by comparing histories.
[Checks](forest.py) cover a typed replay across
opposite arms, 21,760 four-event histories and
the whole tree of a small version.

**Reusing a joint block in place of the extra call.**
[Rechecking an earlier choice](recheck.md) removes
the extra quiet test. [Checks](recheck.py) include
a typed case needing a shift, 28,176 assignments
in chains and 14,084 comparisons at reuse.

**Two initial choices used at particular arms.**
[Conditional choices](anchors.md) give a bound under
two finite conditions without an order or late-tag
restriction on inside readings for two groups.
[Checks](anchors.py) include 56 typed rows and
148,638 comparisons.

**A change of order in both directions.**
[A test in just one arm](arm_monitor.md) treats
alternating calls under a finite condition on paths.
[Checks](arm_monitor.py) include a three-call term
and a common-arm failure.

**Sharing a unary slot.** [Tests for older variables](ordered_tags.md)
handle the shared initial unary for two groups and
allow a change of order subject to a fixed priority.
[Checks](ordered_tags.py) include two typed examples
and 844,466 comparisons on three slots.

**Only pay for a reachable prefix.** [Prefix costs](prefix_cost.md)
relax the test on the other arguments. A preliminary
call discharges earlier hits. Filter each prefix by
the domains of the labels it actually needs.
[Checks](prefix_cost.py) include 291,100 comparisons
and a limit at a shared unary slot.

**Any number of initial inside requests.**
[A choice on each subset](vectors.md) gives a
computable return bound for two before erasures
under a finite test. A later branching probe may
consult a new older variable. [Checks](vectors.py)
include a five-request example and a failure of
the scan test with only two slots.

**When a choice is available on only some returns.**
[Domains of earlier choices](domains.md) give a bound
for two before erasures and two sets of initial inside
inputs under three finite tests on calls. The quiet
assignments can miss at unary slots. [Checks](domains.py)
include a needed change of direction and a crossing
of unary and branching slots where the comparison fails.

**Two sets of inside inputs.** [A different choice for each set](individual.md)
handles two before erasures under two finite conditions
on calls. At a later step an older name can miss where
the earlier test must be repeated. The extra expression
works even there. [Checks](individual.py) include a
four-request example and a later ternary slot.

**Two before erasures with no separation among the
initial inside erasures.** [Using just a saved prefix](short_save.md)
removes the type tests on callbacks in this case. The
first placement can follow a longer path than the one
needed for later reuse. [Checks](short_save.py) include a
two-call example, an early hit delayed through five
unaries and 33,328 comparisons at reuse.

**When a sibling needs an earlier choice.**
[Reading one older variable](common_need.md) avoids
a new placement if all inside rows needing branching
projections consult it. A finite condition handles
the remaining cases of the stated family.
[Checks](common_need.py) include a four-input example,
225 pairs of tag words and a failure at a later slot.

**At the first different slot.** [Reading the written
argument](first_difference.md) supplies every opposed
projection under a finite condition on the early paths.
[Checks](first_difference.py) include two large callbacks,
195,412 inside comparisons and a limit to the choice on
comparable paths.

**Fixed arguments at storage.** [Using different
outer and inner arguments](outer_siblings.md) repairs the
miss-to-projection example. With two erased before inputs
one callback per global can have a branching slot and
any number of unary and ground slots, with any number
of separate one-slot callbacks. [Checks](outer_siblings.py)
include the simple repair and 226,366 reuse comparisons.

**One active callback among several.** [Putting the
fresh constant first](siblings.md) lets a saved block
serve different partial applications. The probe condition
holds automatically with ground arguments in the other
positions. [Checks](siblings.py) include 116,470 reuse
comparisons and a failed change from a miss to a projection.

**Two before inputs and any inside inputs.** [Union of
erased trees](union_probe.md) forces a separating query or
a smaller problem at the first disagreement. This gives
a bound in the absence of such a query, for arbitrary
arities and callbacks. [Checks](union_probe.py) include
63,504 pairs and a three-input limit.

**Off-arm returns through g.** [Using a fresh
unary](turnaround.md) removes the one-T limit of
the visible-variable example under an additional
test on positions in a returning arm. The
[checks](turnaround.py) include 26 supplies in both
orientations together and two controls. The X
and T examples have incompatible demands on
this particular reply.

**Distinguishing requests after a cycle.** [Visible
variables](visible.md) give a selector which remains
usable on recently shifted rows. In the displayed
family with m A′ requests and one T, at most m
raw placements are needed while the before set
is fixed. [Checks](visible.py) include 75 disappearing
tags and four versions of a three-call example.

**A choice that can be lost.** [Using the earlier test](saved_test.md)
recovers a usable answer even when the earlier slot
itself misses. A graph counts how often an intervening
call can spoil this. Acyclicity and the separate all-main
test suffice. [Checks](saved_test.py) include 2,700
positive assignments and an actual loss at a later shift.

**Recovering a hidden branch.** [The common tree](common_arm.md)
gives the missing reply when the first choices can
be supplied by a common term on the relevant inputs.
This includes both reflections of each earlier example.
[Checks](common_arm.py) include 14,228 comparisons
and all 12 previously missed stops in the tested shapes.

**Two kinds of departure together.** [Using a previous
arm](previous_arm.md) gives a sufficient bound with one
branching slot under a test on the supplies and a
common inside reply. It permits growth on returning to
an earlier arm under g and also first departures there.
[Checks](previous_arm.py) cover 4,275 choices after
saving the arm, and two incompatible demands on the
reply with one more supply.

**A first departure before g.** [Taking the whole outer
answer](first_exit.md) yields a computable sufficient bound
under a path test for any number of slots in one callback.
Both examples where the earlier arm grows under g can
now be used together. The [checks](first_exit.py) include
1,752 successful applications in one passing family and
five losses on another supply.

**A later call can read a longer arm.** [Tagging the
positions](arm_tags.md) gives a sufficient bound with
one branching slot and any number of unaries under
two finite tests. The [checks](arm_tags.py) cover a
mixture of 24 supplies, 1,621 successful applications
and a failure when an arm grows after reaching g.

**Three different demands on one unary.**
[Letting the saved unary answer first](asymmetric.md)
gives a sufficient bound for arbitrary mixtures of three
forms of dark supply, with a branching slot and arbitrarily
many unaries. The earlier auxiliary conditions are jointly
impossible on one triple. The [checks](asymmetric.py)
cover 9,880 applications and two visits on one saved block.

**One branching slot after a word of unary calls.**
[The word test](prefix_unaries.md) gives a bound for
arbitrarily many unaries when the indicated calls pass.
It handles both three-slot controls below. [Checks](prefix_unaries.py)
include 2,115 tests of the condition and 440 comparisons
between two calls and a version sharing a saved block.

**Many slots with different second choices.**
[Restricting each arm separately](routes.md) gives
a bound for one callback with any finite number of
slots if the indicated tests pass. The [checks](routes.py)
cover calls through seven slots. A three-slot failure
of the direct formula and a failure of its local
repair isolate a return under g.

**Two slots without a test on the supplies.**
[Keeping an agreed projection](diagonal.md) gives a
computable bound at J with arbitrary request counts.
Each global binding a branching slot takes one callback
with at most two slots in total. This covers all 285
productive binary and unary tables in combination.
[Checks](diagonal.py) include 7,109 successful typed
applications and 224 examples of two visits.

**Limit of counting at the first decrease.** [Four
before requests](lost.md) with no earlier move lose
one conflict at a time. [Six ordered tests](mirrors.md)
force n distinct older variables for all replacements
of the n side terms. Changing the terminal expression
avoids the bound. The [first checks](lost.py) and
[second checks](mirrors.py) include the alternative
solutions and the two track orders.

**Removing the extra source condition.** [Changing
the answer at the first loss](older.md) gives a
computable bound with the read test alone. This
allows arbitrary mixtures of the 251 passing tables,
including the eight outside the simple selector
probe. [Checks](older.py) include all 20,246
successful cut comparisons and a change of
witness in the three-request example below.

**Counting when two late readers disagree.**
[The last charged site](late.md) gives a bound with a
test on persistence of reads under g, and one path
input per conflicting pair or no common third request
under their sources. It allows arbitrary arities and
numbers of callbacks. [Checks](late.py) include the
eight tables missed by the next probe and three fixed
requests with unbounded counts in nonminimal answers.

**A bound for 277 of the 285 binary and unary tables.**
[Testing the first slot](filtering.md) splits the
requests or lets the same saved pair work again.
The test on two slots of arbitrary positive arities
permits both slots to branch. The [checks](filtering.py)
include a case requiring a move off the quiet path
even when that path agrees with the direct probe.
The eight excluded tables each let the binary slot
transmit after the unary one but fail the direct probe.

**Two slots with arbitrary numbers of requests.**
[The leading-g test](bare.md) permits a conflict
in the first use under g if one slot is never needed
when the callback starts at g. The slots can have
different positive arities. There can be several
callbacks per global. [Checks](bare.py) include
all 285 binary and unary tables and four inputs
where the two orientations lose different requests.

**Two before requests and any inside inputs.** [A
dynamic choice of rule](duo.md) permits arbitrary
supplies if each global binding a branching local
takes one callback with one such slot. [Checks](duo.py)
cover both rules on the binary and unary catalogue
and show the two-branching-slot limit. [A test on
the fresh slot](twoslots.md) now handles that case
when the two branching slots are the only slots in
the callback. [Checks](twoslots.py) include both
reading orders and repeated use of one saved pair.

**Counting opposite choices at one written use.** [A
bound on the number of promotions](sites.md) allows
conflicts under a path test on the erased before
inputs involved. A proper subset reaching one site
early can move inside without the path assumption.
[Checks](sites.py) include 39,781 comparisons of
an application and its quiet continuation.

**A bound by reading functional slots.** [Testing
projections](samples.md) reduces the number of order-four
sites in an extended language to at most the request count.
This uses a finite inside-only condition allowing multiple
callbacks and arbitrary arities. [Checks](samples.py) include
the three-test limit of a larger family of replacements.

**A bound on available branching variables.** [Keeping
the newest selector](registers.md) takes one variable
per conflicting pattern between decreases of the before
set, under a finite condition. [Checks](registers.py)
find 106 joint tables passing that condition. Repeated
changes of selector still need a stopping argument.

**Three distinct erased inputs.** [Moving a before class
inside](three_inputs.md) gives a computable bound, including
for any three prepared requests. No agreement or separation
hypothesis is needed. [Checks](three_inputs.py) include a
cut with four requests on three erasures. The bound for
arbitrarily many distinct inputs is still open here.

**Two before requests and one inside request.** [Replaying
one inside word](outsider.md) removes the projection
restriction in this mixed case. A template at the cut
with two separable inside inputs has at most 14 inside
rows. [Checks](outsider.py) include opposed local choices
and different orders of unary tests.

**Three requests without a separating query.** [At most
two branching nodes in a common tree](forks.md) suffice
when no pair of dark inputs can be separated by a ground
query. This allows conflicting projections, including
the three-request obstruction below. [Checks](forks.py)
cover the old-variable condition and two nested splits.

**Which projections matter under g?** [Restarting a
callback](retry.md) gives a computable bound on lists
without conflicting first uses under g, for arbitrary
numbers of callbacks and slot arities. On general lists
every retained branching slot in a least-price extended
answer must have an actual conflict at its own call.
[Checks](retry.py) include 14,218 applications on the
joint catalogue.

**A maximal family for one replacement method.** [A simpler
formula](anchor.md) handles 229 of the 285 joint productive
tables, including all 208 below. With the three basic supplies
present the other 56 prevent any common implementation with
only unary and ground slots. The positive result extends to
one branching slot of arbitrary arity with unary and ground
companions. [Checks](anchor.py) include a three-request
obstruction with a short ordinary solution.

**Two unary branches.** [One replacement](arms.md) covers 208
of the 285 joint productive tables with a binary and a unary
slot, in arbitrary combinations. This includes 140 with a
forced change of branch. [Checks](arms.py) compare 7,109
positive applications and show a loss beneath g.

**One prefix.** [A normal form](uniform.md) reduces the
general simultaneous bound to a bound on the least number of
layers of one repeated call. Only a binary tree remains after
the last layer. The slot count m can vary. [Checks](uniform.py)
include controls for the exact least depth of a family with
m−1 unary inputs. No computable upper bound in m is proved.

**Mixing two rules.** [A sufficient bound](mixture.md)
allows forced changes of branch at some inputs and
missing selectors at others, at the very same parameter.
[Checks](mixture.py) cover four of the 170 failing tables
below. The path rule also admits a simpler proof with
no extra outer call when used on a whole dark tuple.

**A limit on keeping one pattern.** [A fixed continuation](support.md)
can force all 2ⁿ projection vectors at n binary slots.
This holds even with extra calls if the before source stays
in that continuation. [Checks](support.py) include the
alternative witness with no callbacks.

**Detecting a forced change of branch.** [A path test](catalogue.md)
characterizes the agreement needed below. In the binary and
unary case four inside applications suffice. [The closure](catalogue.py)
gives 285 joint productive dark tables, with 170 failing
the agreement test. A failure leaves the bound open.

**One path for many readings.** [A sufficient bound](ray.md)
allows arbitrary inside behaviour on one callback per order-four
global, with any slot arities. The before inputs can all be
different. A continuing projection must not conflict with a
required shift of that same call. [Controls](ray.py) include
all 96 productive inside tables on binary and unary slots and
a case outside the before test.

**Chains of calls.** [Combining two readings](merge.md)
gives another finite condition and bound. A new test can
follow two different branches where a previous guard had
to work for both. [Checks](merge.py) include 7,797 typed
applications. The result covers overlapping choices of
direct calls and restarts, still short of all inputs.

**Repeated restarts.** [The prefix lemma](aligned.md) permits
any multiplicity of a restart index in the family below.
A finite directed graph counts how often other calls may
invalidate a saved choice. [Checks](aligned.py) include
828 compatible pairs of assignments and an application
which forces a change of branch in every sufficient move.

**Saved selectors.** [A sufficient bound](cache.md) covers
repeated disagreements with a usable older block, including
the family of direct calls and restarts. [A bounded number
of steps](promote.md) can keep all the slots of a callback.
[Typed checks](promote.py) include 2,160 applications.
[The guards](cache.py) are tested on 1,044 sets of choices
and a repeated example through depth five. No unconditional
bound at J follows yet.

**Different erasures.** [Unary interfaces for recursive bodies](colours.md)
give a decision argument under the agreement test or a weaker
finite condition on the fresh slots. This includes any number
of callbacks with only unary and ground slots. There is no
condition on the number or order of inside requests. [A pair
of words](paired.md) keeps both sides of the surviving g.
[Typed probes](paired.py) include 16,711 comparisons and
1,600 joins. [Checks](colours.py) include 4,736 families
of dark words and a guarded disagreement with a miss.
A [solved triple](silent.md) forces left, right and miss
at a particular step with no possible global selector.
[Checks](silent.py) cover all 45 callback values of its type.
The general disagreement case still needs a proof.

**One common erasure, arbitrary operations.** [The return
bound](common.md) covers a prepared list at J with q ≥ 1
before tests giving the same tuple after erasing g and any
number of inside tests. [A prefix calculation](offers.md)
allows conflicting passing orders and repeated stops
together. [Checks](common.py) include 2,365 open words and
101 packed equations. [The two directions](offers.py)
have 40,661 prefix cases. This is a proof for review.
For different erasures see the separate test above.

**Two tests with arbitrary supplies.** [The two-request proof](two.md)
decides two fixed ground tests of the same order-five unknown,
including a pair of equations at J with at most one occurrence
in each long left side. In an unsplit large list, one new variable
suffices to represent all the returns. [Checks](two.py) compare
588 mixed states with direct ground saturation. Ordinary draft,
not a Lean result or a claim for arbitrary nesting.

**More tests at J.** [Compressing returns](nested.md) gives
two sufficient decisions for any number of initial requests.
One tests whether looking through g can distinguish two
tuples. The other uses nested sets of projections. Three
fixed tests defeat a more restrictive compression even with
one return color. [Checks](nested.py) include 11,825 small
reconstructions and the sharp k-versus-one example.

**One before request against many inputs.** [Transmission](transmission.md)
gives a bound of `r+1` ordinary higher heads on its path
if the erased before input cannot be distinguished from
any of the r erased inside inputs by a two-hole query.
Inside inputs may be distinguished from one another. The
proof tests an arbitrary continuation under g. [Typed
checks](transmission.py) include the failure of the outside
test alone and a limit on the transfer step.

**No test on the inside inputs.** [Two probes](probes.md)
handle a single new usable unary variable after splitting.
This gives a bound when each order-four parameter takes a
single callback with two functional slots of arbitrary arity
and any number of ground slots. The before requests must
have the same erasure. [Checks](probes.py) include an explicit
failure of the analogous edit with two slots left after splitting.

**Every proper subset.** [Replacing the first local](heads.md)
bounds simultaneous returns with no restriction on callbacks
if ground queries can separate the one erased before input
from each proper subset of the other inside inputs. Separating
the whole set is unnecessary. The reduction gives one row per
represented inside input. A finite test also handles several
different before inputs. [Checks](heads.py) include the
covered-input substitution with different projections.

**Conflicting orders among passing readers.** [Use the gaps](faces.md)
between shared positions. Then [restore a position](restore.md)
by separate calls when outside readings block the simpler
splitting rule. This covers arbitrary passing tables with a
common erasure before. The bound requires no noninitial stops
in ordinary intervals. [Checks](faces.py) include 1,662 open
readings. [Restoration tests](restore.py) include the failure of
5,324 incoming comparisons when the upper copy is omitted.

**Several earlier choices.** [Schedule two copies](loops.md)
inside each connected part of a finite graph of controls.
Separate the paths enabling an activation from those giving
its earlier positions. This removes the one-choice restriction
for one common erasure with compatible passing lists. [Checks](loops.py)
cover 33 typed families with opposed choices and 375 schedules
of simultaneous requests.

**Choosing a latest reading.** [One earlier choice](latest.md)
can be in either direction, with the pass test and a common
erasure. [Reading finite paths in two directions](runs.md)
returns a finite description even when the earlier choices
belong to a sequence of unbounded length. [Typed checks](latest.py)
include 596 simultaneous constructions with a third reader
that blocks copying. [Walk tests](runs.py) check the common
path and both embeddings.

**A stop against a pass.** [Copying a letter](copies.md) can
separate readers of the same marked occurrence while preserving
every word. The finite test accommodates the earlier reversed
limits and an order-five family with repeated callbacks. A
four-request example needs a higher call before the source
and fails direct word replacement. [Checks](copies.py) include
1,374 open readings and 4,256 conflicting layouts.

**Opposite orders on stops.** [Count splits as well as losses](turns.md)
when comparing first emissions at one placement. Passing lists
need one common order and a pass may not reverse a pair seen
on a stop. Orders between stops are arbitrary. [Checks](turns.py)
include a family of typed histories where reversing one pointer
test instead would give an infinite antichain.

**Whole lists at a stop.** [A bound with several first emissions](lists.md)
allows all lists with a common order at each placement. Earlier
readings of one of the names may take place arbitrarily far back.
The [comparison lemma](pointers.md) uses pointers as upper bounds
and proves a well-quasi-order. [List checks](lists.py) include
235 typed examples on two inputs. [Pointer checks](pointers.py)
compare the finite operations with direct enumeration.

**Shared stops and passes.** [Trace the tied readers](centres.md)
when an ordinary step has at most one new name. A common
erasure before suffices for the unary side argument family
at arbitrary arity. The proof counts losses of readers and
uses a finite basis for the intervals with unchanged readers.
[Checks](centres.py) include opposite permutations around a
shared stop and 1,700 finite block lists.

**Several inputs needing late hits.** [Several
words after cuts](tails.md) permit arbitrarily many
unprotected inputs. The conditions test first emissions
at a single placement, including separation at stops.
A family needs exactly m(n−2)+2 callback ancestors.
[Checks](tails.py) include 726 comparisons of the block
algorithm with backward saturation and an example where
splitting a shared letter would give a false positive.

**Late hits after earlier guards.** [Repeat the same
index on the other inputs](shadows.md) to use one word
with finite labels. This extends the next result to
arbitrary callback arity with one unary side argument,
and to several side arguments with a list test. A family
requires n callback ancestors and a hit on the second
event. [Checks](shadows.py) include reversing the order
on the last protected input.

**Repeated stops at one input.** [Following a single
required hit](cursor.md) gives a finite graph when
the other inputs are protected, with two indices, one
new name and the stated probe tests. The search keeps
a separate supply of copies of earlier positions. A
family with n protected inputs needs exactly n−1
moves. [Checks](cursor.py) include omitting each move.

**Combine membership and order.** [Remove positions on
protected inputs](labels.md) passing a finite set test.
The other inputs can still require opposite orders.
A five-request example needs an earlier call even
with arbitrary first-order operations. [Checks](labels.py)
include the relation excluding simpler solutions.

**Keep a bounded number of ordered positions.** [Mark
transfer](marks.md) gives a decision when all but one
inside input pass a finite test on sets of indices.
A dark step needs no extra marks even at a stop. Marks
per qualifying track are bounded by `r+r²K`. [Checks](marks.py)
include simultaneous new names in opposite orders.

**An input that cannot recover.** [Tracking which inputs read
a name](protect.md) proves new negative answers and gives
a decision for a family allowing opposing positions on
a stop. A second proof uses relations at both levels.
[Checks](protect.py) include the failure of a criterion
that forgets all the orders.

**A new name at the stop.** [Keeping the last gate](gates.md)
gives another sufficient test for a stopping bound.
One may use a copy just before a selected index and
identify it with a name generated elsewhere. The same
name can be terminal on one input and internal on another.
[Checks](gates.py) include 83,928 small layouts and a
limitation of the test.

**Different positions on different inputs.** [Saturating a
finite set of point types](dense.md) handles insertions that
can generate every pair of permutations. The test restricts
new names on stops and at a single occurrence of an index.
[Checks](dense.py) cover clipping repeated stops and open
normalization on all permutations through length five.

**Shared insertions.** [A bounded-degree presentation](blocks.md)
lets an earlier call insert a shared name at opposite ends
or within one common block. It yields a stopping theorem
even for many exceptional inputs under a finite test.
[Checks](blocks.py) include an obstruction to using that
presentation at the later of two positions.

**A reverse search.** [Inserting letters](insertion.md) gives
an exact search when the before requests have one erasure.
There is one word per starting inside input. A proposed
stopping point has a finite predecessor check. A stopping
theorem allows each earlier head to have its own one
exceptional dark input that reads across branches. [Checks](insertion.py)
include 6,138 comparisons with open normalization.

**Bound only the last call.** [Finite argument trees](source.md)
describe the possible sources of the final g up to words
of earlier unary variables. They give a decision with common
erasure before when only the possible sources pass a path
test on the starting inside inputs. All other globals can
re-enter arbitrarily. [Tests](source.py) check both orders
of reading two gaps, including a case needing an earlier call.

**Two maximal words.** Even with no triple of inside inputs
pairwise separable by ground queries, [one short prefix](zigzag.md)
can force exactly n+3 inside tests for a fixed body's word
edits. Three tests suffice with a different body. [Checks](zigzag.py)
include 81 pairs of sizes and 63 forced omissions. The large cuts
occur on different branches from one fixed start.

**Several callbacks and unequal erasures.** [One chosen
child](focus.md) gives a computable bound for arbitrary
lists when each argument of every order-four parameter
has at most one functional slot. Other slots can be ground.
The functional slot can have arbitrary arity. The inside
part of the construction works for any number of functional
slots. [Checks](focus.py) include a case where choosing
the wrong child loses a solution.

**An explicit simultaneous bound and its growth.** For a
single callback per order-four parameter, with unary and
ground slots, [the count](factor.md) is exponential in the
number of prepared requests at fixed slot count. The base
two for two unary slots is sharp up to a linear factor.
The [reverse-order construction](reverse.md) forces the
minimum `2^n+2n−1` from n+2 starting requests. Taking
minima on returns with the same mark gives a stronger
search with a quadratic bound. [Upper checks](factor.py)
and [lower checks](reverse.py) include the effect of
changing the rules.

**Cost of two unary slots.** [The source can come first](joint.md)
with first-order queries and one inside request against one
before. Two inside requests can prevent it, and three can
force a higher parameter whose supplies contain no pin at
all. [Checks](joint.py) lift a three-place relation. The
[incidence family](incidence.md) forces exactly `n²−n+1`
simultaneous local returns from 2n requests for n ≥ 3 in the
original single-source rules, with n higher parameters.
[Checks](incidence.py) include 512 typed requests.

**Disagreeing projections.** [One selector can route the replacements
of every other variable](pivot.md) if its before vector has no
miss. This gives a computable bound for any number of requests
under two finite tests on the before moves and inside inputs.
[Typed checks](pivot.py) include one written selector used at
different arities after the transformation. A copied argument can
increase total term size, while preserving global depth.

**Two closed tests with a literal constructor.** [A separate
decision argument](literal.md) covers `Z F = a` and `Z G = c a`
with unrestricted closed F,G of order four over a,c. It
counts the surviving constructor and the final leaf separately.
[Small tests](literal.py) include 26 closed pairs. This is a
draft for review for [issue 7](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/7).

**Arbitrary powers on one side.** [Counting and deferring](powers.md)
extends the literal result to `a` against `cⁿ a` with n in the
input. A shortfall on the second output can be restored at
the outside when a two-row test certifies the increment.
[The search](_powers.py) constructs terms and [the checks](powers.py)
include 47 complete inputs. The same argument does not cover
two positive powers or a binder under the constructor.

**Two positive outputs.** [The minimal pairs argument](positive.md)
computes every coordinatewise minimal positive unequal pair
of output lengths in a given finite rectangle. In particular it
decides the exact pair `c a, c² a`. [Controls](positive.py) cover
91 rectangles. An exact cut can fail the local search and give a
smaller distinguishing term at the root. A smaller pair leaves
membership of a larger prescribed pair unresolved.

**Removing the output limits.** [A finite bound](unbounded.md)
puts all minimal positive unequal pairs inside a computable
rectangle. A nested call can give a minimal pair missed by all
single calls. This also decides exact Church-numeral agreement
for pure inputs through order four. In contrast,
[a Diophantine reduction](adjacent.md) rules out deciding
whether the second output can be exactly one longer, with
the starting length unspecified. It does not concern a fixed
right-hand side. [Grid checks](unbounded.py) and
[typed gap examples](adjacent.py) accompany the arguments.

**Which sets of differences admit a decision?**
[The signed difference theorem](differences.md) gives an
exact criterion for any fixed set B on pure inputs through
order four. If B excludes zero, divisibility by arbitrary
positive integers must be testable in B. Whenever B has
a multiple, such multiples must be unbounded in both
directions. [The program](differences.py) covers periodic
tails and computes the gcd from a finite grid.

**The exact pair 1 and 3.** [A guard argument](three.md)
decides this next pair on pure inputs when each callback has
at most two functional slots. These slots may have arbitrary
arities. Some wider inputs are covered too. The argument
uses a common tree of first visits and one extra surviving
visit. [Checks](three.py) include a nested witness where
every direct call fails. [A chain of guards](chains.md)
extends the decision to **three** functional slots in
each callback. The least successful chain length is
computable and need not be bounded by a constant.
[Tests](chains.py) check the cut calculation and examples.

**General reduction.** [Two levels of requests](rows.md)
give an exact search for arbitrary order-five inputs at J.
[One before request need never fork](sparse.md), even with
re-entry. [Each new return](tokens.md) can be restricted to one
local variable. What remains is to bound the returns that
accumulate while the original requests are still active.
This is an ordinary proof for review, with [small checks](rows.py).

**Width result.** [The permutation family](permutations.md)
forces exactly 2·k! + k live function variables at a fixed J, with
two outer parameters and k unary slots per site. A [second
family](crossing.md) forces k! earlier senders to feed one later
selector. Its exact width is max((k+1)·k! + 2, k·k! + 4). The left
term and the unknown type vary. These are ordinary proofs for review.

**A stopping criterion.** [Written occurrences](occurrences.md)
bound how many tests each call sends to one child. The bound
can be sharp. In particular the search terminates when the
erased supplies use each formal argument at most once. Section 4
also covers some duplicated arguments.

[A test for large lists](cuts.md) decides whole families of inside
cuts when one row at a time has a synchronized finite automaton.
A covered blocked group also refutes a mixed cut. The proof needs
no size bound on the group.

**Decision with growing lists.** [The path argument](segments.md)
allows an unbounded number of calls and returns when every erased
inside supply has a fixed conjunction of tests. The example in
section 6 doubles the prescribed list at each step and fails the
earlier criterion. Section 7 gives an obstruction to extending the
condition to all supplies.

**Replacing a call.** [A finite test](replacement.md) can also
handle nonconjunctive supplies. It gives a bound of one retained
order-four site per original request in an extended search.
Three trials defeat all such replacements by first-order queries.

**A conditional correspondence reduction at J.**
[Three length measurements](clock.md) force one path
to attain two maxima when first clock successors form
a line. The graph tests do not enforce this condition.
[Countermodels](clocks.py) include six positions that
accept a false single tile and a larger example that
also defeats nondecreasing first successors. [The exact
criterion](lookahead.md) for the incomplete construction
uses at most two tile vertices. One fixed false instance
defeats all prescribed finite windows of symbol agreement.

**Graph reduction.** [Finite ordered graphs](graph.md) with
lists of backward references and a test for each marked position
can be encoded at the same target and order. The tests can
compare first recipients. [One-edge tests are decidable](flat.md)
using one flag per required letter and port. Longer paths can
invalidate that simplification. [One ordinary traversal](traversal.md)
still has a terminating graph search with unbounded path depth.
Two different traversal orders already admit an infinite
antichain of gap words.

**Limits on two approaches.** [One-marker tests](#a-failed-test-for-a-single-marker)
admit a hidden reader. More generally, [projection-state tests](#a-limit-on-uniform-tests-with-projection-states)
can miss a changed label at a callback. Both are ordinary negative
results about specific constructions. The order-five question for J
remains open here. A [separate check of the unary edit](unary.md)
gives a simpler proof for one special case already covered by Relay,
includes closed pure witnesses, and shows why adding a binary
selector blocks that edit.

## Question and route

Can a single unknown of order five, with repetitions, already give
undecidability with fixed target `J = λg. g (λx. x)`? Work modulo
αβη. Inputs and positive witnesses should be pure over one atom o.
The converse must allow arbitrary well-typed replacements, extra atoms
and rigid symbols. See the [problem](../../../research/problem.md).
Order starts at one. With `S = o → o`, the type of g is `S → o` of
order three. J has order four.

The [existing proof](../../../research/fixed_target/branch.md) uses
Takeshi Tsukada's [reduction](https://hexagonmath.org/pdf/2612.02069v1)
and uses an order-six unknown. His [state-depth tests](https://hexagonmath.org/pdf/2612.02069v1#page=36)
can count a nested call by producing two successive constructors.
A constant success marker loses that distinction. The order-six proof
uses three unary arguments in a state to recover the upper bound.

Aim for a replacement for these state checks, extraction of a labelled
sequence and visit order, and verification of the source constraints
on that one structure. The [product and transfer](../../../research/fixed_target/child.md)
then give one J equation and an extension to other closed children.
Those steps alone cannot supply extraction.

## A failed test for a single marker

Consider a different representation in which a site supplies a bit
and three unary slots. A re-entry changes that site's bit. One might
try to read off the presence of a changed bit at the end of the term.
With arrows curried the types are

```text
P = o → o → o              order 2
C = P → S → S → S → o      order 3
A = C → o                  order 4
X = A → A → C → o          order 5
```

Write 0,1 for first and second projection at P. In the following
two-site candidate, f and h stand for triples of slots, given in
the order O,V,U.

```text
λA B r. A (λp f. B (λq h. r k (fO ∘ hO) (fV ∘ hV) (fU ∘ hU)))

ordinary     k = λx y. p (q x y) y
alternative  k = λx y. p (q x y) (r 1 fO fV fU)
```

Both terms are closed, pure and of the specified type. Test against
`g I` at ground type in fresh b,g, with I the identity, `K a = λu.a`
and `Z = K b`. Write w for the three word arguments of the reader.
Check the [shape, scrub, word and ring tests](../../../research/fixed_target/closed_children_overnight.md#2-the-20-calibration-tests)
specialized to three channels, all six directed edges, no incoming
state and every bit set to `λx y.b`. Both terms expose the same words
and the reader never examines k. They pass all eleven. The ordinary
bit test with both bits 0, all slots Z and reader `g (λx. k x b)`
also passes.

For every pair of different channels i,j use the following further row.
Both allocators give bit 0, the i slot `λz. cb(1, j = K z)` and the
j slot I. The inner call re-enters the same callback. All unmentioned
slots in either call are Z. The reader returns `k (g wᵢ) (wⱼ b)`.
With no mark both candidates take the first branch. After a switch at
site B the second word returns the argument saved at B. After a switch
at A the alternative invokes the reader with first-site slots alone.
The j slot there already returns the saved argument. Thus **all six
rows pass** even though the reader can be given a shorter word.

To distinguish the terms enclose a call in `g (λy. ...)`. Let the reader
return `k (wO y) (wV y)`. Use the following two allocators.

```text
A cb = cb 0 (λu. cb 1 Z I Z) I Z
B cb = cb 0 I Z Z
```

The O word switches at A. The ordinary V word then rejects at B.
The alternative reads V at A alone and returns y. This refutes the
inference from these eighteen guards to faithful reading under a single
switch. It is a counterexample to this proposed replacement only.

[The typed check](bypass.py) uses the existing long normalizer and a
200,000 step budget per normalization. From the repository root run

```sh
python3 -B experiments/closed_children_overnight/j_five/bypass.py
```

## A limit on uniform tests with projection states

**Ordinary proof for review.** Keep the four-word terms and the First
and Next queries of [Tsukada, pp. 22–24](https://hexagonmath.org/pdf/2612.02069v1#page=22).
Use the [J product](../../../research/fixed_target/child.md) to combine
tests. The following result rules out a class of replacements for
the state checks. It concerns a translation of **general 2OLS**. It
does not say that the counterexample is generated by the PCP compiler.
The source uses a genuine successor in its depth tests. This argument
does not apply to that signature or the repository's unary-state proof.

### Precise statement

Use two labels α,β. In the rest of this note the types are

```text
D = o → o → o → o          order 2
C = D → S → S → S → S → o  order 3
A = D → C → o              order 4
X = D → A → A → C → o      order 5.
```

Write πᵢ for the projections at D, indexed by 0,1,2. A canonical
term starts with `λd Aα Aβ r`. Write s₀ = d. At each position j, in
physical order, call the corresponding allocator on sⱼ₋₁ and
`λsⱼ fⱼ. rest`. Here fⱼ stands for four unary slots. At the end call
`r sₙ W_O W_V W_U W_R` with the O and R words in physical order
and V and U in visit order, composed with the first position on
the outside. Each position occurs once in each word.

A **row** is a pure ground expression in b,g that must equal `g I`.
A uniform test here makes one call `X d A A r`. Its parameters are
pure terms in b,g. Also allow that call under a fixed pure ground
context built using b,g, for example inside `g (λy. ...)` with
the parameters then allowed to use y. Formally it is enough to use
a single hole of ground type under binders of ground type. The term
around the hole contains no further X. The two allocators supplied to
X are identical. We admit any of the following tests.

1. The reader ignores its state. There is no condition on the root or
   allocator.
2. All callbacks receive the same fixed constant state `λx y z. L`,
   with L independent of x,y,z. This includes forwarding the same
   constant root unchanged.
3. The root is a projection. Each time the allocator receives a
   projection πᵢ, its use of the callback Φ factors through
   `Φ π₀`, `Φ π₁` and `Φ π₂`. More precisely, for each i there is a
   term in the row parameters and three variables of type
   `S → S → S → S → o` such that substituting these three functions
   gives `A πᵢ Φ` by βη conversion with Φ free. The term may duplicate,
   discard, combine or nest them. The reader is arbitrary.

The third case allows re-entry. In particular an allocator may forward
the state on an ordinary call and use `κⱼ(k) = λx₀ x₁ x₂. k xⱼ xⱼ xⱼ`
on a second call. On a projection this is πⱼ. The second condition
likewise means that every call factors through the callback specialized
to the fixed constant. We only need that factorization on reachable
states, including the given root.

**Proposition.** Suppose each of finitely many such uniform tests
accepts every nonempty canonical term with both orders equal. With
just these tests and the usual translations of First and Next, a
false two-label instance has a pure closed solution. In fact the
same two constraints work for every such list. With m tests of the
third kind, length m+3 suffices.

The five uniform structural queries in
[Corollary 2.13](https://hexagonmath.org/pdf/2612.02069v1#page=22)
fit here after replacing their ground literals a and c(a) by b and
the success variable y and putting the call inside `g (λy. ...)`.
They accept the indicated canonical terms. Count those queries among
the uniform tests if they are used. No bound on the complexity of
the uniform readers or the number of re-entries is needed.

### Substitutions that replay a suffix

Fix n ≥ 3 and consider the n−2 cuts `2 ≤ p < n`. Initially keep the
labels arbitrary and both orders fixed. For each cut make a new
candidate by changing only the state argument at the final reader.
In the scope just after receiving sₚ and fₚ let Lₚ be a fresh,
ordinary copy of the rest of the computation, except that the label
at p+1 in the copy is α. In particular the copy calls r with its
own final state. It does not use the change described next. It
retains the prefix states and slots, with fresh binders for the
remaining ones. All calls are finite simply typed syntax.

In the original reader call use `λx₀ x₁ x₂. B₁` as the state,
with the following abbreviations for ground expressions.

```text
N   = sₙ x₀ x₁ x₂
Bₚ  = sₚ N Lₚ N
Bⱼ  = sⱼ Bⱼ₊₁ N N          for j = p−1 down to 1
```

On projections this replaces the terminal state by the constant Lₚ
precisely when the first nonzero callback state is π₁ at p. All
other projection histories give the original state. If all callback
states are the same constant the first application already returns
that constant's value, as did N. And a reader ignoring the state
erases the change. This disposes of the first two kinds of test.

The main point is that **one passing test of the third kind can
reject at most one of these n−2 candidates**. Simply counting calls
of g in one final normal form would leave a gap. A callback can be
used repeatedly and the different candidates can follow different
paths. The simultaneous comparison below handles this issue.

### The simultaneous comparison

Use the three-colour model with ground values 0,1,2 and full function
spaces, b = 0 and `g(f) = 1` if `f(2) = 2`, zero otherwise. A pure
ground term in b,g returns 1 exactly when it converts to `g I`.
Indeed a successful outer head must be g. Under it only the newly
bound ground variable can return 2. A further g returns at most 1.
Call 2 the pin.

Compare tuples of values indexed by the original and all cuts. Use
two relations on these tuples, before and inside the test on the pin.
For the first relation require values denoted by terms in b,g. For
the second allow one additional variable denoting the pin. Each
component can use its own term. Denotable values are closed under
application. At ground type the conditions are

* **Inside.** If the original returns the pin then every variant
  returns the pin.
* **Before.** If the original returns 1 then all but at most one
  variant return 1.

At a function type, inside means sending inside-related arguments
to inside-related results. Before means being inside-related and
also sending before-related arguments to before-related results.
At ground type the inside condition already follows for before
tuples because no closed ground value in b,g is the pin.

The same term on all sides preserves these relations under related
assignments, by induction on terms. For abstraction use the inside
case as well in proving the before case. Denotability follows by
closing the environment with the given representatives. The only
nontrivial fixed operation is g. It never returns the pin. If it
accepts an argument in the original, apply the inside relation for
that argument at the constant tuple of pins. Every variant is then
accepted. This reasoning also works for using a related family of
ground subexpressions under binders.

The following details about **unary slots** are important. In a
before tuple, if the original slot is identity, every variant is
identity. This follows by testing at the pin, since in the long form
of a unary term in b,g only its own parameter can give the pin.
If the original slot returns 1 on both 0 and 1, all but at most one
variant do so. Test at 0 and inspect the possible long forms
`λz.z`, `λz.b` and `λz.g (λu.M)`. In the last case M has head u,
z, b or g. On the two inputs 0,1 the last three heads cannot give
the pin. Thus on these two inputs the only behaviours are identity
and the two constants. The statement concerns these two inputs.
For instance `λz.g (λu.z)` acts differently at the pin.

**Local lemma.** Take a single ground term E(w) with a distinguished
unary variable w and other free variables consisting of b,g, ground
parameters and unary slots. Give the latter parameters and slots
related assignments. Write Eⱼ for the term evaluated with component j
of the assignments. Start with `Eⱼ(I)` in every component. For any
one cut p, replace just its result by

```text
Eₚ(K (Eₚ(I))).
```

The resulting tuple remains related, for either relation.

* Inside, if the original gives the pin, all `Eⱼ(I)` give the pin.
  The tuple of identities with one constant pin still preserves the
  pin. Apply term induction again.
* Before, suppose the original gives 1. Normalize the common syntax
  E(w) with the slots and w free. Its outer path follows unary slots
  and w until reaching a ground parameter, b or g. If some original
  slot on this path is constant on 0,1, take the first such one.
  It must return 1. Every preceding slot is identity in every
  component. Except for at most one component, this first constant
  slot still returns 1. In each of those components `Eⱼ(I) = 1`.
  If p is one of them, its new w returns 1, so that component still
  succeeds. A final ground parameter is handled the same way by the
  ground relation.
* Otherwise all those slots are identities in every component, and b
  cannot end a successful path. At a g head the original argument
  passes the pin. With w = I, term induction inside gives success at
  g in **every** component. The replacement may affect that argument
  at p. This costs at most the one permitted failure.

**Apply the lemma at the first switch.** Follow the physical syntax
by induction on the remaining length, with any related tuples of the
earlier slots. As long as all callback states so far are π₀, every
candidate makes the same allocator call on the same incoming state.
For each of the three projections compare the remaining callbacks
applied to arbitrary related slots, in both relations. This suffices
by the factorization of A and term induction. Thus the proof handles
calls in the slot arguments themselves. It does not assume the
allocator calls its callback just once.

If the first nonzero state is π₂, or is outside the permitted cuts,
no change can fire and the common remaining term preserves the
relations. The same is true if the reader is reached with no switch.
If the first nonzero state is π₁ at cut p, all later histories keep
that prefix. Only the variant for p changes its terminal state in
this continuation.

Indeed, in the ordinary suffix after p, replace the final state by
`λx₀ x₁ x₂. w (sₙ x₀ x₁ x₂)`. This defines the common E(w) of the
lemma after inserting the uniform allocator and reader and reducing
the prefix projections. Its only remaining parameters besides w,b,g
are ground names and the earlier slots, including the slots at p.
All later binders are internal to E. With w = I it is the original
suffix. The copy Lₚ has precisely the value `Eₚ(I)` because both
labels have the same allocator in this test. Thus the changed
suffix at p is exactly `Eₚ(K (Eₚ(I)))`. The local lemma applies.
A jump through an earlier slot is covered by the relation on that
slot, even if it re-enters a callback with a different first switch.

This finishes the induction. Term induction also covers the surrounding
row context. Before, a successful test therefore excludes at most
one cut. This is a bound per row, not per dynamic invocation.

### A false constraint instance passes

Use the following two constraints from
[Definition 2.14](https://hexagonmath.org/pdf/2612.02069v1#page=22).

```text
First_≺({α})       Next({α}, {α}, 0)
```

The first visited position must carry α. The physically last α cannot
be final and must be followed immediately by another α. No nonempty
finite structure satisfies both.

Choose n = m+3. In each uniform test the labels in
both versions of the syntax can all be replaced by α, so we can choose the labels **after**
excluding at most m cuts. Select one of the remaining cuts p. Take
physical and visit order equal and the labels `αᵖ βⁿ⁻ᵖ`. Use the
variant at p throughout.

First reads the first V slot and succeeds. For clarity, here are the
operations of [C2 for e = 0](https://hexagonmath.org/pdf/2612.02069v1#page=24).
Use `g (λy. X π₀ Aα Aβ r)`. An ordinary call forwards its input k.
The U and R slots are I. The other two slots and the reader are

```text
Oα = λu. k u (cb (κ₂ k) I I I I) u
Oβ = λu. k u b u
Vα = λu. cb (κ₁ k) I I I (K u)
Vβ = I
r k w = k (wV y) (wO b) (wR b).
```

On the ordinary call the terminal state is π₀. The V word visits
every site. At any α it switches to π₁ and deposits the rest of
the scan on R. For an α before p the switch is too early to change
the reader. The O scan passes through that position. Its immediate
successor is α, so the next switch selects R and returns the deposit.

At p the terminal state instead returns Lₚ. This is the ordinary
suffix with the next site labelled α. Its O scan therefore also
switches to π₂ at that successor, retrieving the same deposit.
The earlier R slot is still in scope. There is no extra outer V
test of the new α. All actual positions after p are β and pass.
Hence the result is y, proving the proposition. The substitution
uses no extra symbol, type variable or capture. The J product now
passes on a false instance.

### Checks and boundary of the argument

[replay.py](replay.py) builds the actual typed terms. From the root run

```sh
python3 -B experiments/closed_children_overnight/j_five/replay.py
```

The core has 33 rows. It includes Shape, Scrub, four Word and four
Ring rows, one constant marker, three marked returns, three Wrap rows,
three returns with all three arguments equal, all six directed versions
of Cover, five structural queries, First and Next. The canonical
sequences are ααβ, ααββ and αααβ. There is also a check of αααβ
visiting 2,4,1,3. For each sequence both the original and the changed
versions were checked. All four originals fail Next. All four changes
pass the entire product. For the nontrivial visit order both α's before
p still have actual α successors and the first visited position is α.

Three additional rows help identify the boundary.

* With the end bit 1, a genuine all-α sequence passes. The original
  α-prefix followed by β still fails. Its last α has a wrong successor.
* With root π₂ let the allocator send π₀ on π₂ and π₁ on either other
  projection, with zero slots. The reader asks for `g (λx. k x x x)`.
  This is a test of the third kind. It detects exactly the change at
  cut 2. There the inner result is a further `g I`.
* A **mixed** test detects every listed change. Inside `g (λy. ...)`
  send π₀ on every ordinary call. Give out the O slot
  `λu. cb (λx₀ x₁ x₂. b) (K y) Z Z Z`. The other slots are Z.
  The reader returns `k (wO b) b b`. At the first site O now puts a
  dead state into an earlier position while the last position still
  has a live projection. In the original the first O slot returns y
  on re-entry. Each altered selector looks first at the dead s₁.
  This test is outside the proposition and fails even on the honest
  length-one chain. It does not supply a solution to the problem.

**PASS** on Python 3.9.6. Nine candidates including the positive
all-α control, 36 rows each. All 324 individual results agree between
β-normal η-long comparison and direct three-colour evaluation. Nine
actual products were checked by long forms, including the positive
control with the other end bit. Both evaluators share the typed term
constructors. A strict evaluator originally exceeded the 200,000
visit budget on unused branches. The direct model now delays its
arguments. Both final checks raise an error on exhaustion at 200,000
steps per term. No search, Lean build or full replay.

**Open.** The obstruction uses a particular state representation and
label-uniform tests. A successful repair could exploit mixed states,
checks distinguishing labels, a different witness, or properties of
the PCP image. An independent reader should first check the local
lemma under re-entry and the repeated use of the original prefix
variables in the copied suffix.
