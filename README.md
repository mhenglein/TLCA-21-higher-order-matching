# TLCA 21. Higher-order matching with many atoms

**Is [higher-order βη matching](https://tlca.di.unito.it/opltlca/opltlcasu28.html) decidable with arbitrarily many base types? No.** Even one atom suffices for undecidability. [Vincent Padovani](https://doi.org/10.1017/S0960129500003108) proved decidability through order four. [Takeshi Tsukada](https://hexagonmath.org/pdf/2612.02069v1#page=4) first proved undecidability at order five by binary Post correspondence. Atoms have order one.

**New independent proof.** We turn a binary queue controller into one equation with **one fifth-order unknown used many times**. Both sides are constant-free over one atom. The target is always Church two, `λf x. f (f x)`. The equation has a solution exactly when the controller accepts.

**[Read the queue proof (PDF)](paper/queue-five.pdf)** · [LaTeX](paper/queue-five.tex) · [Source ZIP](paper/queue-five-source.zip) · [Lean theorem](research/queue_five/QFMachine.lean#L46) · [Checks](research/queue_five/integration.md) · [Internal review](reviews/queue-five.md)

[Guide to the results (PDF)](paper/matching.pdf) · [Guide LaTeX](paper/matching.tex) · [Earlier papers](#earlier-results-on-bounds-and-decidable-fragments) · [Reproduce](#reproduce)

## Independent proof by queues

In the [four-state example](research/queue_five/QFControls.lean#L81), the only accepting path writes 1, reads 1 and stops. Require a read of 0 instead and [no solution exists](research/queue_five/QFControls.lean#L54). Both four-state examples print 57 occurrences of the same unknown. The tests force a candidate to use the oldest pending bit, even if it copies a call or refers to an older variable.

* [Lean proves both directions](research/queue_five/QFEquation.lean#L100) for closed and open replacements, including terms with extra constants and arbitrary subterm orders. The [maximum subterm orders](research/queue_five/QFBounds.lean#L79) are 5 on the left and 3 on the right. Every accepting run gives a constant-free closed witness with maximum order 5.
* The [printer](research/queue_five/QFPrinter.lean#L94) computes the actual input. The [machine proof](research/queue_five/QFMachine.lean#L58) also rules out a recognizer for negative closed instances. The [recovered log](research/queue_five/QFStable.lean#L197) is unchanged by further substitution in an open solution.
* With `m` states the printed left side contains [`41 + 4m` occurrences](research/queue_five/QFOccurrences.lean#L86). The unknown's arity also grows. **This proof gives no single-occurrence result.** With one occurrence in long normal form, [a separate procedure](research/once_five/rigid/RigidSix.lean#L61) decides matching through order six. [Church one gives hardness at seven](research/once_five/boundary/PrintedOrder.lean#L165). How far the queue test count can be reduced remains open.

To replay order five with Python 3.12 and the [Lean 4.36.0 release](lean-toolchain), including Nanoda, run from the repository root or the unpacked ZIP.

```sh
python3 -B scripts/reproduce.py queue-five
```

The [verification record](research/queue_five/integration.md) covers 66 modules, 413 exact theorem axiom sets, a fresh Lean replay, both export kernels and finite controls. Use `python3 -B scripts/paper.py --only queue-five` with Tectonic 0.17.0 to rebuild the paper.

### Earlier queue proofs

**[The order-seven proof](research/undecidability/AdvDirectWitness.lean#L371)** also uses one atom and Church two. It supplies closed registers. Every subterm of the equation and a complete family of pure witnesses has [order at most seven](research/undecidability/AdvDirectFragment.lean#L253). The [machine theorem](research/undecidability/AdvDirectMachine.lean#L266) and [separate replay](research/undecidability/README.md#reproduce-the-checks) remain available.

**Why the extra test matters.** A callback asked for 2 can cheat by returning an older 2. Test it again at 1, then multiply its answer at 2 by the square of its answer at 1. The identity gives 2. The constant answer gives 8. The [general argument](research/undecidability/AdvDirectPolynomial.lean#L123) handles any number of captured values and arbitrary typed callbacks. A [finite printer and diagonal argument](research/undecidability/AdvDirectMachine.lean#L225) produce a valid problem on which a proposed decider says no exactly when a solution exists.

**[One occurrence and Church two suffice](research/undecidability/numeral.md).** At order nine, [Lean proves undecidability for every fixed Church numeral at least two](research/undecidability/AdvNumeralMachine.lean#L196). The unknown occurs once before and after normalization. [Excluding a single answer](research/undecidability/AdvAvoid.lean#L202) handles nested calls and preserves the target.

The [observer argument](research/undecidability/marker.md) also gives [one call at order nine](research/undecidability/AdvMarkerMachine.lean#L132) with target `λf x g. g (f (f x))`. Its [key lemma](research/undecidability/AdvMarker.lean#L159) first cancels the outer `g`, then makes each remaining call return a constant. With repeated calls the same target works at [order seven](research/undecidability/AdvMarkerMachine.lean#L98). All these results allow a single atom.

**Why did the direct proof use order seven?** A register can pass through a numeral or replace it with one. [Order four is the minimum](research/undecidability/selector.md) for hiding that choice from the candidate while allowing the two numerical tests. With lower-order codes, a candidate can read one slot and skip both games. In a [three-colour example](research/undecidability/AdvSelectorQueue.lean#L376) this passes all 44 tests on a board with no winning plan. The limit concerns this register design.

The [earlier order-eight proof](research/undecidability/packed.md) uses two atoms and accounts for [returns to older continuations](research/undecidability/control.md). Its [order-ten refinement](research/undecidability/origin.md) identifies the source of an observed value.

[Compare the original queue proof with the Tsukada transfer](research/scans/common/README.md). The joint Lean check uses the first queue construction and the order-five transfer. It verifies that both encodings preserve the same problem and the same notion of solvability. The queue proofs use only Lean's core and local modules.

[Earlier proof guide](research/undecidability/README.md) · [The direct equation](research/undecidability/direct.md) · [Reproduce with Lean and Nanoda](research/undecidability/README.md#reproduce-the-checks)

## Tsukada's reduction and extensions

Our [Lean proof](research/scans/README.md) transfers Tsukada's reduction to our formulation of matching. It gives a single ground equation with one fifth-order unknown over one base type. The following extensions build on his reduction.

* [Even if the equation passes every finite model test in this family](research/scans/limit.md#undecidable-even-with-the-promise), solvability remains undecidable. [No computable bound on width suffices](research/scans/ScanLimitEstimate.lean) under the same promise.
* **[Every closed pure target over one atom, at every order](research/fixed_target/functional.md).** Remove the leading lambdas from the β-normal, η-long form. A variable gives a decision procedure. An application gives undecidability with one unknown. For example, `λf x. x` is decidable, while `λf x. f x` and `λh. h (λx. x)` are undecidable.
* [Lean verifies both constructions](research/fixed_target/FixedAll.lean#L47). If some argument uses a variable bound outside that argument, order five suffices, or seven with one occurrence. If all arguments are closed and the body is an application, the corresponding orders are six and eight. The bounds concern the unknown. The occurrence count holds before and after normalization. [Two inequalities](research/fixed_target/branch.md) give the exact state test for the closed case.
* [A fixed identity target](research/fixed_target/README.md) suffices at order five. At order seven the [one-call version](research/fixed_target/FixedOnce.lean#L112) has the form `λf x. Z k = λf x. f x`. The argument k can use f and x.
* [A classification of ground targets](research/fixed_target/ground.md) covers all fixed lists over a leaf a, unary c and binary p with one shared unknown. For example, `c (p a a)` is decidable at every order, while `p a (c a)` is undecidable at order five.
* [Two interpolation equations](research/fixed_target/interpolation.md) with closed arguments and targets `a` and `c a` suffice at order seven. Each left side uses the unknown once.
* [In pure contexts](research/fixed_target/observation.md), agreement on whether the result is Church zero is decidable. For any fixed positive numeral, the same question is undecidable already for two terms of order six.

[Transfer theorem](research/scans/ScanMachine.lean) · [Check the transfer](research/scans/README.md#reproduce) · [Check the extensions](research/fixed_target/README.md#reproduction-and-scope)

## Earlier results on bounds and decidable fragments

The two papers predate these undecidability results. Their proof audits and restricted algorithms are separate from both negative proofs.

**[Matching bounds and partial verification (PDF)](paper/paper.pdf)** · [LaTeX](paper/paper.tex) · [Lean proofs](formal) · [Verification report](results/verification.json)

**[Audit of Stirling’s proof (PDF)](paper/audit.pdf)** · [LaTeX](paper/audit.tex) · [Source notes](research/stirling.md)

[A test of the direct βη transfer](research/undecidability/experiments.md#one-negative-source-one-positive-equation) of an earlier β-only reduction found one witness that works for every rule count. The queue proof uses a different encoding.

[A fixed equation can require 2ⁿ tests](research/undecidability/branching.md) to check a body below a prescribed depth-n prefix. The equation itself admits a constant solution. [Three calls](supplements/proof.md) to the same unknown can have a width-one answer for every pair, yet require width two together.

[Paweł Urzyczyn’s question](https://tlca.di.unito.it/opltlca/opltlcasu28.html) cites [Colin Stirling’s claim of decidability](https://lmcs.episciences.org/757/pdf#page=3). The audit tests a size estimate. The independent reduction establishes the negative answer. Simple and polymorphic retractions are separate questions.

**Decidable fragments.** For positive simply typed βη matching, Lean proves termination, soundness and completeness through order four and for [some inputs at every higher order](formal/CellDecision.lean). Atoms have order one. Unknowns share one substitution, the target is closed and each atom has a spare constant. [Exact conventions](research/problem.md).

**Unary callbacks at arbitrary target height.** [Lean computes a sufficient width](research/relay.md) when each direct parameter of an unknown has order at most three or type `((o → o) → … → (o → o) → o) → o` at any atom o. [The decision](formal/RelayDecision.lean) allows sharing and repeated calls. It covers the [growing-width and reentry examples](formal/RelayExamples.lean).

**First visits.** [Lean partitions static trials](research/trace-cuts.md) into groups. Above a threshold computed from the types, one term per group at width n gives one term for all trials at width n. Each group has a common order of first visits. A sufficient width inside a group remains open.

**Compatible calls through order six.** [Lean decides matching](formal/CompleteHeadDecision.lean) when the calls to each high-order parameter slot fit a common pattern after cutting at rigid heads. [The proof](research/completions.md) bounds the total uses of those parameters by the number of heads in the normal target. [Examples](formal/CompleteHeadExamples.lean) include nested calls and a solvable order-five input outside the check.

**One operation per callback.** [Lean decides matching](research/stretch-operations.md) when each direct parameter has order at most three or takes any positive number of callbacks, each receiving one operation of the same positive ground arity at the same atom. This extends [the unary case](research/callback-width.md). [Examples](formal/StretchExamples.lean) cover both verdicts, reentry and growing width.

**Different result atoms.** [Lean decides a fragment of unbounded order](research/sides.md). For each variable head of order above three returning o, at most one argument may return o. That argument takes only unary o → o inputs. The check recurs under binders. [One bounded term](formal/SideSuite.lean) preserves all qualifying tests at once. [Examples](formal/SidePair.lean) give both verdicts at order seven.

**Repeated first-order calls.** At every order, [Lean bounds nested repeats](research/selector-use.md) of order-two variables across a minimum solution by the target head count minus one. The [growing-width family](formal/SelectorUseDepth.lean) has a unique long solution with zero repeats. Its required width still grows.

**Several operations in one callback.** [Lean decides another fragment](research/loft.md) through order six. Each high variable takes one callback. The callback receives ground inputs and operations, each acting on a function of ground inputs. The sorts and arities can differ. [Both verdicts](formal/LoftPair.lean) occur beyond six earlier checks.

**The printed size bound fails.** [Stirling’s Theorem 9.11](https://lmcs.episciences.org/757/pdf#page=49) allows at most 16,777,216 applied heads along a branch for an [order-seven pair of interpolation equations](paper/audit.pdf#page=9) over one atom. Both equations use the same unknown. Every long solution needs more than 268,435,456 on some branch. Our witness uses at most five free functions at any one subterm. An [order-nine pair](paper/audit.pdf#page=13) also rules out simply adding the proof’s allowances. The separate reduction above establishes undecidability.

**Combining tests under binders.** [Lean gives strictly cheaper tests](research/choices.md) when a ground template combines children and one child alone fails. [An order-five pair](formal/ChoiceGates.lean) forces a choice that needs more than independent selections.

**Nested calls at order five.** For one fixed equation, [Lean proves](formal/NeutralUpper.lean) that testing a body below n nested calls can require exactly 2ⁿ tests. [The equation](research/branches.md) has a constant solution if we can change the prefix.

**One term for a list of leaf tests.** At every order, [Lean recovers one term](formal/GroupLeaf.lean) agreeing with a column of the relaxed search on any fitting list of inside calls testing individual leaves. This includes misses. [A failure must involve a structured code](research/group-loss.md).

**At the first structured target.** At `F a`, [six fixed observations](research/six-rows.md) can pass the relaxed rules at any prescribed budget yet admit no common term. The types have order at most four and their arity grows. This concerns grids of inputs.

**Mixing assignments.** If mixing two successful assignments always succeeds, [Lean lets us merge positions](formal/MeetRestore.lean) even when every input matters. [The rule covers all positive Church numerals](research/meet.md) for a rigid application to a leaf. **General termination remains open.**

**New audit result.** [Figure 8](https://lmcs.episciences.org/757/pdf#page=31) uses the wrong saved data at position 21. [Both corrected runs](paper/audit.pdf#page=21) still win. A [separate example](paper/audit.pdf#page=22) shows why a replay needs the saved return address.

<details>
<summary>Evidence for the numerical counterexamples</summary>

**What Lean verifies.** [Both pairs](formal/StirlingBound.lean) have closed long witnesses by β reduction. The lower bounds cover all closed long βη solutions, for any play count up to two. Lean checks the parameters, the [arithmetic](formal/StirlingBoundArithmetic.lean) and exactly two complete plays for each closed long candidate under the [specialized rules](formal/StirlingBoundTermination.lean). [Sections 14–15 of the audit](paper/audit.pdf#page=14) explain how these definitions correspond to the article. The proof works symbolically. The [small checks](research/table_check.py) use reduced tables.

</details>

<details>
<summary>Research guide and earlier results</summary>

**Compressing a word of unary variables.** At target `F a` [one function suffices](formal/OrderWordPack.lean) to store any one word and feed it back through the original expression. [Two opposite readings](research/word-blocks.md) can defeat this change of context. At `F (F a)` [one reading can already require n functions](formal/OrderWordFamily.lean). These examples have terms.

**Combining answers.** [Lean proves](formal/ForkEscape.lean) a constraint on a shortest failing list of calls. A term taking two ground answers that keeps every required result on two copies of it must choose the same input on every call. [The proof and its limits](research/fork.md) also explain what follows for groups. **General termination remains open.**

**Testing the original target.** [Lean proves](formal/RootStable.lean) that one test for the original target works at every search budget. If a negative input escapes every finite test, one unknown resists every closed replacement. A call exposing the loss can depend on the replacement and stay fixed across budgets. [On paper](paper/paper.pdf#page=223), this narrows the stopping problem to finding one term that works across the groups.

**A limit on reducing the order.** [Theorem 152](paper/paper.pdf#page=230) shows why combining local readings of order at most two can fail. In the one-atom example below, one reading must already detect every switch on one call. This paper result leaves open a reduction using extra information from a shortest failure.

**A test that fails at one atom.** In [the equation X h a = h a](paper/paper.pdf#page=213), consider applying a function once or twice. [Lean checks](formal/StarTest.lean) that both choices pass the same tests for preserving a ground input once the query table fits. Yet one fixed output can depend on arbitrarily many such choices. This rules out using those identity tests alone to group functions.

**A stronger grouping test.** [The paper](paper/paper.pdf#page=214) varies one input at a time on a full product. The resulting groups [respect application](paper/paper.pdf#page=219). Lean checks the [key step for images](formal/StarImage.lean). The [limiting partition](paper/paper.pdf#page=217) and [what two different classes force](paper/paper.pdf#page=218) are paper results. We still need to recover one term across the groups.

**Finding the argument with three rows.** [Lean identifies a fixed head position](formal/RouteHead.lean) when smaller codes cannot explain a loss. Two rows locate it and the remaining rows allow arbitrary inputs. [How far leaf agreement gets us](research/routes.md).

**One argument for all calls.** If smaller pieces cannot determine a function’s output tests, [Lean proves](formal/CallRoute.lean) that one argument position supplies the head for every valid call, provided the finite table fits. The [argument type has lower order](paper/paper.pdf#page=205). Its value can change between calls. This leaves general termination unresolved.

**Which functions can vary together?** Mixing such a function with one determined by smaller pieces can make [one output depend on arbitrarily many choices](formal/CallRepeat.lean). A [paper proof](paper/paper.pdf#page=208) shows how to group other functions connected through a common expression. [Both grouping rules are computable at a fixed budget](paper/paper.pdf#page=212). We still need to rule out [failures across the groups](paper/paper.pdf#page=211).

**Stopping condition.** [Theorem 126](paper/paper.pdf#page=186) narrows what could make the search run forever. A missed negative input would force arbitrarily long sequences of function variables that valid calls can tell apart. The leading parameters stay fixed. [Lean checks this implication](formal/BlockGrowth.lean) for targets with or without binders. [On paper](paper/paper.pdf#page=193), many failures share one concrete call and the same ground inputs. We still need to rule out these failures or find another stopping argument.

**Where a lost result comes from.** Compare two calls to the same function. Suppose the inputs agree on every test for a proper subtree of an output code. If that code is lost, [Lean proves](formal/CallTransmit.lean) that an input must lose the **same code at the same slot and result atom**. [The paper](paper/paper.pdf#page=201) uses this to narrow the remaining case to functions that can pass on a whole code. Allowing the identity and a constant to vary freely together breaks one proposed bound [already at one atom](paper/paper.pdf#page=203).

**Earlier test.** [Theorem 122](paper/paper.pdf#page=178) gives a [Lean-checked necessary condition](formal/CallEscape.lean) for a negative input to escape every finite test. For every sufficiently large M, some table with at most M rows must pass a strong local test. Each list of up to M successful calls has a common term, which may differ between lists. No term works on the whole table. Its type must be at least two orders below one fixed unknown. [Two calls on the same row](formal/CallPair.lean) must resist replacement by a common lower call. The grids can change with M.

**Where the calls come from.** Suppose a negative input passes all finite tests. Choose a passing assignment with a maximal set of components represented by closed terms. [Lean proves](formal/CallObstruction.lean) that each remaining unknown resists replacement on every sufficient set of calls defined in [§173](paper/paper.pdf#page=173). With a binder-free target, each must give [two distinct successful replies](formal/CallReplies.lean). We can [count the calls](formal/CallCount.lean). [Two examples](paper/paper.pdf#page=177) show the limits of the count. [A shared path through the replies](formal/CallInputs.lean) identifies an input with an [argument that lacks a common term](formal/CallChild.lean).

**Search at every order.** [Lean checks both answers](formal/OneWorld.lean) of a search that looks for a term and for a finite relation that rules out all solutions. [Packing](formal/Packing.lean) shows that this search finds a rejection exactly when the earlier row test rejects at some budget. [Theorem 107](paper/paper.pdf#page=152) and the [conditional program](formal/LimitTest.lean) isolate the gap. If one fixed assignment passes every finite test and prints the target, must some actual solution exist? **We do not have this implication in general.**

**Which calls need a test?** Lean lets us [change tests under binders](formal/Directed.lean), [use samples at requested types](formal/Samples.lean) and [reuse a variable](formal/SampleFold.lean) under an interpolation hypothesis. Interpolation asks whether agreement with terms on every small sample implies agreement with one term everywhere. [On paper](paper/paper.pdf#page=158) we need this hypothesis only at binders that can recur. [Lean also lets us skip an unknown](formal/Ceiling.lean) when one closed answer preserves every success at its result atom.

**A limit of this approach.** [Two six-letter words](paper/paper.pdf#page=135) defeat interpolation. Keeping all short words restores it [at one atom](paper/paper.pdf#page=160) even for inputs taking a unary function. It [still fails at another atom](paper/paper.pdf#page=166), including on a recurring binder. These paper arguments adapt ideas of Glasson and Steindl. [Finite checks](research/word_check.py) test the constructions.

**Where the proof stops.** [Theorem 70](paper/paper.pdf#page=106) gives a finite check at any order. One version asks for a single term meeting every requirement and can prove a match. A relaxed version lets different groups use different terms. Even with that freedom, failure proves there is no match. A positive instance eventually passes the first test. **We have not proved that every negative instance eventually fails the second.**

**How the tests work.** Using [Jung and Tiuryn’s logical relations](https://achimjungbham.github.io/pub/papers/habil.pdf#page=14), we [characterize the relaxed rule with row maps](formal/RowKripke.lean). Lean proves that passing values can be applied to one another and that failure rules out a solution. A [replacement theorem](formal/RowOrder.lean) tests only arguments that pass with extra probes. [The bridge to the finite algorithm](paper/paper.pdf#page=114) is on paper.

[Theorem 83](paper/paper.pdf#page=120) gives a further necessary condition for a missed negative instance. Along one infinite path, every encoding and decoding by terms using fewer function variables in the fixed type list must lose a successful observation. The witness can differ for each attempt.

[Theorem 76](paper/paper.pdf#page=113) treats a separate path. If a negative instance passes every relaxed check with our two path restrictions, one function must keep returning through the same argument position at the same result atom. The number of function variables that resist identification grows without bound. Other atoms may still occur inside their types. [The two-atom example](paper/paper.pdf#page=107) needs two requirements together to rule out a match.

**Testing a given replacement.** We can [compare two given terms through order five](paper/paper.pdf#page=94) in all contexts asking for one target. This comparison only tests supplied terms. [One fixed input](paper/paper.pdf#page=95) requires growing lists of tests for certain inner bodies even though the whole problem has a constant solution. [Small exhaustive checks](research/row_check.py) reproduce the two counts. These are mathematical arguments and finite checks outside the Lean replay.

**Independent bounds.** [Theorem 50](paper/paper.pdf#page=76) bounds the number of ground subterms that use only a component’s original parameters in a smallest answer with ties broken in favour of spare constants. The count excludes spare leaves. [Proposition 53](paper/paper.pdf#page=82) lets us omit functions confined to certain ground subterms from the estimate. We can [control the width](paper/paper.pdf#page=78) of every piece that returns only leaves in the chosen tests. We also bound [how often a path returns to any given width](paper/paper.pdf#page=79).

**Combining tests in Lean.** [One test](formal/RowMerge.lean) replaces any nonempty group at the same target with the same function values. Keep the ground inputs that agree across the group. Where they differ, use a fresh constant. A body passes the new test exactly when it passes every original test, even under binders. The general stopping argument is still on paper and conditional.

[Proposition 52](paper/paper.pdf#page=80) narrows the remaining difficulty. When two cuts have the same output, an earlier local function can block deletion. In [one example](paper/paper.pdf#page=81) both cuts return the marker, yet deleting the intervening calls changes `F c` to `F(F c)`.

[Theorem 49](paper/paper.pdf#page=72) gives a bound for every long solution, at any order. A call can pass control to another function with access to rigid input symbols turned off. [Lean computes](formal/CallTags.lean) the smallest set of answer positions that must keep access. Its size is at most the number of target heads times the maximum argument depth of the long left term, counting depth zero as one. [One example](formal/CallChecks.lean) attains the bound. Another shows how a restricted call can still produce `F(F d)` through a callback.

The [canonical depth bound](paper/audit.pdf#page=12) in the longer manuscript also fails for the packed family. The [arithmetic discrepancy](research/stirling.md#adding-the-tile-counts) and [binder example](paper/audit.pdf#page=4) are separate from the counterexample. [One fixed-node unfolding run terminates](paper/audit.pdf#page=6). A [modified graph of copies](paper/audit.pdf#page=16) prevents cycles under explicit assumptions. A [replay test](paper/audit.pdf#page=17) works for compatible records from ordinary terms. For positive equations we can [check coverage by counting branches](paper/audit.pdf#page=18) after checking each record. [A partial tree and move counts](paper/audit.pdf#page=19) suffice to check the ordinary plays. We still need to justify restarts and obtain these records from unfolding.

**Why the earlier route stops.** We can decide matching at any specified [width](formal/Whole.lean). Width counts the distinct free functions in a subterm. A computable sufficient width for every solvable instance would give a decider. Undecidability rules this out. [Sections 70–71](paper/paper.pdf#page=70) reduce this to bounding a sequence of failed identifications at one target position. [The search](formal/Search.lean) eventually finds every positive instance.

The [single-use argument](paper/paper.pdf#page=67) and the [width estimate between permitted heads](paper/paper.pdf#page=75) are on paper. In a [smallest failure of a proposed limit](paper/paper.pdf#page=83), every proper application returning a ground value must use a binder introduced on the way to it. [An example](paper/paper.pdf#page=85) needs a growing number of free functions as the target grows.

## Other bounds on paper

* [One target position at a time](paper/paper.pdf#page=86) suffices for a width bound in one solution. [Tests through order four](paper/paper.pdf#page=93) have a computable finite list of possible arguments, up to agreement on every trial. [Finite choices at each call](paper/paper.pdf#page=102) give a conditional decision for a supplied list of tests.
* [Theorem 65](paper/paper.pdf#page=98) bounds the length of certain sequences of deletions in a smallest solution. In particular the same unary variable can be called at most once per level of the target along a path. [Section 101](paper/paper.pdf#page=101) shows why several successive equal width checks on a sublist cannot prove that search has finished.

## More checked results

* Lean [decides repeated calls at one atom](formal/DelayedDecision.lean) for a family with an order-five unknown and any number of nested calls. Every closed ground target of that atom is covered. An extra call changes the smallest example from yes to [no](formal/DelayedZero.lean). The proof [splits a ground argument](formal/GroundSite.lean) according to whether it survives in the output. [Paper, §§57–64](paper/paper.pdf#page=57) · [Proof guide](research/width.md#repeated-calls-at-one-atom).

* For a single unknown, a [second reduction](formal/FeedCheck.lean) recognizes an argument that calls its bound function twice. It reduces a one-atom family of [unbounded odd orders](formal/FeedCases.lean) to order three and gives both answers. [Paper, §§65–66](paper/paper.pdf#page=65).

* Lean [removes arguments from unknown types](formal/Reduction.lean) using the order in which atoms occur along target paths. In a [family of simple retractions](formal/PathCases.lean) this lowers arbitrarily high orders to three and gives both yes and no answers. An [equivalent input](formal/TargetTypes.lean) needs only the atoms in the result type and the types of rigid symbols in the long target. If solvable, it has an answer using only those atoms. [Paper, §§49–56](paper/paper.pdf#page=49) · [Proof guide](research/atoms.md#reading-the-order-of-atoms).

* Lean [bounds the height of a visible unknown](formal/ProjectionList.lean) in every solution. [Finite elimination](formal/Unseen.lean) solves the two repeated-symbol examples after checking one replacement, with 38 candidates each. A [separate test](formal/SharedTest.lean) characterizes when two different calls to one unknown can produce any closed map from an atom to itself. [Paper, §§43–48](paper/paper.pdf#page=43) · [Examples and scope](research/observations.md#visible-calls).

* [Applied rigid heads](formal/Histogram.lean) in a smallest answer take at most as many arguments in total as there are applications in the long target. [Ground leaves](formal/LeafTies.lean) need a second minimization. [Paper, §§37–42](paper/paper.pdf#page=37) · [How the width bound works](research/width.md#local-width).
* For maps from a ground atom, Lean [decides a universal condition for reducing factorization to identity](formal/OpenFactor.lean). For a fresh unary symbol C, matching `G ∘ X = C` with `X : A → B` and `C : A → A` succeeds exactly when B ends in A. A [binary symbol used twice](formal/ProjectExamples.lean) defeats the tested reduction. [Proof and examples](research/observations.md#reducing-a-map-to-identity).
* At every order the [cellular decision](formal/CellDecision.lean) handles targets ending in a ground variable or constant after the leading lambdas of their long form. It adapts [Padovani’s cellular terms](https://arxiv.org/pdf/1210.3599) and handles [several requirements under rigid heads](research/observations.md#projection-targets-at-every-order) together.
* [Removing unknowns with fixed outputs](formal/Residual.lean) preserves solvability. For a single ground constant, [one substitution and one conversion check suffice](formal/Literal.lean).
* [Simplifying repeated calls](formal/Simplify.lean) can preserve every solution. [A family with one unknown called twice](formal/Classify.lean) has an exact description of its possible outputs.
* [Finite tests](research/observations.md#a-computable-test-using-semantic-arguments) cover [both answers at every order from five up](formal/DemandExamples.lean). They include every target for a fixed left term that [forces growing width](formal/Family.lean). Width counts the distinct free function variables in each subterm of a long answer.
* Lean proves a [sharp bound on changes of base type](formal/Tight.lean). A canonical answer packs one closed term per unknown. For a first-order target of depth d, each smallest such answer has at most d + 1 changes per path. Two atoms suffice to force all d + 1. Even a leaf target can require an unused argument of a different type. [Worked examples](research/atoms.md#sharpness-on-canonical-answers).
* The [type test](formal/Mixed.lean) accepts [an order-five input](formal/Cycle.lean) that goes from A to B and back. At any order we can [decide existence at a given width](formal/Whole.lean).

</details>

## Reproduce

All current checks use [Lean 4.36.0](lean-toolchain). Run from the repository root.
With elan, the project pin selects the release. For a standalone installation,
put its `bin` directory first on `PATH` for this shell. For example,

```sh
export PATH="$HOME/.local/share/lean/4.36.0/bin:$PATH"
lean --version
```

The release includes `leanexport`, `leanchecker` and `nanoda_bin`. The
independent queue proofs need no external Lean project. The
[one-occurrence check](research/once_five/boundary/README.md#checks)
and [guide replay](research/once_five/manuscript/README.md#replay) use
the same installation for compilation and both kernels.

The migration preserves the [exact library axiom inventory](formal/axioms.json).
The [equality instances](formal/Syntax.lean#L168) keep list membership
constructive. [Two local edits](research/scans/README.md#lean-436-compatibility)
let the same toolchain check Tsukada’s sources after verifying the archive.

| Result | Command |
| --- | --- |
| [Queue proof, order five, including both kernels](research/queue_five/integration.md) | `python3 -B scripts/reproduce.py queue-five` |
| [Check the published source ZIP](research/queue_five/bundle.py) | `python3 -B research/queue_five/bundle.py --verify` |
| [One atom, order seven](research/undecidability/direct.md) | `python3 -B research/undecidability/check.py --direct` |
| [One call with Church two, order nine](research/undecidability/numeral.md) | `python3 -B research/undecidability/check.py --numeral` |
| [One call with an observer, order nine](research/undecidability/marker.md) | `python3 -B research/undecidability/check.py --once` |
| [Continuations, order eight](research/undecidability/README.md#reproduce-the-checks) | `python3 -B research/undecidability/check.py --proof` |
| [Register bound and order-six counterexample](research/undecidability/selector.md) | `python3 -B research/undecidability/check.py --bypass` |
| [Earlier queue proofs and experiments](research/undecidability/README.md#reproduce-the-checks) | `python3 -B research/undecidability/check.py` |
| [Second kernel check at order seven](research/undecidability/README.md#independent-export-check) | `python3 -B research/undecidability/check_export.py "$(lean --print-prefix)/bin" --direct` |
| [Tsukada transfer](research/scans/README.md#reproduce) | `python3.12 -B research/scans/check.py` |
| [Fixed-target extensions](research/fixed_target/README.md#reproduction-and-scope) | `python3.12 -B research/fixed_target/check.py` |

For the earlier order-seven result, `--direct` checks 35 modules
including the queue reduction, printer and diagonal argument. To check just
the [machine argument](research/undecidability/diagonal.md#the-general-machine-argument),
use `--diagonal`. Its 11 modules use no matching definitions. To recheck
edits, use `python3 -B research/undecidability/check.py --direct --edit`.
This caches local objects, checks the axioms and skips fresh replay.
Use `--reuse` to include replay with trusted local objects. The fixed-target
checker accepts the same two options and keeps a separate cache. Both
default to a clean build. Add `--jobs 1` to limit memory.

### Earlier formal library and paper builds

Use Python 3.9+, [Lean 4.36.0](formal/lean-toolchain) and Tectonic 0.17.0 on PATH. Run from the repository root.

```sh
python3 -B scripts/check.py
python3 -B scripts/paper.py --verify
python3 -B research/table_check.py
python3 -B research/row_check.py
python3 -B research/column_check.py
python3 -B research/word_check.py
python3 -B research/edge_check.py
python3 -B research/pattern_check.py
python3 -B research/component_check.py
python3 -B research/star_check.py
python3 -B research/move_check.py
python3 -B research/neutral_check.py
```

The first command compiles 804 modules from scratch, checks the [exact axioms](formal/axioms.json) of 4,373 named theorems, checks 79 [example outputs](scripts/Smoke.lean) and replays all imports with Lean’s own kernel. Only `Init` and local modules are needed. The [earlier paper on bounds](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/b98f9fa7c6772244c01b64d598ec009fc6861847) and the [audit](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/0b6e4ae2e9a468af5b0d03f61ecbbb149166ed98) link to their checked Lean revisions. The full search bounds can be impractically large.

For local edits to the earlier library, `python3 -B scripts/check.py --edit` reuses unchanged objects, checks axioms and runs the examples. It skips fresh replay and leaves the report unchanged. Use `--reuse` for a replay from trusted local objects. The export checker always builds from scratch. Both the earlier library and the export checker accept `--jobs 1` to limit memory.

The second command rebuilds the order-five paper, the guide and both earlier PDFs from LaTeX and compares bytes. Omit `--verify` to write all four PDFs. Use `--offline` with cached TeX resources. The third command checks reduced table examples and arithmetic for the audit. The fourth checks the two exact test counts for one through four binders. The fifth checks the [Boolean tables and common head examples](research/column_check.py). The sixth checks all 103,823 assignments of three variables in the word example, selected larger cases and [three tests of a higher input](paper/paper.pdf#page=149) on two smaller complete pools. It also tests the choice of a marked occurrence and the [two-terminal construction](paper/paper.pdf#page=166). The seventh checks abstract pairs of edge records for [the audit](paper/audit.pdf#page=16). The eighth checks [pattern selection and renaming](paper/paper.pdf#page=197) on 18,432 small row cases. The ninth checks all 4,096 Boolean tables in the [example about connected components](paper/paper.pdf#page=210). The tenth tests the [sensitivity estimate](paper/paper.pdf#page=215) on two products of paths and the deletion argument on 32,768 word tables. The eleventh [replays the two games](research/move_check.py) and checks up to 32 visits to one leaf. The last checks the [unary substitution and deletion rules](research/neutral.md) on small trees.

To check just the two numerical counterexamples with their dependencies, run [the smaller check](scripts/check_stirling_bound.py) with `python3 -B scripts/check_stirling_bound.py`. It builds 18 modules, checks the 190 new theorem declarations against the three allowed axioms and replays the imports. The full check above compares exact dependencies theorem by theorem.

[Proof guide](research/proof.md) · [Results and counterexamples](research/INDEX.md) · [Stirling and retractions](research/stirling.md) · [Sources](research/sources.md) · [Current work](STATE.md) · [Queue review](reviews/queue-five.md) · [December 14 review](reviews/2026-12-14.md) · [Earlier review](reviews/2026-12-13.md)

Codex produced the development and text. There has been no external peer review.
