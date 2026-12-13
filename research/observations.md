# Positive tests for one closed term

There is a second reduction of the all-order problem. It isolates a question about **one** term applied to several lists of arguments. The search still needs an effective bound. This account uses the [input conventions](problem.md) and [target model](proof.md).

## What the tests preserve

Fix the finite model F for the target. An observation at a ground type either succeeds with a code or fails. Write p ≤ q when any success of p is the same success of q. A failure on the left imposes no condition. The goal succeeds, so this is enough to preserve a match.

In a context Γ, lift ≤ to the values at every type. At ground type compare the two tables at the length of each context extending Γ by a level-preserving renaming. At an arrow, in every such extension, apply the two functions to the values of any two related syntactic arguments and compare the results recursively. The syntactic condition matters. It excludes arbitrary semantic tables from the tests.

Reflection preserves the order on neutral readback and quotation preserves the order on values. This follows by induction on types. On neutrals an application can succeed only when both parts succeed. At an arrow, quote with the same reflected variable after extending the context. The substitution lemma then shows that related replacements of the unknowns preserve the order on the whole left term. Taking the identity substitution gives self-relatedness of terms. Transitivity follows by induction on type, inserting the middle function at the original argument. [Positive.lean](../formal/Positive.lean) proves these statements and the resulting preservation of solutions.

To compare a value x to the denotation of a term t, it suffices to test both with *identical* syntactic arguments through to ground type. For the induction at an arrow, fix the same first argument u and apply the induction hypothesis for the result type. Now compare t applied to u with t applied to a related v by self-relatedness of t. Transitivity gives the required conclusion. This is `promote` in [Probes.lean](../formal/Probes.lean).

## Why the number of tests is bounded

A probe of type A is an open context and an argument list taking a term of type A to a ground result. Its key consists of the context length and the function from semantic values at A to ground tables induced by the list. Only lengths below the frame limit L can succeed. All atoms use the same carrier of ground tables in this model. Types are still checked before forming a key.

For a fixed closed t choose one successful probe per key having any success on t. There are at most L times the length of the enumeration of functions from values at A to ground tables. Each result code lies in the finite target pool. A term u passing these tests has the same output by conversion on every chosen probe. Every other success on t shares a key with one chosen probe, hence has the same successful observation on u. Apply `promote`. The theorem `finite_tests` gives an existence proof. It neither enumerates the syntactically realizable keys nor bounds the sizes of their representatives.

A [rigid cut](rigid.md) also works here. For each probe the argument terms remain unchanged and hence safe. The exceptional indices for its result have length at most the result head count. Concatenate these lists and choose one missing index. [Uniform.lean](../formal/Uniform.lean) proves `preserve_layer` for every closed long term, at arbitrary order.

## Exactly what remains

[InterpolationBound.lean](../formal/InterpolationBound.lean) defines `SuiteBound P A n`. For every reduced-alphabet long term t at A and every list within the key bound, require the following. If each probe context is short enough and each result on t lies in the pool, some reduced-alphabet long u with at most n nested function binders passes the list. This includes lists which need not come from an input match. It is a sufficient condition.

Given a computable n for each P satisfying that condition for every unknown type, replace the components of a solution separately. The order above preserves the match. [Expense.lean](../formal/Expense.lean) then bounds ordinary search depth. The conditional theorem `Positive.decision` makes the missing hypothesis explicit.

## A failed shortcut

The [fourth-order argument](fourth.md) controls the number of independent ground inputs. The same bound cannot apply to independent function inputs. Fix a ground constant c with serial 1 and its finite target model. In a context of n unary functions consider

    f₁ (f₂ ( ... (fₙ c) ... )).

At all identities it returns c. Change any one function to the constant returning the spare of serial 0. The result now differs. Both assignments are supplied by actual terms. Any list of positions determining the result over all admissible assignments must include every position. [Obstruction.necessary](../formal/Obstruction.lean) checks this for every n. An actual matching problem may constrain the assignments that can occur together.

[Section 14 of the paper](../paper/paper.pdf#page=14) gives an [actual matching family](width.md#the-target-can-force-unbounded-width) in which independent choices are forced at one subterm. Its target grows with the number of choices. This is distinct from the semantic example above with one fixed target.

## A computable test using semantic arguments

[Paper, §§15–17](../paper/paper.pdf#page=15) · [Core theorem](../formal/DemandDecision.lean) · [Combined test](../formal/AllTests.lean) · [Counterexample](../formal/Reentry.lean)

The tests above use actual argument terms. Here the arguments are finite tables. This gives an executable sufficient condition. It can fail because the finite model contains tables with no defining term.

For any type A, a raw path supplies arguments and a slot through to a ground result. A test is a path whose arguments are **valid**. At ground types every value is valid. At a function type a value f is valid if two conditions hold.

1. Every f(x) is valid.
2. Suppose f(x) succeeds at a raw path p with output c. Some list of successful tests on x forces that same output at p when we replace x by any y passing those tests. The sum of the head counts of the test results is at most the head count of c.

These definitions only use the smaller domain and codomain types. Each success costs at least one. The list search in [Ask](../formal/Ask.lean) is finite. [Access](../formal/Access.lean) recurses on type. [AccessView](../formal/AccessView.lean) proves that reflected constants and variables are valid and that any successful quotation can be forced by one test. A candidate itself need not be valid.

For a matching input P, take every assignment of semantic values giving a successful target readback. For each such assignment choose a list of successful tests for each unknown. They must together force the target readback for every replacement assignment. [Demand.guard](../formal/Plans.lean) checks for such lists with budget K **per unknown**. Using all successful tests gives [Demand.sufficientTests](../formal/AllTests.lean). It succeeds exactly when some K works. All arguments and replacement assignments here range over the full finite tables, even when a table has no term.

### Why the width stays bounded

A request fixes one environment of valid values and one path. Require tests on long components and raw paths on their neutral application prefixes. Preserve all successful requests at a node. A lambda extends the environment, keeping the total cost. For f u, validity of the neutral f lets us ask for lists on u of no greater total cost. [Rebuild](../formal/Rebuild.lean) first constructs u′ meeting these lists. Next it asks f for the original outputs on u′ with the original suffixes. Those requests succeed by the first step. The argument and function lists each cost at most K. We never require their sum to fit K.

After assembling a node, merge variables of the same type having the same vector of values across its requests. This renaming preserves evaluation at these environments. It cannot increase the width of any child. The [profile count](../formal/Profiles.lean) enumerates all vectors of length at most K for each arrow type in the finite subtype list. Thus a successful semantic test condition supplies a sufficient width for one actual solution whenever any solution exists. [Demand.sufficient](../formal/DemandDecision.lean) makes this implication explicit. We use [the exact width decision](width.md) on the original syntactic input.

### Examples and use

* [Demand.shared](../formal/DemandExamples.lean) accepts the fixed left term from both width examples for every closed ground target. Requiring many different values across environments is compatible with an effective bound.
* [Dispatch.higher](../formal/Dispatch.lean) uses the two arguments λk.k F₁ and λk.k F₂, where the function constants can have arbitrarily high order. Every type in the family fails the earlier atom check. [Demand.both](../formal/DemandExamples.lean) proves positive and negative verdicts at every unknown order from five up.
* One hidden call is enough to defeat both checks. Put I = λx.x and h = λk.k (λx.k I). Then U h = d is solved by λ_.d. At the one-slot target model take k(q) = q(d). The output h(k) is d and has only one head. Given any successful test at q, replace k by a table that returns d only at q. If q is I the second call leads to a constant d function, distinct from I. Otherwise the outer call receives the constant failure function, distinct from q since q(d) succeeds. Thus the replacement fails. No allowed list at this step can force success. A table for U that recognizes only h now has no successful test. [Reentry.rejected](../formal/Reentry.lean) proves that even enlarging the budget at the root cannot help. This failure concerns the full-table test, not solvability.

Use `Demand.check? P` for the combined decision. The return values `some true` and `some false` are conclusive. A return value of `none` means both checks failed. For a chosen budget use `Demand.decide? P K`. [Smoke.lean](../scripts/Smoke.lean) evaluates the latter on small positive and negative inputs, and checks the validity of the three forms of call. The large examples use proofs for all n. Enumerating their full tables is impractical.

## Removing a repeated call

[Paper, §§18–20](../paper/paper.pdf#page=18) · [Relation](../formal/Watch.lean) · [Rule](../formal/Absorb.lean) · [Executable pass](../formal/Contract.lean) · [Extended decision](../formal/Simplify.lean)

Use `Focus.check? P` for the extended test. It keeps every verdict of `Demand.check?`. If that gives no verdict, try one pass per distinct result atom in the result and the input palette of subtypes. Then retry the earlier algorithm. A verdict in either direction is exact. The smoke tests run the whole decision on small inputs. At high orders they execute the pass and check concrete substitutions. Lean proves the general verdicts without expanding the large tables.

For a chosen atom i, count the result of each full long term after its leading lambdas. Continue into each argument separately. Do not count the intermediate function prefixes. If i occurs at most once on each branch, one can replace k (λz.k x) by k x for k of type (T → i) → i and x of type T → i, where z is fresh. This is an equivalence of matching against a target satisfying the condition. It need not be βη equality. With k(q) = C(q d) and I the identity, the nested call on I produces C(C d), while the direct one produces C d. [Both sides and the rejected change](../formal/RepeatExamples.lean) are checked.

The proof tests for one target subtree at one slot, chosen afresh for each position returning i. At i compare values by implication of passing this test. Elsewhere compare the tree structure recursively. Functions must take related inputs to related outputs. This applies to rigid heads and to all closing terms. An arbitrary full table need not even be related to itself. The proof cannot justify changing such a table.

The earlier U h = d becomes U (λk.k I) = d and now passes. In contrast, [U (λk.k (λx.k (λy.x))) = d](../formal/DependentCall.lean) is missed by this check. Though solvable by a constant, its hidden argument depends on x. The input is already long. This rules out universal coverage of this pass followed by this test.

[Two independent branches](../formal/TwoCalls.lean) give a less trivial application. Use distinct atoms A, B, a rigid P of type A → A → B and hⱼ = λk.k (λz.k (λw.dⱼ)), where z and w have arbitrary common type T and dⱼ has type A. For P (U h₁) (U h₂) = P dᵣ dₛ, [the answer](../formal/Classify.lean) is exactly r = s or (r,s) = (1,2). If r differs from 1, observing the tag dᵣ forces the second output to equal the first. The other direction uses the tag dₛ. Siblings may have the same atom even though this atom never repeats along a branch.

## Choosing a fixed output

[Paper, §§21–23](../paper/paper.pdf#page=21) · [Selector](../formal/Select.lean) · [Reduction](../formal/Remove.lean) · [Fixed-output procedure](../formal/Residual.lean)

For the fixed-output step use `Focus.answer? P`. Like the earlier procedures it returns `some true` for yes, `some false` for no, and `none` when it gives no verdict. [Theorems](../formal/Residual.lean) show that it keeps all earlier answers. Use the Boolean `solveRest` as a decision only under its stated hypothesis. It substitutes false for a missing verdict.

The [branch count](../formal/Visits.lean) exactly characterizes safety on normal readbacks. At the first marked result of an atom i on each branch, record the subtree and the number of lambdas crossed. An output x is usable if it is a closed ground term at i, its own depth-zero readback contains no strict argument ending in i, and every recorded subtree has that property and equals the readback of x at the recorded depth. If the list is empty, choose a spare.

Otherwise [decode the first subtree](../formal/Decode.lean) in a context padded to that depth, close its dummy variables with spares, and check the proposal at all positions. A failed decode proposes the spare too. A usable x would read back in the padded context with exactly the given code. Decoding inverts coding, so closing would produce a term convertible to x. This proves completeness for usability. An arbitrary successful decode by itself guarantees nothing about closure. [A captured variable](../formal/DepthCases.lean) fails the final test.

Fixing any unknown ending in i to ignore its inputs and return x preserves solvability. At each observation its new value always hits. Every former value is therefore related to it. [Recover equality](../formal/Outputs.lean) at the recorded positions and under the remaining structure. The [smaller equation](../formal/Residual.lean) keeps exactly the other unknowns in stack order. Compose any solution of it with the replacement to get a solution of the original. This can discard individual answers. For V d = d the identity works too, but the procedure fixes V to return d.

A single ground constant as target makes every unknown removable, [even at arbitrary order](../formal/Leaf.lean). For constant number r use [Focus.constantTest](../formal/Literal.lean). Give each unknown a term returning number r at its own result atom and ignoring every argument. The target atom needs exactly that result. Every other atom is absent, so the choice there is immaterial. Check conversion once. The proof of `constant_iff` uses only `propext` and `Quot.sound`.

The removal rule also suffices when all unknowns end in one atom i, the target has type i, and no strict argument below its result ends in i. The target itself supplies the fixed output. A [different example](../formal/DepthCases.lean) leaves one unary function after removing a fifth-order unknown.

The earlier dependent call g = λk.k (λx.k (λy.x)) is now covered in U g = d. With target I = λz.z, [U g = I](../formal/BoundTarget.lean) has solution λh.I. But [λz.U g d = I](../formal/HiddenNo.lean) has none, since the left body ignores z. The fixed-output procedure gives no verdict on either input. An arbitrary table can return a fixed variable code, which a closed ground term cannot do. This is a concrete obstacle to treating all table assignments as terms.

## Projection targets at every order

[Paper, §§24–30](../paper/paper.pdf#page=24) · [Input test](../formal/Shell.lean) · [Decision](../formal/CellDecision.lean) · [Examples](../formal/CellExamples.lean)

Use `Cellular.answer? P` for the combined procedure. It returns `some true`, `some false` or `none`. Use the Boolean `Cellular.solve P` only when `Cellular.shells P` succeeds. The [optional preliminary checks](../formal/Shortcuts.lean) in `Cellular.test P k` can find a contradiction or a short solution before invoking the same procedure. The depth k is only for the preliminary search. The complete width enumeration can be enormous.

The new input test succeeds automatically when the target has a single variable or constant after all leading lambdas in long normal form. For example `λx y.x` qualifies if x has ground type. For other targets the test can follow rigid applications in the left long form to expose several such subgoals. A rigid head can be a constant or a bound variable. Each unknown receives one term for the whole equation.

### Following the proof in Lean

1. [Signals](../formal/Signals.lean) defines realizable values by closure of ground bits under term evaluation with zero constants. Implication at one atom and the universal relation at other atoms extend to arrows on these values. [Routing](../formal/Routing.lean) shows that these values preserve arbitrary relations containing the constant bit families.
2. [Mould](../formal/Mould.lean) specifies a template with ground holes. [Cells](../formal/Cells.lean) proves selection for templates with one local variable. After fixing its value, the template returns a constant or selects one of its holes. The construction bounds function width after every filling. [LocalCells](../formal/LocalCells.lean) composes these templates and abstracts local variables.
3. [Stretch](../formal/Stretch.lean) separates two groups of variables relative to a monotone bit test. [CellTests](../formal/CellTests.lean) moves this argument under lambdas. The test on body tables is defined by upward closure from realizable functions. This avoids assuming every table has a defining term.
4. [Cellular](../formal/Cellular.lean) proves generation for every long term. [Colors](../formal/Colors.lean) and [Recolor](../formal/Recolor.lean) let the ground constants vary. The result is one long representative per closed component preserving every positive bit observation. Its width at each subterm is at most `cap` of its type.
5. [Terminal](../formal/Terminal.lean) lights up only the required ground variable or serial. That bit uniquely identifies the leaf. [Shell](../formal/Shell.lean) recovers each exposed subgoal under the same substitution. [CellDecision](../formal/CellDecision.lean) then uses [exact width search](../formal/Whole.lean). The proof chooses auxiliary representatives and tests. The program computes a type bound and searches ordinary typed terms.

### What changes with a constructor

For `g = λk.k (λx.k (λy.x))` the old identity examples now have exact answers. Let C and E be different unary constants. The [unary pair](../formal/Constructor.lean) has target `λz.C z`. The first left term `U g` has solution `λh z.C z`. The second, `λz.U g (E z)`, cannot work. Interpret C as the identity and E as a constant on two elements. The left side now ignores z whatever U is. The bit tests used for reconstruction interpret both C and E as constantly false and therefore lose their distinction. The cellular procedure gives neither verdict, even after the optional depth-three checks. The [symbol replacement procedure](../formal/Project.lean) now solves both. Replacing C by the identity reduces the first to a depth-three search. Masking E by a constant exposes the conflict in the second.

## Reducing a map to identity

Suppose `r : i → C` is fixed and i is a ground atom. An input `t : i → B` may contain any finite set of unknowns. Ask whether there is an assignment σ to these unknowns and a closed `G : B → C` with `G ∘ (tσ) = r`. This is the [factor problem](../formal/Factor.lean). The final unknown G is separate from t. Equality is typed βη conversion.

Which targets r have the following property for a given finite list K of typed symbols? For **every** type B and input t omitting K, the factor problem is solvable exactly when the corresponding identity problem `H ∘ (tτ) = id` is solvable. Both substitutions may use K. They need not coincide.

* [Universal](../formal/Universal.lean) turns each symbol of K into an extra argument of r, using the same parameter at every occurrence. Each new argument comes directly after the ground input. For K in list order the added binders appear in reverse order. Call the result w. A factorization through a **closed** t omitting K lets us abstract the same symbols in the factor. Conversely supply the original symbols to the new arguments. Testing t = w proves that a left inverse of w is necessary for the universal property.
* [Switch](../formal/Switch.lean) shows that a closed map from i has a left inverse precisely when, in the zero interpretation, its output at one fails the comparison with its output at zero. For an arrow, choose a realizable argument witnessing failure and switch off its extra ground bits together. A ground result depending on the original bit cannot switch to the other bit. Repeat this until a ground term is reached. It must return the original variable. This gives a left inverse by supplying closed arguments.
* [Fixing](../formal/Fixing.lean) applies this argument to w. If w has a left inverse, choose one simultaneous replacement F for all the keys with the property that Fr has a left inverse k. The operation leaves t unchanged. Hence `(k ∘ FG) ∘ t(Fσ) = id` for any solution of the factor problem, including for **open** t. The other direction always holds by composing with r.
* [OpenFactor](../formal/OpenFactor.lean) proves the universal test exact. For one input choose all target symbols absent from t. A successful test permits the ordinary identity decision. A failed test gives a counterexample to the universal statement. The [executable inverse check](../formal/Probe.lean) tries a finite list when the next argument has order at most two and otherwise calls the cellular procedure. The code never needs to extract a witness from classical choice.

For `C : i → i` and K = [C], w is `λx f.f x`. Supplying identity to f recovers x. Solving `G ∘ X = C` for unknown `X : i → B` therefore reduces to simple retraction of i into B. [LastAtom](../formal/LastAtom.lean) proves this happens exactly when B ends at i. For empty K the test fails. A fixed t equal to C factors C through itself, but no term can invert C. The [examples](../scripts/Smoke.lean) also check that abstracting the same serial at another type leaves this failure unchanged.

## A middle branch

For a binary J and ground d let `r = λz.J d (J z d)`. Replacing J by its first or second projection gives d either way. In the zero interpretation any definable binary operation is constant or a projection. [Middle](../formal/Middle.lean) proves that no uniform assignment of closed terms to the rigid symbols makes r left invertible. For every K the universal test fails and r with K abstracted gives a counterexample to the universal statement.

[ProjectExamples](../formal/ProjectExamples.lean) takes U and g from the unary case above. The equation `U g = r` has solution `U = λh.r`. The equation `λz.U g (J d (J d (J z d))) = r` is impossible. Interpret d by zero and J(x,y) by y minus one, floored at zero, when x is zero. Otherwise let J(x,y) = x. The argument of U g is zero for both z = 0 and z = 2. The target returns zero and one.

When the transformed target is terminal, it must be a constant function. Even the transformed negative instance has a constant solution. Both original inputs receive no verdict from `Project.answer?` at depth three. This limit concerns uniform changes of rigid symbols and the tested procedure. The new test below handles these equations directly.

## Visible calls

[Paper, §§43–45](../paper/paper.pdf#page=43) · [Scan](../formal/Visible.lean) · [Exact reduction](../formal/Unseen.lean) · [Example runs](../scripts/Smoke.lean)

Use `Exposure.try? P k` for the automatic procedure. It tries to remove a shared first argument, checks the resulting equation and can fall back to the earlier procedures. It keeps every verdict from `Project.answer? P k`. The number k limits only the earlier preliminary search. A result of `none` gives no information about solvability.

For the reduction alone, inspect `Exposure.visible P`. It lists levels of unknowns found on the raw left side and on a shortened long form. Duplicates are harmless. A variable or constant with long arguments is a **neutral term**. Substituting such terms for variables in long forms preserves the tree and cannot reduce its height. After applying a function to a neutral argument, only the outer lambda needs to be subtracted from the old height. Every ground argument converts to a neutral term.

* [The bound](../formal/ProjectionList.lean) applies to each visible component of **every** solution. Remove leading lambdas from the long normal forms when comparing heights. Every typed constant in that component's long form must occur in the long target. The generator may include extra ground spares and candidates that fail conversion.
* [Each stage](../formal/Unseen.lean) enumerates all visible components at once and keeps the rest shared. The remaining list after repeated stages is `Exposure.residuals P`. Existence of a match is equivalent to existence on some member of the list. The number of active stages on a branch is at most the number of unknowns.
* [The decision](../formal/Exposure.lean) licenses `Exposure.solve P` if `Exposure.accepts P` is true. Each final equation must either pass the atom test or be unchanged by closing all remaining unknowns with spares, checked by open conversion. A cheaper sufficient test is `Exposure.ready P`. In the [two-stage example](../formal/ExposureExamples.lean) the cheaper check fails. The full check succeeds with four branches and gives the correct answer for both targets.
* [Removing an argument](../formal/Prefixes.lean) requires a separate check. For the two repeated-J examples it replaces U g by F. The new unknown has 38 candidate values. The old positive instance still has [infinitely many inequivalent long answers](../formal/HiddenBodies.lean). Only F is subject to the new bound.

## One unknown called with different arguments

[Paper, §§46–48](../paper/paper.pdf#page=46) · [Sections](../formal/Sections.lean) · [Two calls](../formal/Shared.lean) · [Exact test](../formal/SharedTest.lean)

For an expression m in unknowns Γ, a section gives one substitution of those unknowns by terms in a single parameter F, making m equal to F. Matching m against one fresh rigid constant of its type is equivalent to having a section. Any solution can use that constant. Replacing every such use by F works because the symbol was absent from m. At function types this characterization can still require solving a matching problem.

Write A for an atom, D for any type and H for (D → A) → A. Let g of type H and d of type A be closed. For one unknown U of type H → A → A, consider

    M = λx. U g (U (λk.x) d).

[Shared.passes](../formal/Shared.lean) tests just whether `λx.g (λw.x)` is the identity. This is necessary and sufficient for M to have a section, even just to realize the identity. When the test passes, the substitution `U := λh y.h (λw.F y)` works for every F. When it fails, the two-bit argument rules out identity. Other targets can still be attainable.

If the test passes and x,t are closed maps from any B to A, run `Exposure.solve (Factor.task x t)` to decide `M ∘ x = t`. The intermediate atom makes F visible in the reduced equation. This is a separate decision for the displayed form. It does not require automatic recognition of this form. With g from §23, the [two missed inputs](../formal/Varying.lean) have [opposite answers](../formal/SharedExamples.lean). The examples check the conversion from the displayed input to the corresponding factor equation with M in place of F.
