# How many function variables does one subterm use?

[Paper, §§9–10](../paper/paper.pdf#page=9) · [Claim register](INDEX.md)

At any order and for any natural number n, [Live.exact_width](../formal/Whole.lean) gives a terminating sound and complete test for this question.

> Does a closed long solution exist in which every subterm of every component has at most n distinct free variables of arrow type?

We use the [usual project signature](problem.md), including arbitrary typed constants. Width counts a variable only once, even if it is used several times. A variable bound outside a subterm and used inside it is free in that subterm. Width ignores variables of ground type. It includes the function and argument subterms of every application, even a partial application.

The bound is a separate input to this decision. Producing a sufficient n for every solvable problem remains the central task here.

## An example that separates the bounds

Take the [counting example](stirling.md#counting-variable-occurrences-on-a-path). In the original matching equation the unknown has order five. The forced long answer is

    Uₙ = λx. Tₙ
    T₀ = d
    Tᵢ₊₁ = x (λy. y Tᵢ).

Each occurrence introduces a fresh y. Expense is n + 1 because x and all n variables y have arrow type. The subterm y Tᵢ uses at most two free function variables, namely its own y and x. Older y variables are absent. At n ≥ 2 both occur at the first such subterm. Hence **two is necessary and sufficient** for every n ≥ 2, however long the chain. [Two.lean](../formal/Two.lean) proves that the two decisions differ and [Sharp.lean](../formal/Sharp.lean) proves the rank test fails at every n.

## Proof of the width decision

1. **Limit the constants.** If a long solution uses a constant outside the input, the [alphabet argument](proof.md) replaces each full application of that head by a ground spare of the appropriate type. This removes free references without adding any. The replacement preserves the equation and width condition. [Whole.lean](../formal/Whole.lean) checks the transformation, including the case in which a partial application disappears along with its arguments. We can therefore search the reduced alphabet.
2. **Count rows.** Use the target model, subtype palette and numerical bounds W and N(P,n) from [the fourth-order proof](fourth.md). Record root contexts of length at most W, with all types from the palette. Each row also records the result type, syntactic class and full semantic function. Now a row is seen at stage j only if a realizing term of depth at most j passes the width test throughout. Internal contexts can be longer than W. At some j ≤ N(P,n) the next stage adds no row.
3. **Preserve the free set.** Induct on original subterms to find depth-j representatives of the same class that agree on related environments. Require width at most n everywhere and require the set of free arrow variables of the representative to be a subset of that of the original subterm. After application take unions of free sets. Under a lambda remove the new variable. Thus a rebuilt parent still has width at most n, although its depth may be j + 1. The free set condition matters. Two replacements each using n variables could otherwise use disjoint sets and fail the check at their parent.
4. **Restrict the rebuilt term to the variables it uses.** Keep every ground variable and exactly the function variables occurring free at the root. Reconstruct the rebuilt term in that context. It embeds back by an injective renaming. Under an abstraction extend the embedding by the identity on the newest binder. Taking the inverse preserves the number of distinct free function variables throughout. The compacted term is still of depth at most j + 1. [Live](../formal/Live.lean), [Moves](../formal/Moves.lean) and [Trim](../formal/Trim.lean) check the level arithmetic, including dropping a binder at a lambda.
5. **Reduce the ground context and apply stability.** The previous step leaves at most n function variables. The [ground support theorem](fourth.md) now gives a root context of length at most W. Substituting variables or ground spares preserves depth and cannot increase any width. This term has a row at stage j + 1. Pick a stage-j realization of that row. It passes the width test by definition of this version of a row. The two full functions agree in this context. Self-relatedness gives observational agreement between the terms. Rename back through both embeddings. Every available function variable comes from the free set in step 4, including any function variable the new representative uses. Transitivity gives the induction conclusion. See [Compact](../formal/Compact.lean) and [LiveDecision](../formal/LiveDecision.lean).
6. **Decide.** Replace all components simultaneously. The equation remains true since the target succeeds in its own readback model. Run the ordinary finite generator up to N(P,n), filter on width and check conversion. This proves completeness. Every positive answer directly yields the required long terms, proving soundness. No algorithm to locate the stable stage is used.

At a closed root the expense of a long term bounds its width throughout. [Live.from_expense](../formal/Whole.lean) verifies this implication. The converse with the same numerical bound fails by the example above.

## A separate count per binder

There is another sufficient condition which addresses the [path-counting issue](stirling.md#counting-variable-occurrences-on-a-path). In each original solution component classify ordinary and rigid binders as in the [cut proof](rigid.md). On a branch count a descent from a head to an argument of order at least three, separately for each ordinary binder whose variable is the head. These are exactly the argument blocks that introduce at least one function variable. At an application the path either stays in the function prefix or enters this argument. Take the larger of the two branch sums. Passing under further binders does not reset an older binder's count.

Assume all these counts are at most K in one reduced-alphabet long solution. Define G and D recursively, both zero at atoms.

    G(A → B) = G(B) + [A is an arrow] + K D(A)
    D(A → B) = max(G(A), D(B))

G pays for a leading block. D pays for entering any one argument. G is zero at order at most two. Put C equal to the largest G in the palette. At rigid depth d with shared cut k, let S be the largest branch sum for descents charged only to the surrounding ordinary variables, each weighted by D of its type. A goal of type B costs at most S + (k − d) C + G(B) after cutting. The corresponding neutral prefix costs at most S + (k − d) C when the head survives. These follow by simultaneous induction. An ordinary binder of type A adds at most K D(A) to S below it. A rigid binder adds nothing to S. Entering an argument of a rigid head increases d by one and the spare at the cut costs nothing. The actual argument type determines which descents pay. No step erases atom labels.

At the closed component root S = d = 0. Some cut at k ≤ H preserves the solution by the independent semantic proof. This yields expense at most (H + 1) C. The argument bounds each component as originally written. The left term may make arbitrarily many copies during evaluation. No count on the substituted computation is claimed or needed. [PathCost](../formal/PathCost.lean) and [Reuse](../formal/Reuse.lean) implement the argument.

For the example, x requires n charged descents along the only branch. Each y takes an argument of ground type, so its count is zero. Thus a fixed type and alphabet do not give a uniform bound on this count. The exact width decision still works at width two. For types passing the [atom test](atoms.md), the target gives a sufficient K.

## The target can force unbounded width

[Section 14](../paper/paper.pdf#page=14) changes only the right side of the [order-five examples](stirling.md#counting-variable-occurrences-on-a-path). Use the same unknown U and tests x₁, x₂. Keep the same six typed constants. The new equation is

    P (U x₁) (U x₂) = P (A₁(n)) (A₂(n))
    Aᵢ(n) = Eᵢ(n,Cᵢ d d)
    Eᵢ(0,s) = s
    Eᵢ(n+1,s) = Cᵢ (Eᵢ(n,F s)) (Eᵢ(n,G s)).

The order of the symbols matters. Earlier choices are printed **inside** later choices. For n = 2 the path selecting F then G gives G (F (Cᵢ d d)). A witness for this input is

    λx. x (λy₁. x (λy₂. y₂ (y₁ (x (λ_.d))))).

The innermost application of y₂ contains x, y₁ and y₂ free. The width required here is exactly three.

* [ForcedWidth](../formal/ForcedWidth.lean) forces the next x whenever there is still a binary choice. This uses two tests differing at x with older unary values held fixed. A constant head gives the same head in both runs. An older unary variable cannot produce a required binary head. Each x tests the same body twice. At depth n **all** choices of x and of the n unary variables occur.
* [Depend](../formal/Depend.lean) encodes the choices by a bit per binder. Flipping any one bit changes the output word. If that level were absent from the free function references, evaluation could not change. Thus a single subterm of any long answer needs at least n + 1 distinct free function variables. No uniqueness or prior bound on the witness alphabet is assumed.
* [Recall](../formal/Recall.lean) constructs a witness within that limit. The final call to x keeps x free at the point where all unary variables are needed. Its extra argument ignores its own binder.
* [Family](../formal/Family.lean) checks equality of the input alphabets **as sets**. Their lists of occurrences can differ in order and multiplicity. The target is a first-order tree of branch depth 2(n + 1). The solution has minimum width n + 1. [Executable checks](../scripts/Smoke.lean) cover n = 0 through 3. The proof covers all n.

Consequently a width bound computed from the left term, unknown types, result type and set of input constants alone cannot suffice. The target trees grow exponentially in n. Their depth grows linearly. This result puts no upper bound on the width needed for other inputs. A bound using the actual target is still possible.

[The finite semantic test](observations.md#a-computable-test-using-semantic-arguments) now supplies such a bound for this left term and every closed ground target. [Demand.family_width](../formal/Dispatch.lean) checks that its computed limit is at least n + 1 on this family. No tight upper estimate for the computed limit is claimed.

## Local width

[Paper, §§37–42](../paper/paper.pdf#page=37) · [Precise definition](../formal/StretchWidth.lean) · [Bound and decision implication](../formal/Windows.lean)

The width at an open subterm counts all distinct free function variables. For the **local** count, restart at a component root and whenever a path enters an argument of a rigid head or an argument with a different result atom. A rigid head is a constant or a variable from the leading block of an argument to a rigid head. Keep each existing binder’s role throughout its scope.

At a restart exclude earlier binders and the leading lambda block. On the first descent into an ordinary head’s argument with the same result atom, record the context length. Count free function levels at least that large. Keep this threshold until the next restart. Include every subterm, even a function prefix. The mark `none` means the local count is zero. All free functions then count as older.

Suppose a solution of local width at most k exists. The [two kinds of pruning](../formal/Pruning.lean) preserve this condition. A retained application has the same head role and argument type. Replacing an entire subtree with a spare can only remove free references. Thus we can [minimize packed size under this condition](../formal/Restricted.lean) and use both the atom and the occurrence bounds on the same substitution.

* Let C be the largest number of function parameters in a leading block at any subtype of an unknown. Use zero for no unknowns.
* Let F be one plus the maximum number of changes of final atom on one path of the long target.
* For each argument of each head in the long target, add k plus the number of function parameters in the argument’s leading block. Call the total W.

There is then a solution of full width at most **(F + 1)(k + C) + W**. The first stretch costs at most k + C. Each restart at an ordinary call changes atom and adds at most k + C. Ordinary binders always come from subtypes of unknowns. For rigid calls, each restart costs k plus the actual size of that argument’s function block. The [weighted occurrence bound](rigid.md#counting-occurrences) pays these costs across all components from W. The [free-set argument](../formal/Carried.lean) only carries forward older variables still free in that subtree. The [application proof](../formal/Charged.lean) reserves a share for each remaining argument while traversing a function prefix.

This gives a precise implication. If the full test at this computed bound returns false, no local witness of width k exists. A positive full-width result proves solvability and need not certify this particular local limit. For example, take n = 1 and k = 0 in the family above. Here F = C = 1 and W = 0. The full test succeeds at two, but the least local width is one. This follows from the bounds. The examples compute the estimates without running the full search. Finding a computable sufficient k for every solvable input would finish this route.

In [the fixed family above](#the-target-can-force-unbounded-width), x belongs to the initial block. Its repeated calls introduce the n functions y in one stretch. The [minimum local width](../formal/LocalDemand.lean) is exactly n. The witness uses only ordinary heads and a ground spare, so [all its rigid prices with free spares vanish](../formal/Endpoints.lean). For n = 2 the minima are two locally and three overall. The computed full bound with k = 2 is 98. This is a sufficient estimate, far above the minimum. [Executable checks](../scripts/Smoke.lean) include n = 0 through 3.

## Repeated calls at one atom

[Paper, §§57–64](../paper/paper.pdf#page=57) · [Trial bound](../formal/ProbeWidth.lean) · [Ground decision](../formal/GroundDecision.lean) · [Examples](../scripts/Smoke.lean)

A cut replaces one subterm of an answer component by a blank of the same type. The blank takes all its arguments and returns a marker at its result atom. Compare the **whole output** before and after moving the cut. Repeated uses of the component receive the same replacement. The [filling proof](../formal/Blanks.lean) works at all orders.

At an ordinary call staying at the same atom, restart the count if the cut output changes. Include the new argument's leading binders. [Transferring the count](../formal/FrontierWidth.lean) back to the old local width costs at most a factor of one plus the number of nodes in the long target. This score counts applications and lambdas.

In the [direct example](../formal/FrontierRecall.lean), each binary choice prints a new constructor. Delaying the output with another call to U changes the minimum. Let `h(z) = λk. k (λy. z)`. Replace each `U xᵢ` by `U (h (U xᵢ))`. The two tests must still produce different heads. For positive n the same solution works. All n pending functions are needed before a single cut change is visible.

| Minimum for positive n | Direct | Delayed |
| --- | ---: | ---: |
| Local count of §40 | n | n |
| With changes detected in the original left term | 1 | n |
| With all successful trials | 1 | 1 |

At n = 0 the delayed problem [fails](../formal/DelayedZero.lean). In both versions a solution has to pass the direct tests. They now force `λx. x (λy. d)`. This returns d on the outer call, which cannot be either binary target.

A trial is any term over the same unknown declarations and result type giving the original long target under this substitution. The direct test is available for the delayed witness. [A finite list](../formal/AllContexts.lean) detects every cut difference. Only the length bound is effective. The proof chooses one separating trial per distinguishable pair of entries in a finite table. A [sufficient bound](../formal/ProbeWidth.lean) on the count with these extra restarts would give the unrestricted decision.

### A bound without trial synthesis

[GroundSite.split](../formal/GroundSite.lean) needs only two distinct constants at the input atom. After closing the unknowns, a function on a ground input either ignores that input or retains a full copy of its long form. In the first case both constants produce the target. In the second case the argument occurs at a typed site of the target. Closing open sites by spares may add candidates. Every candidate must pass the full equations.

The [branch construction](../formal/GroundBranch.lean) keeps one substitution for the gate and its child. It packages every conjunction under rigid heads. Take the largest computed width over the finite list if **all** branch guards pass. The [decision proof](../formal/GroundDecision.lean) transfers that bound back to the original equation. A failed guard gives no verdict.

For the [delayed calls](../formal/DelayedDecision.lean) the guards always pass, at any finite nesting depth and for every closed ground target of the chosen atom. The internal types and rigid signature can involve other atoms. The examples count branches with duplicates. They check one witness directly and on the branches. They do not run the full semantic search.

The [order-three reductions](../formal/PathCases.lean) still give both answers. Their type change does not explain the delayed result. The unknown here has order five, and the proof uses the actual shape of the calls. There is no need to identify distinct atoms.

### A repeated bound call

Consider a call depending on a function bound inside the argument, as in [Reentry.again](../formal/Reentry.lean). The inner ground expression is open under that binder even after substituting for all unknowns. Guessing a single closed value for it would require an additional argument. For the pattern `E f = λk. k (λw. k f)`, use `D x = λz. x (λy. y z)`. Substitution gives `D (E f) z = f z`. The [typed proof](../formal/RepeatedFeed.lean) works for any simple input and output types.

The [reduction](../formal/FeedCheck.lean) checks a given left term by lowering and expanding it with the same maps at every occurrence. The check is open βη equality with the high unknown still a variable. At order five, the argument of the earlier counterexample is exactly `E I` for the identity I. The reduction succeeds even though the earlier semantic test fails for every budget on that target. A separate [solvable input](../formal/FeedCases.lean) fails this new check.

The collapse to order three works at every odd order from three up for the stated type pattern. The atom parameters can all coincide. It does not cover arbitrary bound calls. A next case would allow several arguments that use the same bound function in different ways, without one common decoder already given.
