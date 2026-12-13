# Why base-type binders can be left unbounded

**Result.** [Fourth.lean](../formal/Fourth.lean) proves `solveFourth_iff`. For one positive matching input with all unknowns of order at most four, the Boolean procedure terminates and returns true exactly when a beta-eta solution exists. Order starts at 1. The result uses the [specified supply of constants](problem.md). It has no upper bound on the number of atoms or on the order of the target or rigid constants.

Vincent Padovani established [fourth-order decidability](https://doi.org/10.1017/S0960129500003108) in 2000 and also treats disequations. Colin Stirling gives the [higher-order result](https://lmcs.episciences.org/757/pdf). The argument here verifies a positive case by finite interpretations and a bound on dependence. It does not formalize Padovani's proof or Stirling's unfolding theorem. No claim of novelty.

## Where the extra order comes from

At order 4, an ordinary head in a solution can take a function argument whose leading lambdas bind variables of base type. A branch can introduce these variables repeatedly. For example, with f : (A → A) → A, the body

    f (λx. f (λy. f (λz. x)))

uses three extra binders. One can make this chain arbitrarily long. All three binders take ground values. Only the initial binder of f, in a closed witness, takes a function.

Define the **expense** of a witness as the maximum number of lambdas binding variables of arrow type along a branch. Applications take the maximum of the two expenses. We will replace *any* solution of expense at most n by one of computably bounded ordinary search depth. Here n need not bound the number of ground variables. The result holds for arbitrary types and arbitrary n. We then obtain n from the input in the order-four case.

## 1. What an observation can depend on

Take the finite model F for the target from [step 3](proof.md). A ground value is a finite table. Each slot contains a code from the finite pool or failure. A **tape** supplies an independent ground table at each natural-number position. The positions used by a term will be the de Bruijn levels of ground variables in its context. Different atoms can use this common carrier because the interpretation still checks their types.

A family of ground values, one for each tape, is *tame* under this condition. If the slot at depth d returns code c on even one tape, there exists a set S of at most heads(c) positions such that **any two tapes** agreeing at S have identical results at d. The identity covers failures too. Variables and constants contribute one head each, applications add counts, and lambda nodes add none. A function family is tame if it takes each tame argument family to a tame result family. A value is called fixed here when its constant family is tame.

A ground projection is tame because it only needs its own position. A ground value independent of the tape needs none. Reflection and readback preserve the corresponding property, by simultaneous induction on types.

* At base type, clipping may reject some results. If the clipped result succeeds, the underlying observation succeeded with that same code. Its support determines clipping on every tape.
* To quote a function use the same reflected fresh variable on every tape. For each result depth the induction hypothesis supplies the support. The added lambda costs nothing.
* To reflect a neutral head at an arrow, combine its partial code with its quoted argument. Success requires both parts to succeed. Concatenate their two lists of positions. The sum fits the head count of the application.

Induction on the term now proves that evaluation under tame families is tame. This is [Dependence.lean](../formal/Dependence.lean). The proof needs no claim that an arbitrary higher-order table is tame.

## 2. Which functions are legal tests

Full function tables can examine their inputs in ways no lambda term can. Use a binary relation E on semantic values. At base type use equality. At an arrow relate f and g when both are fixed as above and they send every related pair of arguments to related results.

This relation is symmetric and transitive. For transitivity at arrows, if x and y are related then x is related to itself. Insert the middle function at x. Reflexivity on every function is unnecessary. Related values have equal readback, and reflected constant codes are self-related. These statements follow together by induction on type.

Write t ≈ u if evaluation under any two pointwise related environments gives related values. Typed terms are self-related. The application case uses the arrow relation. In the lambda case, the two closures are fixed by the previous section and they respect related arguments by the induction hypothesis. The relation is preserved by abstraction, application, renaming and composition of related replacements. Thus replacing each component by an equivalent one keeps a solution. To see the last step, evaluate the left term under the two assignments and quote. The target fits its own finite pool. A successful finite readback is exact, so the new equation holds modulo beta and eta. See [Observe.lean](../formal/Observe.lean).

## 3. A uniform list of ground positions

For a tame family that is self-related on every tape, define an upper bound C on how many positions determine its result up to E. At an atom take

    C(i) = number of slots × largest head count in the pool.

For a slot which never succeeds take the empty list. For every other slot choose one success and take the support from section 1. Union by concatenation. This gives equality of the entire table. At an arrow take

    C(U → V) = length of the full table enumeration for U × C(V).

For each self-related u, apply the family pointwise to u and use induction. Give all other entries empty supports. Concatenation gives a list sufficient for testing with the **same** u at both tapes. To compare results on related u and v instead, first compare the two tapes at u and then use self-relatedness on the second tape to pass from u to v. This proves [Coordinates.bounded](../formal/Coordinates.lean).

Given a term t of type A in context Γ, let Γᶠ contain the arrow variables. For each self-related assignment to Γᶠ fix it on every tape, and supply each ground variable by projection. The preceding arguments apply. Again take the union, this time over all assignments to Γᶠ, using an empty list for inadmissible entries. The result holds uniformly, even when different inputs make different use of the ground variables. Its length is bounded by

    length of the environment enumeration for Γᶠ × C(A).

[Positions.lean](../formal/Positions.lean) checks the level indexing after removing variables. [Thin.lean](../formal/Thin.lean) retains the arrow variables and only ground variables in the selected list. Replace each omitted variable by serial 0 at its own atom. After renaming back into Γ, this term is equivalent to t. The support statement gives the comparison in a single self-related environment. Transitivity with self-relatedness of the original term gives the result in two related environments. No decision procedure for self-relatedness or for finding the shortest support is required.

## 4. A finite bound on the full search

Let T be the finite subtype palette of the unknowns and the input constants. Assume expense at most n. Let W be n plus the maximum of

    length of the environment enumeration for Δ × C(A)

over all stacks Δ of length at most n from T and all A in T, with maximum zero for an empty list. In particular the maximum covers every Γᶠ needed above. The preceding step gives a context of length at most W whenever there are at most n arrow binders.

Use the rows of [step 4](proof.md) with root contexts of length at most W from T. For a row to be seen by depth j require a term of its indicated syntactic class, alphabet, depth at most j and exact full semantic function. Here the context restriction is only on the root of the row. There is no restriction on contexts inside its realizing term. With N rows an increasing sequence of seen rows has an index j ≤ N where the next stage adds none.

To show every required witness has an equivalent representative by j, induct on its **original syntax**, allowing a substitution of the surrounding variables by variables or ground spares in a context Δ of length at most W. Maintain

    length(Δᶠ) + expense(remaining term) ≤ n.

At a leaf or an application the immediate representatives build a term of depth at most j + 1. Its row at the current context can be realized by j by stability. Equality as full functions is sufficient for this replacement. The equivalences from the children compose with it.

At a lambda, extend Δ by its domain. This may take the length to W + 1. The displayed inequality still holds for the body. Apply section 3 to the body in that extended context. Compose its variable replacement with the current substitution and invoke induction on the original body in the smaller context. Rename the result back. Renaming preserves depth, alphabet, and grammatical class. The lambda now gives depth at most j + 1 in the original context, where stability applies. No claim is made that the representative itself keeps the original expense.

The subtype property used here is independent of n. Any finite long witness has a finite actual height, so [binder_menu](../formal/Binders.lean) supplies the type of each of its subterms. We do not need to know that height to compute W. See [Width](../formal/Width.lean), [Refold](../formal/Refold.lean) and [Expense](../formal/Expense.lean).

Applying the construction to each component gives a match at ordinary depth N. The algorithm can therefore run `search P N`. It computes the bounds and enumerates actual terms. Classical choices in the completeness proof do not enter its code. Without a proof that some witness has expense at most n whenever the problem is solvable, a miss is inconclusive.

## 5. Obtain n for fourth order

Repeat the [rigid-layer argument](rigid.md), counting only arrow binders. Give a lambda domain U cost 0 at an atom and 1 at an arrow. In the rank inequalities replace arity by the sum of these costs along the argument chain. [Weight.lean](../formal/Weight.lean) proves the calculation for any nonnegative cost per domain. Charging 1 everywhere recovers the earlier result.

Set the ranks to zero. At order at most four each ordinary head has order at most three. Each argument type then has order at most two, so all its leading binders are ground. The needed inequality is 0 ≤ 0. Let Q be the maximum cost of the leading lambda block of any type in T. For H heads in the long normal target, one solution has expense at most (H + 1) Q whenever any solution exists. Use that value for n in section 4. Soundness follows from `search_sound` without any order assumption. Completeness at order four follows from the cost and replacement proofs.

## 6. Limit and tests

For A an atom put X = (A → A) → A. The fourth-order input Y : X → A with equation Y = λf. d has a solution and failed the criterion that charged every binder. It is covered now. In [Fourth.lean](../formal/Fourth.lean), `loop_decided` proves that the decision is true by the correctness theorem. The small search also finds it directly at depth 2. The [smoke tests](../scripts/Smoke.lean) run the full fourth-order algorithm on two small ground inputs, one solvable and one impossible. The full table bound is too large to use routinely on high-order inputs.

The fifth-order type (X → A) → A fails the new rank criterion for every r. The first ordinary head would require 1 + r(A) ≤ r(A). The equation in `fifth_yes` is nevertheless solvable. This is a counterexample to coverage by the criterion, not to decidability. A general proof still needs to control dependencies on function binders.
