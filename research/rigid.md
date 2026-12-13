# Cutting one rigid layer

**Checked result.** [Rigid.lean](../formal/Rigid.lean) proves a terminating decision for every input satisfying the inequalities on **unknown types alone**. There is no order restriction on constants or on the target. The proof uses the idea behind Stirling's removal of unvisited subtrees and the distinction between constant and variable tiles in [LMCS §§6–7](https://lmcs.episciences.org/757/pdf#page=25). It uses a family of evaluations to justify a simultaneous cut. This is a proof for a subclass of known matching results. We make no priority claim.

## What gets cut

Work with a long, closed substitution over the reduced alphabet. A long form is a tree of lambda blocks and fully applied heads. Each head ends in an atom. Give each binder one of two roles.

* The leading binders of a component are ordinary.
* A head is **rigid** if it is a constant or a variable with a rigid binder. The binders introduced by the leading lambda block of each of its arguments are rigid.
* In an argument of an ordinary head, those new binders are ordinary. This leaves earlier binders' roles unchanged.

Within each component, before substitution, the rigid depth of a head is its number of strict rigid ancestors in the tree. At depth k replace every rigid head with its whole application by the spare of the same result atom. Apply the same k throughout every component. The new spare is nullary. There are no other changes. [Prune.lean](../formal/Prune.lean) uses a pair of outputs so that the intermediate function parts of a single application are never cut separately.

**Lemma.** Let H count the occurrences of variable and constant heads in the long normal form of the instantiated left side. At most H natural numbers k can change that normal form. In particular some k between 0 and H inclusive preserves it. If this was a solution, H can be read from the target alone.

## Proof of the lemma

Use the normalization by evaluation from [step 1](proof.md). A family has one value for the original term and one for each k. For a family of trees at a given readback depth, take a list of exceptions outside which the tree always equals the original. Say it has slack d if the length of that list plus d is at most the original head count. Demand this property at **each** readback depth, allowing a different list each time. Lists may contain duplicates.

Use three conditions from [Visibility.lean](../formal/Visibility.lean).

* A family **reads** if its quoted trees have slack zero.
* A family is **bare** if it is the reflection of a family of neutral trees with slack one. A neutral tree starts with an unapplied variable or constant and can accumulate arguments.
* A family is **safe** at an atom if it has slack zero. At an arrow it must take each safe family of inputs to a safe family of outputs by applying the functions at corresponding indices.

A constant and a reflected variable are bare. Applying a bare function to an argument that reads gives another bare family. Concatenate the two exception lists. The application has as many heads as its two parts together, so the head's slack is preserved.

By simultaneous induction on type, safe families read and bare families are safe. At an atom the claims follow by definition and dropping slack. To quote a safe function, apply it to a fresh reflected variable. This is safe by induction on the domain. Quote the safe result by induction on the codomain. The enclosing lambda adds no heads. A bare function takes any safe argument, which reads by induction, to a bare result as just shown. The result is safe by induction.

At ground type we can now change a bare family arbitrarily at **one** index d. Add d to its exception list and spend the reserved unit. The new family is safe. The uncut index is distinct from every natural number, so the budget is unchanged.

Induct on the long components and their neutral parts. Give every rigid binder a bare family and every ordinary binder a safe family. Before the final cut a rigid head with arguments is bare, since each argument only needs to read. In its leading lambda block the new variables are reflected by readback and therefore bare. In contrast, an ordinary head receives safe arguments, whose binders must permit arbitrary safe values. At a fully applied rigid head, the only further change occurs at the index equal to its own rigid depth. Use the spare-unit argument. A fully applied ordinary head needs no further change. The induction gives safety for each component because its leading binders are ordinary. This is `prune_safe`.

The unmodified left term preserves safety under a safe assignment by structural induction. Neither duplicating a variable nor passing a higher-order argument needs a separate count of earlier copies. Quote the result at depth zero and apply the substitution lemma. At most H exceptions remain. Among the first H + 1 indices one is missing. Equality of quoted trees gives beta-eta conversion. See [Layer.lean](../formal/Layer.lean), especially `substitution_control` and `layer_solution`.

## From the cut to a decision

Apply the recursive goal and head checks of [step 5](proof.md) to the unknowns as goals. Put

    w(U) = ar(U) + r(end(U))
    Q = max { w(U) | U in the finite subtype palette }, default 0.

Before pruning, all ordinary binders satisfy the head check. This follows by induction from the leading binders. Only ordinary heads introduce further ordinary binders. Rigid binders need no inequalities.

For the cut at k, the remaining lambda height of a long subtree of type U at rigid depth d ≤ k is at most

    (k − d) Q + w(U).

A leading lambda costs one and decreases the arity by one. At an ordinary application ending at i, each argument V satisfies w(V) ≤ r(i). At a rigid application with d < k every argument belongs to the palette. Its weight is at most Q, and its depth rises to d + 1. At d = k the entire rigid application becomes a ground spare with height zero. Partial applications take the maximum of the bounds for their parts. [Weight.lean](../formal/Weight.lean) formalizes the induction and proves that the transformed terms stay long and use the permitted alphabet.

At the roots this gives a single bound (H + 1) Q. Combine the cut lemma with `height_iff`. This gives `solveFlexible_iff` for the stated rank condition, and `solveThird_iff` for order at most 3 by setting every rank to zero. Order starts at 1. All counting is over finite input syntax or target code. Only the tests for ranks and matching of result names inspect atoms.

## Worked check and limit

Let A be atom 0 and C : (A → A) → A a rigid constant. Match Y : A against C (λx.x). The earlier test would require 1 + r(A) ≤ r(A) for C. The new test accepts Y. Its obvious witness has two heads. Cutting layer 0 loses C. Cutting layer 1 replaces x, the rigid variable, by a spare. Cutting layer 2 changes nothing. The bound gives 3, while this witness needs just one lambda. Lean proves `old_rank_fails` and `rigid_example`. The latter includes an actual enumeration at depths 2 and 3 and a proof of the full decision's return value.

If a **binder of an unknown** supplies a head of C's type, the inequality can still fail. In `loopProblem` it fails for every rank and there is a solution. See `still_outside`. The [fourth-order proof](fourth.md) handles this example by allowing arbitrarily many ground binders. Ordinary applications can forward an argument without printing any head. Their cut cannot spend a unit of slack by this proof.

An earlier sketch marked individual occurrences and tried to count their surviving copies. Review identified a missing invariant about copied binders and markers. The verified layer result needs no such injection. It bounds rigid depth after pruning. It makes no claim about the total number of surviving rigid occurrences across all components.

## Counting occurrences

[Paper, §§37–39](../paper/paper.pdf#page=37) · [Bound](../formal/Histogram.lean) · [Worked counterexample](../formal/LeafTies.lean)

The shared cut numbers layers. A different cut numbers **individual rigid occurrences**, without counting uses of an unknown in the left side more than once. Give a natural weight to each typed constant and to variables of each full type. Associate to every rigid occurrence an interval as long as its weight. Place intervals for all components end to end. Each index replaces one whole ground application, including its arguments, by the spare of the same atom. A repeated unknown gets the same change at every use.

[Readback](../formal/Tally.lean) now limits the exception list by the weight of the original output. A neutral prefix pays only for its supplied arguments. [At saturation](../formal/Numbered.lean) the whole head’s weight is available to add its own interval. If the component sum exceeds the target weight, [some index preserves the equation](../formal/Together.lean). The proof never assumes that distinct syntax occurrences survive as distinct copies in a play.

In a smallest long solution a nonleaf cannot be removed this way. Taking one typed label at a time gives the [individual bounds](../formal/HeadLabels.lean). Giving each head its arity bounds the sum of all rigid argument positions by H − 1. Giving each applied head weight one counts nonleaf heads, the convention for a single right term in [Stirling’s Definition 3.7](https://lmcs.episciences.org/757/pdf#page=5). That comparison is a reading of the definition. The proof of the inequalities is in Lean. These counts do not bound the ordinary heads.

Cutting a leaf keeps the number of heads. Break ties by minimizing the sum of applications, variable occurrences and constants of nonzero serial in the packed answer. The [strict decrease](../formal/Saving.lean) extends the result to all ground labels except the spare. Three [smallest answers](../formal/LeafTies.lean) to the same problem use a bound variable, a nonzero constant and the spare in one position. The target contains none of the three. Only the third answer reaches the secondary minimum of five, so the spare exception matters. Conversely, for [copying an arbitrary closed ground target](../formal/Endpoints.lean) every long answer reaches equality for every weight.
