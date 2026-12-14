# Counting selected calls in a minimum

[Tree bound](../formal/VisitMinimum.lean) · [Reduction to restarts](../formal/VisitWidth.lean) · [Examples](../formal/VisitRecall.lean) · [Earlier mask lemma](relay.md)

**Lean result at arbitrary order.** Fix a list of syntactic substitutions for Γ, an alphabet and the outputs of a ground body on the list. Choose a long body with the fewest variable and constant occurrences giving these outputs by βη conversion. In any selection of the following kind, the **total** number of marked calls in this body is at most

```text
sum over trials p of (2 h(p) − 1)
```

where h(p) counts the variable and constant occurrences in the long normal output on p. The trials can be open. Neither ordering nor membership in a frame is required for this bound.

## Which calls count

Start at the body. Under a lambda continue in its body. At an unmarked application continue on either or both sides. One may stop anywhere. At a marked call, continue inside just one selected argument. All intervening calls may be skipped. The same Γ is used throughout the selection.

Write D = o → o for an arbitrary atom o. [A literal mark](../formal/VisitActual.lean) may select **any** argument of type K = Dᵏ → o, including k = 0, in a call with result o. The head with all other arguments must come from Γ. That is, weakening a term over Γ gives the fixed part of this call. The selected child can use all the intervening binders. Both k and o may vary between marks.

More generally, [a site](../formal/VisitSite.lean) factors the call by conversion as f x with f of type K → o over Γ, and x a long allowed term at the site. The size of x must be strictly less than that of the call. For each long allowed replacement u of x, the new call must have a long allowed representative w satisfying

```text
size(w) + size(x) ≤ size(call) + size(u).
```

For example, a fixed sibling may itself have arbitrarily high type. [Two branches](../formal/VisitFork.lean) each pass under pairs of binders at calls of type K → K → o, k = 2. The bound charges the sum of the two lengths. It does not count marks inside the fixed siblings of a marked call.

## Why one count works for the tree

Temporarily replace each fixed part by a separate variable of type K → o. The [board](../formal/VisitBoard.lean) restores these variables by substitution. At each marked call we may instead supply λx. x I … I. [Eliminating the identities](../formal/VisitPlug.lean) preserves the alphabet and costs at most the size of x. Thus dropping a call saves at least one occurrence. Any enclosing retained mark preserves a strict saving by the site inequality.

The [relay lemma](../formal/RelayMeasure.lean) protects a set of fewer than 2h(p) mask indices per trial. It works on an arbitrary typed temporary term. All marked calls at unprotected indices can be dropped together. To get a bound for the entire selection, give distinct indices even to marks on disjoint branches.

* A [plan](../formal/VisitReduce.lean) starts at index d and returns an end index r. For a list L of retained indices, let left(L,d) count the entries at least d. If the normalized cost ties, the plan with n marks satisfies n + left(L,r) ≤ left(L,d).
* At an application the right side would start at d+1. If the left side ends at r, [pad the right side](../formal/VisitPad.lean) with max(0,r−(d+1)) β-trivial identity applications. Its indices now start at max(d+1,r). The two inequalities add. The padding disappears by conversion.
* [Build the plan](../formal/VisitPacket.lean) and [concatenate the protected lists](../formal/VisitDepth.lean) over all trials. A tie requires at least as many entries as marks. A strict saving contradicts minimality.

## From local counts to width

A minimum for successful trials in a frame F [inherits local minimality](../formal/VisitBest.lean) against replacements preserving all positive observations. At a ground body one may therefore start again with all the current variables in scope. [One sample](../formal/VisitKeep.lean) per assignment of the function variables suffices. The sample leaves the ground variables formal. This uses the earlier [restoration proof](stretch.md).

Let z bound the number of function variables in scope. Use the [computable M](../formal/StretchTypes.lean) bounding function arities and table sizes, and H the largest head count in the frame pool, with zero for an empty pool. The [local mark bound](../formal/VisitLocal.lean) is

```text
cap(z) = (M+1)^z · max(0, 2H−1).
```

Choose one path with the most lambdas binding functions. A [route](../formal/VisitRoute.lean) pays one unit per such lambda and nothing for a ground binder. It starts with M units, gains M at each literal mark going into the selected argument, and may restart at a ground body with M units and the current variables as the new Γ. With d restarts, the [maximum depth plus initial function count](../formal/VisitRestart.lean) is bounded by iterating

```text
band(z) = z + M + M · cap(z)
```

d+1 times, starting at the initial function count. This overcounts live width because it includes unused binders.

[The remaining premise](../formal/VisitOrdered.lean) concerns each unknown after opening its leading lambdas. For every long allowed body and every ordered list of successful static trials of length at most the number of its positive keys, there should be **one** minimum for those outputs admitting **one** such route with d restarts. The premise allows a different minimum per list. [Assembly](../formal/VisitBudget.lean) takes the maximum with the threshold for joining ordered groups, then the maximum over the unknowns. [Visit.solve_iff](../formal/VisitWidth.lean) proves the resulting decision correct under the premise.

## Checks and limit

* With symbols of order at most three and parameters of order at most three or single relays, [no restarts are needed](../formal/VisitBasic.lean). The [growing-width and reentry tests](../formal/VisitRecall.lean) verify the premise with d = 0. The width computed for instance n is at least its necessary n+1. These are proof checks, without executing the large searches.
* In the [two-input reentry example](twins.md) a fixed ordered suite has long witnesses of depth 5(n+1). [A minimum over the spare alphabet](../formal/VisitTwins.lean) has at most six heads and admits a route with six restarts. This uses a different witness on the same tests. A bound on the number of heads [always suffices](../formal/VisitLinear.lean) when M covers the argument fees.
* When a sibling depends on a fresh binder the literal mark can fail. For example the second outer caller in the reentry construction uses the first caller's bound operation in its first child. Starting again puts that operation in scope. Repeated starts increase the sampling bound.

**Open.** Can one bound the number of restarts from the input for one minimum on each ordered suite? The tree estimate leaves this unresolved. It gives neither a general bound on arbitrary witnesses nor a proof of unrestricted termination.
