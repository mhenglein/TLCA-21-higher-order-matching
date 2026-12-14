# One operation per callback

[Decision](../formal/StretchDecide.lean) · [Examples](../formal/StretchExamples.lean) · [Width between cuts](stretch.md) · [Earlier unary case](callback-width.md)

**Lean result.** Write o for any atom, with atoms at order one. Use superscripts for repeated curried arguments. Fix positive r and m and put

```text
B = oʳ → o
K = B → o
Y = Kᵐ → o
```

[StretchOps.solve_iff](../formal/StretchWidthBound.lean) decides matching when each direct parameter of every unknown has order at most three or has type Y. The atom and the two arities may vary between parameters. For example one parameter can take three callbacks each receiving a binary operation. Another can take two callbacks each receiving a ternary operation at a different atom. All tests share one substitution. The order of rigid heads, number of atoms, target height and amount of reentry are unrestricted. This covers part of order five.

The [guard](../formal/StretchDecide.lean) checks exactly this type condition. The combined `answer?` uses the earlier direct width when r = 1 throughout, and keeps earlier verdicts by fallback. The proof does not require the supplied terms for one slot to be compatible with a fixed closed completion.

## Recovering a coordinate

For a parameter y of type Y add two variables representing the following terms.

```text
P(z₁,…,zᵣ) = y (λb. b z₁ … zᵣ) … (λb. b z₁ … zᵣ)
h(w₁,…,wₘ) = y (λb. wⱼ (λz. b z … z))ⱼ
```

Here P has type B and the wⱼ have type (o → o) → o. Thus h is a host of the [earlier unary type](callbacks.md). Also add its ground selection gates. The replacement at y is the following [single open term](../formal/StretchBack.lean).

```text
back(P,h) = λM₁ … Mₘ. h (λq. Mⱼ (λx₁ … xᵣ. q (P x₁ … xᵣ)))ⱼ
```

For intuition, open one long supplied y under its parameters. Before the first rigid head it has only one way to continue a call. It passes a block of ground binders to a callback. If the chain returns the kth variable of an earlier block, the probe P is the kth projection. The diagonal in h lets one variable stand for the earlier block and P restores the correct coordinate. If a rigid head intervenes, the replacement need only be safe under that head.

## The checked argument

The [equation for back](../formal/StretchRecipe.lean) says that it runs the supplied y on modified callbacks. Each Mⱼ now receives, in place of b, the operation

```text
λx⃗. b (P x⃗) … (P x⃗).
```

Fix the interpretation P of the probe on a single trial and one exceptional index n. To justify changing y at n, [compare three interpretations](../formal/StretchCompare.lean) of an arbitrary supplied term. These are a family X of ordinary values indexed by edits, a function p of the formal ground tuple z⃗, and one replacement value u. At every type require safety of X. At ground require in addition that if p = P then changing X to u at n remains safe. At an arrow require related results on all related arguments. A bare head admits every replacement by the [rigid exception lemma](../formal/CompleteHeadRole.lean). This proves the relation for arbitrary syntax under related inputs, including redexes and free rigid names.

The [callback step](../formal/StretchGate.lean) is the key. Give a related operation triple an arbitrary safe family of ground tuples x⃗, the coordinate projections on z⃗, and the tuple repeating P(x⃗ at n). Each coordinate is related. Indeed, if its projection equals P, changing that coordinate at n does nothing. Applying the operation triple now proves the safety of the modified operation whenever its probe on z⃗ equals P. This is exactly the hypothesis needed at the ground result of Mⱼ. At the root the probe is P by definition.

Consequently [rebuild_safe](../formal/StretchAlter.lean) holds for arbitrary safe families of callbacks, regardless of how often they invoke the operation. Safety allows a change underneath a rigid head. The theorem makes no general equality claim about the supplied and rebuilt functions. The term implementing back is expanded. Its variables have already been assigned prices, so [adding one to its price](../formal/StretchReplace.lean) provides a strict saving for the edit. This constructs the [scheme](../formal/StretchAdd.lean) for the simultaneous bound.

## Computing and removing the extension

For unknown type a open the leading lambdas, giving context Δ. Write F for the target frame and N for the length of `Positive.keys F a`. [Sampling](../formal/StretchProbe.lean) retains at most N successful syntactic trials. The [type bound M](../formal/StretchTypes.lean) uses the original palette, ground spares and pieces of the auxiliary types. In the formula for [limit](../formal/StretchShorten.lean) start at

```text
room(Δ) = sum over t in Δ of (2^arity(t) + 3).
```

This overcounts low variables. For a high parameter it allows the original, the probe, the unary host and one mask per subset of the callbacks. A [sufficient width](../formal/StretchBudget.lean) is the maximum over a of

```text
number of function variables in Δ + 1 + limit(F, M, N, room(Δ)).
```

[Compression](../formal/StretchCompress.lean) first uses one minimum in the extended context. The remaining question is the width after expanding its variables.

* A host selector introduces at most one new live function binder, absent from each shifted ground argument. The same holds for [P](../formal/StretchCone.lean).
* A [call to h](../formal/StretchThin.lean) changes a binder q of type o → o to a binder b of type B. Every q t becomes b t … t. The copies of t refer to the same surrounding functions. The [spread lemma](../formal/StretchSpreadFit.lean) keeps the same width even for the intermediate partial applications and under further binders.
* [Inlining](../formal/StretchPlug.lean) handles the composition of the selector and h. It only requires the applied arguments to fit the bound. This avoids accumulating extra costs at nested selector applications.

[Positive replacement](../formal/StretchWidthBound.lean) returns to the original equation. The finite tables and the iterated bound can be enormous. The proof supplies a decision in principle.

## Two order-five tests

Use r = m = 2. The [examples](../formal/StretchExamples.lean) use these supplies, writing π₁ for the first projection.

```text
Y k l = k (λz w. l (λu v. z))
Z k l = k (λz w. l (λu v. w))
W k l = k (λz w. l (λu v. k π₁))
```

With fresh x,y, ask for F x on X Y x y and F y on X Z x y. The shared answer is λs x y. F (s (λb. b x y) (λb. b y x)). Instead ask for x on X Y x y and F x on X W x y. This is impossible. Returning the marked variable on the first input forces that variable on the second by the [two-signal relation](../formal/ChoiceSignals.lean).

The unary callback, flat completion, relay and cellular shell guards all reject both inputs. The new guard accepts both. Lean proves the verdicts by correctness and the separate solution and impossibility proofs. The huge bounded searches were not executed. No conclusion about exhaustive fallback tests is required.

The examples also check growing width, reentry and exclusion of the order-seven and order-nine audit types. The new guard excludes [two operations per callback](twins.md). **Unrestricted termination is open.** Can the probe comparison be weakened to tests on actual arguments while still paying for simultaneous changes through multiple operations?
