# Common completions for high-order parameters

**Lean result.** The [checker](../formal/CompleteHeadDecision.lean) gives a sufficient width for compatible inputs through order six, and for some higher types using a rank. Atoms have order one. There is no bound on the number of atoms or on target height. Unknowns share one substitution. The test applies to the normalized left side and can handle repeated and nested calls. **Unrestricted termination remains open.**

## How to read the check

For the automatic zero rank, mark the direct parameters of each unknown of order **above three**. Here the order test is on the parameter itself. For each marked slot, look at all the arguments supplied there. Keep variables bound inside that argument. Replace whole rigid subtrees by holes, including all their arguments. A rigid head is a constant or a variable bound by readback. The latter include the variables under the outer lambdas of the equation and under the lambdas of a rigid head's arguments. Binders in an argument to an unknown are ordinary until another rigid head intervenes.

An exposed external ordinary variable or unknown blocks this projection. A call to an unknown hidden inside a hole still undergoes its own check. The [scan](../formal/CompleteHeadScan.lean) makes a proposal by binder level and argument position. It merges the partial trees, using a spare at remaining holes. The [verification](../formal/CompleteHeadCheck.lean) checks each occurrence against the same proposed term for its slot. Different slots, including two slots of the same type, can have different completions.

For example, `λk l. k (λz. c)` and `λk l. k (λz. z)` are compatible for a rigid c. Their spare-filled images differ. The second supplies the missing piece of the first. [The merging lemma](../formal/CompleteHeadHoles.lean) says two patterns admitting one filling merge to a pattern refining both and admitting that filling. No completeness of the check for arbitrary semantic replacements is needed.

## Why the count survives normalization

Write H for the number of heads of the target in long normal form, including leaves. [The occurrence theorem](../formal/CompleteHeadSafe.lean) has **no order restriction**. Given valid closed completions satisfying its semantic condition, a solvable problem has a long solution with at most H occurrences of marked parameters **in total across its components**. An occurrence counts once however often the corresponding component is called.

1. [Charge application](../formal/CompleteHeadCost.lean) of f to u by evaluating f on u and adding one plus the value of u on zero arguments. At a function type add the charge at the final ground output. This makes a β contraction strictly cheaper even in an erased operand. Comparisons at functions quantify over pairs of related inputs. We only need monotonicity at the terms and inputs in use.
2. Price a candidate component on fixed arguments. A marked parameter costs the interpretation of its closed completion plus one. An unmarked parameter costs zero. Minimize the sum over long solutions using the input alphabet and ground spares. Replacing one marked occurrence by its completion strictly decreases this sum, even under lambdas. [Normalization](../formal/CompleteHeadNormalize.lean) of the resulting expanded term preserves the alphabet and cannot raise the price. Thus every such [single edit](../formal/CompleteHeadLeast.lean) must break the solution. Ordinary syntax size need not decrease.
3. Index the occurrences consecutively across the tuple. Compare the original evaluation with the family making edit j. At ground type a safe family changes the readback at no more indices than the original output has heads. At function type it takes safe families to safe families. A rigid head reserves a unit, so [changing it at one additional index](../formal/CompleteHeadRole.lean) is safe even at function type.
4. A supplied marked argument must stay safe when switched to the completion at any one index. Its own evaluation may already depend on j through nested calls. [Projection](../formal/CompleteHeadImage.lean) follows internal variables under related assignments. At a hole the rigid head pays for the extra index. Each change uses the same index on reentry. The [family of edited answers](../formal/CompleteHeadPoint.lean) therefore gives safe readback of the whole problem. More than H marks would allow an edit preserving the exact target, contradicting minimality.

## From occurrences to width

[Apply the original rigid-layer cut](../formal/Layer.lean) to this solution. On a path, an unmarked ordinary head pays from its atom rank. A retained rigid layer or a marked head may each introduce one argument's full block of lambdas. These two sources each have allowance H. The outer lambdas need one more block. With M the largest function arity plus result rank among the types in the input palette, [the bound](../formal/CompleteHeadBound.lean) is

```text
(2H + 1) M.
```

Function arity here counts arguments of arrow type. The bound controls the number of enclosing function binders, hence also the number of distinct free functions of any subterm. For that step every immediate argument type of a marked parameter must satisfy the ordinary lambda-side rank check. [This holds automatically through order six](../formal/CompleteHeadInfer.lean). The type check alone says nothing about compatibility. The decision calls the verified [width search](../formal/LiveDecision.lean). The bound can make direct evaluation impractical.

## Tests and limits

[Checked examples](../formal/CompleteHeadExamples.lean) include the growing-width family for every n, the existing reentry case and a new order-six pair. Put `B(s) = λh. h (λg. g s)`, with g unary on the atom. Both equations have left side

```text
λf x. X (B(f (X (B(x)))))
```

The inside and outside calls agree after cutting at x and f. The target `λf x. f x` succeeds by unboxing. The target `λf x. f (f x)` fails. In the Boolean model write u(x) for the effect of X on B(x). The equation would require u(f(u(x))) = f(f(x)) for every f and x. Constant f force u to be the identity. Negation contradicts the equation. Lean proves the two verdicts via search correctness. Both fail the relay type guard.

* The [two-callback pair](../formal/ChoiceSignals.lean) has incompatible exposed skeletons. Even a version with a constant solution can fail the new check at order five.
* The actual unknown **types** of the [order-seven and order-nine audit](../formal/StirlingBoundTerms.lean) both fail the zero-rank feasibility check. No printed size estimate is used. The bound concerns width.
* A common completion can expose a callback supplied with incompatible values. For instance, let Y and Z be those two distinct callbacks and take the single order-seven call with argument `λt. F (t Y) (t Z)`, F a rigid name. The argument erases at F, yet a callback t can receive both Y and Z. This last observation is an informal warning against repeating the same test blindly below the first layer.

**Next question.** When two calls disagree on the exposed skeleton, can one construct a finite collection of replacements whose individual failures pay for strictly cheaper simultaneous tests on every newly bound function? The [reduction for ground outputs](choices.md) does not yet supply such replacements for arbitrary callbacks.
