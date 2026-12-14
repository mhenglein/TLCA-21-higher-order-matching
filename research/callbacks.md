# First visits with several unary callbacks

**Status.** [Lean proves a local bound](../formal/CallbackSplice.lean) on the number of individual edits that can change one test. A new edit can replace a call by a bounded program using only the children and ground-argument operators derived from the caller. The caller can distinguish callbacks, duplicate them and reenter them with different inputs. The local theorem alone does not bound the width of a solution. **Unrestricted termination is open.**

## The obstruction and the proposed edit

Fix any atom o. Write D for o → o, K for D → o and Hₘ for K → … → K → o with m arguments. A supplied term y of type Hₘ may be open with arbitrary free types interpreted rigidly. Its children Mⱼ have type K. Choose one position i to study. We want an edit of y M₁ … Mₘ that leaves room in the same output budget for edits inside Mᵢ.

Consider the two [order-five signals](../formal/ChoiceSignals.lean)

```text
Y k l = k (λx. l (λz. x))
Z k l = k (λx. l (λz. k (λv. v)))
```

Both visit k and then l. Both finally return the argument bound by a call to k. Ground selection alone cannot recover all their effects. The [separation example](../formal/ChoiceGates.lean) needs a genuine call. The bounded program below can disagree with the original. A disagreement is useful because it pays for one additional edit.

For a set S of positions already visited, define

```text
g_S z₁ … zₘ = y b₁ … bₘ
bⱼ q = q zⱼ   if j is in S
bⱼ q = zⱼ     otherwise
```

[Classify](../formal/CallbackClass.lean) the long form of y by following its outer chain of calls `kⱼ (λx. …)`. The end is a rigid leaf, an earlier bound x, or a rigid application. The latter can contain arbitrarily many further calls. As long as some position in the chain is unseen, g_S returns the z of the first unseen position. Once all are seen it returns the rigid leaf or the z of the returning position in the first two cases. No assertion about that final selection is needed for a rigid application.

[Scan](../formal/CallbackGate.lean) starting with S empty. To provide branch j of the gate, do the following.

* For an unseen j, call Mⱼ on the continuation that adds j to S and continues the scan. Save its argument if j = i, and otherwise ignore the argument.
* For a seen j, return the saved argument if j = i. Otherwise return Mⱼ applied to the identity.

There are at most m new visits. At fuel zero use only the second rule, with the identity result as an initial saved value. Each branch can be written as a typed expression. The theorem at this stage concerns the interpretation of the scan.

## What Lean checks

A mode is either the original evaluation or a single edit numbered by a natural number. [Paid](../formal/CallbackChanges.lean) means that outside a list of at most the original score all edited outputs agree exactly with the original. Both a shape and a payload carrying the full normal readback at every level and every setting of the fresh probes must agree. A shape counts applications, including formal unary operations. If there are n applications and d distinct formal unary labels, the ordinary score is

```text
2n² + n − d.
```

A marked trial gets one further unit subtracted if an application supplied by the marked host survives. [Washing](../formal/CallbackWash.lean) removes this mark and preserves the payload.

[Callback.splice](../formal/CallbackSplice.lean) has these hypotheses.

1. Fix a syntactic y. In the row of m children, only Mᵢ may vary with the edit number. Sibling functions stay fixed, and must preserve the strong relation on varying inputs. All rows are real at a common supply level and have no marks from the caller. These semantic conditions include ordinary syntactic terms on rigid names.
2. Mᵢ pays for its edits when applied to any fixed real unary argument at any extension of the level. [Three experiments suffice](../formal/CallbackDetect.lean) given reality at the common level. Take a constant fresh ground name, the identity and a fresh unary symbol. Call the results W, A and B respectively.
3. At one specified index replace the whole call by the scan on the **original** row. At all other indices use the corresponding row with the original caller.

Then the resulting family is paid. It follows that a test with n ordinary output applications can distinguish at most 2n² + n individual edits. There is no claim that making several individually successful edits at once will succeed.

### Why three experiments work

[Substitution of a probe](../formal/CallbackSubstitute.lean) acts on shapes and simultaneously on the settings observed by the payload. Agreement on B identifies the entire function. W determines the unary context sending z to Mᵢ (λ_. z). If it drops z, the callback ignores its unary operand. A context that retains z at cost zero is the identity.

For [changing operands](../formal/CallbackApply.lean) first restrict the possible edits to the exceptional list of B. At an identity operand use A. At a constant operand use W and the argument's own list, unless W already discards it. At a proper operand, meaning a nontrivial context retaining its argument, substitution pays for B. This proves preservation through arbitrary syntactic contexts on the restricted edit set. It also covers a caller using a different operand on each reentry.

### Why the caller can pay for one more edit

A rigid application made by y pays directly when its mark survives. A callback that ignores its operand ends the visible part of the chain. [Keep the prefix through this first reset](../formal/CallbackInspect.lean). On a leaf or such a prefix, W alone suffices at a visited position. If the output is no larger than this probe, removing repeated positions leaves the same value.

For a return of an earlier bound variable, let p be its binding position in the word. The result has the form

```text
prefix (Mₚ suffix)
```

where prefix and suffix compose the unary contexts determined by the W probes before and after that occurrence. Suppose there is no reset.

* If i differs from p, W at i suffices. At equality of sizes, the scan retains every positive contribution. In the case where the suffix contributes the whole cost, Mₚ on a fresh unary symbol has just one application. [The single-copy lemma](../formal/CallbackCopies.lean) recovers its precise effect on the payload.
* If i = p and the suffix is the identity, use A and, for repeated positions, W. Two positive contributions have strictly smaller combined score. In the remaining tight case the scan agrees.
* If i = p and the suffix is proper, use B. At a size tie the prefix costs zero and the suffix has one application. The scan keeps it unless it comes from the returning position itself. In that case all formal labels of the suffix already occur in B. Replacing the fresh unary symbol loses a distinct label, [making the estimate strict](../formal/CallbackPattern.lean).

## Independent check and next question

[The finite evaluator](callbacks_check.py) computes outputs by running the original caller and its ground gates. For each selected child it tries subsets of probes against every replacement in a finite callback menu. On 99,709 trials with two or three children it found 19,348 changed results. In 268 the cheapest sufficient probe set plus one used the full budget. These counts are computational evidence. They cover a finite menu of unary words.

One tight example uses a returning position followed by another call to the same position. Compare `M q = f (q a)` with `M' q = f (q (q a))`. They agree on W and A. The caller `k (λx. k (λ_. x))` returns `f (f a)` on M and `f (f (f a))` on M'. The scan returns `f a` on M. The fresh unary experiment on M has two applications and one formal label. Its score is 9 and the original score is 10.

The next question is whether one minimum-cost term with the gates available can enforce this bound on every path simultaneously. It requires a strict decrease after normalization and a width argument when the gates are put back. In a gate branch the new unary binder does not occur in the expression for zⱼ. Counting all enclosing function binders would miss this distinction.
