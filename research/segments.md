# Every individual default can matter

This [Lean example](../formal/SegmentWide.lean) tests whether the [path argument](loft.md) could survive one more higher-order input using a default that forwards the private function. It also separates this question from minimum width. It is independent of the [undecidability proof](scans/README.md).

Use one atom o and types `D = o → o`, `J = D → o`, `S = J → o`, `K = S → o`, `Y = K → o`. Put I for the identity on o. Consider the [closed terms](../formal/SegmentGates.lean)

```text
B₀ = λW. W I
B₁ = λW. W (λ_. W I)
C₀ = λk. k B₀
C₁ = λk. k (λV. k (λX. V (λx. X (λ_. x))))
```

The B terms have type S and the C terms have type Y. For p of type S define `h(p,W) = λb. p (λr. b (r (p W)))`. The [key equality](../formal/SegmentAnd.lean) is

```text
Cᵢ (λp. Bⱼ (h(p,W))) = B(i ∧ j) W
```

where the index on the right is Boolean conjunction. Lean checks all four cases with W open.

Use the one ground equation `X C₁ = F (F a)`, where X has order seven and F and a are rigid. Start with `W = λq. F (q a)`. Use n+1 consecutive calls `c (λp. …)` in the body of `λc. …`. At each step replace W by h(p,W). Finish with B₁ applied to the resulting expression. [The stack](../formal/SegmentStack.lean) writes out the last contraction in long form. Its calls have distinct argument depths 0 through n. At an unprotected depth we may replace c by C₀.

* [Exactly the full set](../formal/SegmentSites.lean) of n+1 depths is required. Omitting any one changes the result to `F a`. The original target always has three heads.
* The same candidates [exceed width n](../formal/SegmentActive.lean) because each new p joins every earlier one in the carried argument. The [same equation](../formal/SegmentWide.lean) has a constant answer of width zero.

Thus even a forwarding default can have unbounded cost in the number of sites that must be retained in an arbitrary answer. This concerns the particular C₀ above. It differs from the blank-supplying default in [Loft](loft.md). This example alone gives no obstruction to choosing another answer.
