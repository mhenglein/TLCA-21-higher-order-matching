# Shortening whole Twin blocks

[Theorem](../formal/RepeatHeadTwin.lean) · [Repeated unary heads](repeat-head.md) · [Earlier obstruction](twins.md)

The selected blocks have the exact syntax of `Twin.step` with its
original y head. Fix the variables C, V, y and s. The incoming h
can be any in-scope unary variable at each block. A selected path
may cross arbitrary applications and lambdas between blocks. Write
X(p,q,u,v,k) for the tail inside the five binders of the block.
It may use all five and any older variables, including binders from
all preceding blocks.

Use D = o → o, I = identity and Kᵣ = λ_.r. For a tail X put

    X₀(q)        = X(I,q,I,I,I)
    XOrder(b,q)  = X(b,q,I,b,b)
    XCount(b,q)  = X(b,q,b,I,I)
    XOther(b,q)  = X(b,q,I,b,I).

On an active trial of mode s the entire block acts by

    X₀(λr. h(Xs(h,Kᵣ))).

In the blind mode it always returns the spare. The hypotheses
`Active` and `Blind` in [RepeatHeadTwinSite](../formal/RepeatHeadTwinSite.lean) require these
identities in the code model for arbitrary h and X. This is a
condition on C, V, y and s together. Other supplies are unrestricted.
`signals` in [RepeatHeadExamples](../formal/RepeatHeadExamples.lean) checks the original four trials.

## One strictly cheaper edit per block

Choose the edit before evaluating the trials. Use the control from
the repeated-unary proof with on(k) = k I (λw. k K_w I) and
off(k) = k I I.

* If X uses any of p,u,v,k, substitute identities for all four
  **inside X** and normalize. At each r the corresponding control
  receives the callback (c,b) ↦ h(c(Xs(b,Kᵣ))). The on choice
  returns h(Xs(h,Kᵣ)). The off choice returns h(X₀(Kᵣ)).
* Otherwise discard the whole block and use X₀(h). Give the
  control the callback (c,b) ↦ X₀(λr. c(h(b r))). The on choice
  reproduces the block since Xs(h,Kᵣ) = X₀(Kᵣ). The off choice
  gives X₀(h).

[RepeatHeadTwinStrict](../formal/RepeatHeadTwinStrict.lean) proves the size dichotomy. At equality
of sizes after the first substitution, the original tail depends
only on the surviving variables. [RepeatHeadTwinNames](../formal/RepeatHeadTwinNames.lean) and
[RepeatHeadTwinChoice](../formal/RepeatHeadTwinChoice.lean) ensure that an edit deeper down preserves
the required independence at every earlier block.

The auxiliary expression for each active trial represents the
original answer and every single edit. This is sufficient for the
support argument. There is no demand that two edits work together.
In a blind trial every change below the first selected block is
invisible, so reserving that one block covers all blind trials.

## Bound and scope

[RepeatHead.blocks](../formal/RepeatHeadTwin.lean) bounds the number n of selected
blocks on the path of an answer satisfying `Visit.Minimum`.
For trial output head counts Nᵣ the inequality is

    n ≤ ∑ᵣ (Nᵣ − 1) + b,

where b is zero for an all-active suite and may be one if blind
trials are included. With the required outputs of the four
original trials, n is at most four. This is a loose bound on that suite. The known short witness already has fewer heads than a single literal block. The theorem `shorten` produces
a strict saving above the bound, even without a minimality
hypothesis. In [RepeatHeadChecks](../formal/RepeatHeadChecks.lean), `saving` applies this
to the original chain at every length at least five.

The edit is allowed to change the enclosing C and V calls. The
local obstruction keeps those calls in place. This proof does not
cover arbitrary supplies of the two-callback type. The remaining
question is how to obtain a similarly cheap edit without the
displayed identities for whole blocks.
