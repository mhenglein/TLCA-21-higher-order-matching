# Width between designated applications

**Lean result.** Fix one ground body in an open context Γ and N static trials. Suppose each trial succeeds in the same finite observation frame and a [scheme](../formal/StretchShorten.lean) satisfies the conditions below. There is one long body with the same normal output on **every** trial. Its maximum nesting of function binders, plus the number of function variables in Γ, is at most the following computable bound.

Take F to be the frame, H the largest number of heads in its pool, and C the largest 2k² + k for a pool member with k applications. A lambda contributes no head. Count all variable and constant occurrences as heads, so k is one less than the head count. Choose M at least the number of function arguments and the length of the [finite table](../formal/Tables.lean) for each relevant type. These include the pieces of the result, context and allowed symbols, including the ground spares. Start at any upper bound z for the number of function variables in Γ. Apply this map NH + 1 times.

```text
grow(z) = z + M + (M+1)^(z+M) C M
```

[StretchOps.shorten](../formal/StretchShorten.lean) has no parameter for the number of ground variables, the size of any supplied term or the number of visits to a callback. A trial succeeds if the frame reads a code for its result. In particular its external context must be shorter than the frame limit. Empty suites are allowed.

## Hypotheses

The input body must be long and use allowed symbols. The scheme marks its variables as follows.

* **Ordinary.** Order at most three.
* **Bank.** Type Hₘ = ((o → o) → o)ᵐ → o with m positive and one atom o. Here powers indicate repeated curried arguments. The context must include [selection gates](callbacks.md) for that variable, with the correct interpretations on every trial.
* **Cut.** The variable can have a designated replacement term in the *same context*. This plan must be expanded in the sense of [Clean](../formal/CompleteHeadReady.lean). Redexes are allowed. It must yield a strict saving in the [cost interpretation](../formal/StretchPlan.lean) also used to price the bank edits. One way to arrange this is to use only lower-priced variables and set the price of the cut variable after theirs.

On each trial a cut function without a plan must read as a [bare head](../formal/Visibility.lean) with a unit to spare. A planned cut function has order at most four. It must stay **safe** when changed to its plan at any one index. The other indices use the original supply. Safety at an arrow quantifies over arbitrary safe families of arguments. At ground it requires that at each readback depth, the number of indices that change the code is at most the original head count. [Permit](../formal/StretchBare.lean) gives the precise test including the ground case. All trials use the same labels, plans and prices. Equality of the original and planned values is sufficient on a syntactic trial. Safety also allows fresh behavior under a surviving rigid head.

## Two estimates on one minimum

Choose a [minimum-cost long body](../formal/StretchMinimum.lean) with those outputs. Even an expanded replacement with redexes would contradict this minimum if it were cheaper. Normalization preserves the outputs and cannot increase cost. We apply this fact twice.

**How many cuts can a branch cross?** A branch crosses a head when it enters one of its arguments. Constants and newly bound names of order above three also count as cuts. The [layer edit](../formal/StretchEdit.lean) changes all sites on one layer. At a planned cut it changes the head variable to the plan. At a bare cut it can discard the entire ground application, replacing it with the spare. The cost [strictly decreases](../formal/StretchCheaper.lean) for each layer along a longest such branch. The ground step is needed because individual bare variables can have zero price.

For each trial, [safety](../formal/StretchControl.lean) bounds the exceptional layers by its output head count. Functional arguments of a head of order at most four have order at most three. Their own binders are ordinary, so safety against arbitrary varying inputs suffices. An argument of higher order is read back under fresh names at a bare head. Its entire readback is charged to the original output. Every layer must be exceptional somewhere by minimality, giving [at most NH layers](../formal/StretchMinimum.lean).

**How long can a branch run before a cut?** A [local edit](../formal/StretchPath.lean) stops at cuts. It uses the same [callback scan](callback-width.md) as before. For a ground subterm, r proposed edits cover up to rM function binders before cuts. To make this estimate useful below arbitrary applications we need tests at the subterm, even though a single original trial can reach it many times.

[Keep](../formal/StretchSample.lean) requires positive preservation on all syntactic trials of the local context satisfying just the gate equations and the usual validity conditions. It drops the plans and the bare-head requirements. It passes through [both sides of application and under lambda](../formal/StretchObserve.lean). Hence any strictly cheaper expanded local replacement meeting Keep would contradict the root minimum.

Here is the [sampling argument](../formal/StretchCover.lean). Index successful local trials by the assignment of frame values to the **function** variables. For each inhabited index choose one successful trial. Leave its functional supplies fixed and replace each ground supply by a different fresh variable. These formal trials need not succeed in the frame. They still have the correct gates, because the gate variables and the bank variables all have function type.

1. Each formal output has [at most as many heads](../formal/StretchCost.lean) as its successful specialization. The proof lifts the size comparison at ground through the interpretation at all types. Thus one formal trial rules out at most C edits.
2. Conversion on a formal trial gives equality of denotations on every trial at that same index. [Specialize](../formal/StretchSample.lean) the fresh variables to arbitrary ground values, interpreting the other names in the original external context. No identification of two external contexts is needed.
3. Equality at every successful trial gives Keep at ground, including tests after weakening. With f ambient function variables there are at most (M+1)^f indices. Every proposed edit must be ruled out, by the [local minimum](../formal/StretchLocal.lean).

The leading lambdas of a long argument add at most M function variables. The [local bound](../formal/StretchTop.lean) therefore changes z to at most grow(z). [Following a branch](../formal/StretchSegments.lean) uses one initial estimate and one more for each crossed cut. Both estimates hold for the same term.

## Remaining obligation

This is an estimate in the extended context. To decide a matching fragment one needs uniform plans and gates for the component tests, bounds on the added variables and types, and a width estimate after substituting their definitions. A positive result for one trial at a time would leave the requirement for a single term unresolved. In particular [two operations in a callback](twins.md) can defeat the local scan. **Unrestricted matching remains open in this verification.**
