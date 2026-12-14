# Width for several unary callbacks

**Lean result.** Let o range over the atoms. Write K for (o → o) → o and Hₘ for K → … → K → o with m arguments. Suppose each direct parameter of each unknown has order at most three or has type Hₘ for some o and m ≥ 1. Different parameters may use different atoms and arities. [Callback.solve_iff](../formal/CallbackBound.lean) decides positive simply typed βη matching under this hypothesis. There is no height condition on the target and no compatibility condition on the supplied terms. A shared unknown can appear inside its own arguments.

This covers part of order five. Another [decision](relay.md) allows one callback taking any number of unary arguments. [Callback.answer?](../formal/CallbackDecide.lean) keeps the earlier verdicts by fallback. A problem mixing the two kinds need not pass either check. **Unrestricted termination is open.**

## The bound

Use the [finite comparison frame](../formal/CallbackWidth.lean) F of the right side of the given problem P. Count applications in a code by counting heads and subtracting one. A lambda leaves this count unchanged. Define

* C as the largest value of 2n² + n for n applications in a code in the pool of F
* M as the largest number of function arguments in a type in the palette of P
* f(a) as the number of function arguments of a
* L(a) as the length of the list of comparison keys `(Positive.keys F a).rows`.

The sufficient [live width](../formal/CallbackWidth.lean) is the maximum over unknown types a of

```text
f(a) + 1 + L(a) C M.
```

Empty maxima are zero. Only the bound and the bounded search are needed for the decision. The proof uses minima over programs and syntactic witnesses to the comparison keys. The algorithm need not find those witnesses. The finite tables can be very large.

## Proof

**1. Use temporary variables.** Open the leading lambdas of one component. Fix a finite list of trials assigning terms to its parameters. These terms can be open under rigid names. For each parameter y of type Hₘ add a variable for each of its [ground gates](callbacks.md). Thus a gate takes m ground arguments. [Enumerating subsets](../formal/CallbackTerm.lean) suffices because only membership matters. [Expansion](../formal/CallbackShrink.lean) sends each gate to its implementation using y and leaves copies of all the original parameters. Renaming into this extended context and expanding back is the identity, so there is a term passing the expanded trials.

**2. Make every proposed edit cheaper.** Use the [first-visit program](../formal/CallbackProgram.lean) for y with one distinguished child. The program may copy arguments, but calls y only through the temporary variables. Give y a [cost](../formal/CallbackSumRate.lean) one greater than the pointwise maximum of the costs of the m programs. This is well founded because the gates are separate variables. The interpretation of application charges for its argument even when evaluation discards it. Strict improvement therefore passes through all enclosing applications and lambdas. The [normalization lemma](../formal/CallbackFold.lean) keeps the strict inequality when the edited term is put in long form.

**3. Follow a path in the term.** Write expense for the maximum number of function binders on a path. [Induction](../formal/CallbackSmall.lean) offers a single family of r strictly cheaper edits, chosen before evaluating any trial. Expense is at most rM for a ground body. For a function add the number of its function arguments to allow for the leading lambdas.

* At an ordinary head of order at most three the arguments have order at most two and need no allowance for their leading blocks. [Keep a child family with largest count](../formal/CallbackFixed.lean). The strong relation handles its changing values.
* At a rigid head, [read back](../formal/CallbackRigid.lean) even high-order arguments. A surviving application pays for one extra edit replacing the call by a spare ground constant. That edit covers a leading block in the chosen argument. A bare rigid leaf needs none.
* At y [choose a child of largest expense](../formal/CallbackPath.lean) and add the edit replacing the call by the program for this child. The [local bound](../formal/CallbackSplice.lean) applies on every expanded trial. It lets the fixed sibling functions receive different inputs on different visits.

**4. Use minimality once.** Take a [least-cost long body](../formal/CallbackInk.lean) in the extended context passing all expanded trials with the required alphabet. On each trial, all but at most 2n² + n of the edits preserve that trial, where n is the number of applications in its normal output. [Readback](../formal/CallbackDraw.lean) gives this count exactly from the shape. The union of the exception lists must cover all r indices. An omitted index would give one cheaper term passing every trial after normalization. Thus r is bounded by the sum of the trial costs. Nothing here requires two edits to work together.

**5. Remove the gates.** [Reinsertion](../formal/CallbackSlots.lean) adds at most one to the bound on live width in addition to the f(a) original function parameters. A gate applied to ground terms zⱼ expands to y with arguments λq. q zⱼ or λq. zⱼ. A copy of zⱼ under the new binder has no reference to q. This is why the bound counts live variables, even when arbitrarily many gate implementations are nested.

**6. Replace the full substitution.** [Finite tests](../formal/CallbackWidth.lean) supply at most L(a) trials for a component and their normal outputs belong to the pool. The preceding construction agrees with all these trials. [Positive replacement](../formal/CallbackBound.lean) now gives a single bounded substitution solving the original problem. Only this last step passes from static tests to an arbitrary left side. Soundness follows from exact bounded search.

## Checks and limit

[Examples](../formal/CallbackExamples.lean) prove that the computed width grows at least as n + 1 on the growing-width family. They cover the reentry problem and both verdicts on pairs failing the common-completion and relay checks. The positive pair uses the [two signals](../formal/ChoicePair.lean) that require more than independent ground selections. The negative pair would have to select the free variable on one signal and produce an application on the other, contradicting [preservation of that selection](../formal/ChoiceSignals.lean). Both verdicts follow by proof, without evaluating the very large search tables. The guard rejects the audited order-seven and order-nine unknown types.

The next question is how to retain a bound through reentry when a callback takes two unary arguments. A single call can use one copy of the callback to supply arguments to another copy. For such a head one must justify any proposed count of distinguishable descendant edits, even before adding an edit for that head.
