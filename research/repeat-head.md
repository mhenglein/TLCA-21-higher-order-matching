# Counting repeated unary heads together

[Whole substitution](../formal/RepeatHeadProblem.lean) · [Static trials](../formal/RepeatHead.lean) · [Application to two callbacks](repeat-head-twin.md)

All new Lean declarations below are in `Matching.RepeatHead`.

Let `count t` count an application of a variable h of type i → i,
for any atom i, when the application is inside the argument of
another application of **the same binder**. Count it once even if
there are several such ancestors. Count throughout the syntax,
including under lambdas. In h(k(h(k(h x)))) the count is three.
In B(h x)(h x) the count is zero. See [RepeatHeadCount](../formal/RepeatHeadCount.lean),
[RepeatHeadExamples](../formal/RepeatHeadExamples.lean) and [RepeatHeadChecks](../formal/RepeatHeadChecks.lean).

## The two bounds

For a long ground term t over the allowed alphabet, take any list ps
of static syntactic trials. Trial r supplies one term per free
variable. Write Nᵣ for the head count of the resulting long normal form.
If t has minimum head count among long terms over the same alphabet
agreeing on all those outputs, `bound` in [RepeatHead](../formal/RepeatHead.lean) gives

    count t + length ps ≤ ∑ᵣ Nᵣ.

No ordering or restriction on the types of the trials is needed. For
an arbitrary such t, `replace` proves existence of a replacement
saving at least the excess in this inequality.

For a matching problem P take any solution σ of minimum total head
count among long solutions using the problem alphabet and ground
spares. Write H for the number of heads of the long normal form of
the right side. [RepeatHead.whole](../formal/RepeatHeadProblem.lean) proves

    ∑ⱼ count (σ j) < H.

Each declaration contributes once, including when several
declarations have the same type. `exists_bounded_repeats` supplies
such a bound whenever P is solvable. This result allows arbitrary
orders, distinct atoms, arrow results and shared or nested calls.
It uses the whole matching equation directly.

## One outer use suffices

At a first h, write the term as h(F(b₁,…,bₙ)), with a separate
unary input bⱼ for each descendant occurrence of h. Originally
every bⱼ is h. Replacing any of them by identity I removes one
applied head. There may be arbitrary intervening binders.

Use a separate control at each index. Let Kᵥ be the constant unary
map returning v. The mask gives each control one of two values.

    on(k)  = k I (λw. k K_w I)
    off(k) = k I I

One control can switch h(U(h)) to h(U(I)). Give it the callback

    k(c,b) = h(c(U(b))).

Then k(K_w,I) is h(w), so the second call recovers h without
evaluating U. For many switches let E₀(X) = h(X) and use

    Eⱼ₊₁(F) = controlⱼ₊₁(λc b. Eⱼ(λb₁ … bⱼ. c(F(b₁,…,bⱼ,b)))).

Inductively E uses each bⱼ as h or I according to its own switch.
`guard` in [RepeatHeadGuard](../formal/RepeatHeadGuard.lean) gives this construction in
arbitrary surrounding environments. [RepeatHeadTable](../formal/RepeatHeadTable.lean) keeps the
independent inputs for each ancestor. [RepeatHeadTree](../formal/RepeatHeadTree.lean) applies
the construction at every first h and numbers all repeats in
disjoint ranges. It covers interleaved applications of different
binders and occurrences on different branches.

The controls appear only in an auxiliary interpretation. Ordinary
symbols use even serials there. Odd serials at the required relay
type give the independently switchable operations. The on term
is closed and has no constants. Thus `Relay.swap_safe` applies
directly, with no initial payment for visible rigid symbols of
the relay. `support_down` in [RepeatHeadRead](../formal/RepeatHeadRead.lean) uses
`Relay.GoodAt.bound` after quotation. For output size N, keeping
fewer than N controls suffices to preserve the entire output under
every setting of the remaining controls.

For a suite, take the union of the supports. For the whole
equation, give each component a disjoint range, use the same
indices wherever that component is called, and take one support
for the result. The final terms use only the original syntax
with selected unary applications removed.

## Limit

There is no bound here on the number of first uses of distinct
unary binders. Many different variables can be live with no
repeated head. The unrestricted decision question remains open.
