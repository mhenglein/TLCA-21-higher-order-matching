# Observing one Church numeral

The observation “is the result zero?” gives a decision procedure. Replacing zero by one makes the problem undecidable. The terms and the tests are pure simply typed lambda terms over one base type. There are no constants, recursion or effects.

## The question

Write `C = (o → o) → o → o`. Every closed pure term of type C is βη-convertible to a unique Church numeral. A numeral n takes a step f and a starting point x and returns the result of n steps.

Given closed pure terms F and G of a common type S, fix a natural number n. Ask whether

```text
for every closed pure Z of type S → C,
    Z F ≡βη Church n    if and only if    Z G ≡βη Church n.
```

Z can duplicate, discard or nest its argument. The input includes S. We count the base type as order one.

* For n = 0, [`Observation.zero`](FixedObserveZero.lean) proves correctness of a total decision procedure for every S.
* For each fixed n > 0, [`Observation.undecidable`](FixedObserveBits.lean) rules out every tape decider already on terms of order six. The same module also rules out a finite tree program recognizing agreement and a tape decider for one-sided separation.
* More generally, suppose the observer assigns a label to each numeral and gives all sufficiently large numerals the same label. Agreement means equality of labels in every pure context. If **all positive numerals have the same label**, use the zero procedure or always return true. Otherwise agreement is undecidable on order-six inputs. [`Observation.classify` and `easy_iff`](FixedObserveFinite.lean) give both results. The algorithm uses decidable equality of labels.

These statements concern agreement for a fixed observation. They do not settle agreement on the exact numeral in every context, or agreement for arbitrary predicates on natural numbers.

## Why zero is different

Apply the numeral to a constant step returning y, starting at x. Zero gives x. Every strictly positive numeral gives y. Thus a pure test distinguishing zero in one direction provides an open term t with two projection requirements. Substituting F for its argument must give x. Substituting G must give y.

[FixedZeroRows](FixedZeroRows.lean) decides those two requirements using the repository's [leaf solver](../undecidability/AdvRows.lean#L130) and [cellularization](../../formal/CellDecision.lean). The converse needs an extra argument. The solver can use auxiliary types and constants. Interpret x as zero and y as one. [FixedPurify](FixedPurify.lean) collapses the other types and symbols, then abstracts the successor and base point. This produces a pure tester returning the right counts on the two pure inputs. Test both directions to decide agreement.

## The reduction for positive n

Use the [order-five product Q](README.md#how-the-reduction-works). It has one free variable Y of type U. Some closed substitution makes Q Church one exactly when the original binary PCP instance has a solution. A pure substitution then suffices.

For a closed q of type C, let I be the identity on o. Define the following two transformations. The exponent on a unary function means iteration.

```text
A(q,f) = λ x. q I (q f x)
F = λ Y f x. A(Q[Y],f)ⁿ x
G = λ Y f x. A(Q[Y],f ∘ f)ⁿ x
```

The displayed notation is an abbreviation for [closed simply typed terms](FixedAmplify.lean). The common type is `U → C`, of order six.

If Q[Y] is Church one, the context that supplies Y gives n on F and 2n on G. If there is no such Y, compare the outputs up to n, identifying all numbers above n. This relation is stable under successor. The [context lemma](FixedThreshold.lean) extends it to higher types by testing related pairs of **definable** arguments. It suffices to compare the displayed terms on identical closed arguments. The proof uses the original symbols a and c as semantic probes. The actual pair and the quantified contexts are pure.

Every closed step f in this interpretation is either constant or adds a fixed d. A constant is idempotent, so the two outputs coincide. When f adds d, the [counting lemma](FixedView.lean) gives k, m and one flag for q, independent of d and x. If q discards its base argument, the outer q I hides the difference. Otherwise A adds `2k + md` on F and `2k + 2md` on G. Thus the outputs are

```text
x + n(2k + md)       and       x + n(2k + 2md).
```

If they differ and the smaller is at most n, we must have k = 0 and m = d = 1. With the base argument retained, the counting lemma then implies q is Church one. This contradicts the assumption. [FixedDistinguish](FixedDistinguish.lean) and [FixedObserveHard](FixedObserveHard.lean) formalize the argument for arbitrary nested tests.

For eventually constant labels, use the last positive index n at which the label differs from its successor. All larger values have the same label, and n and 2n have distinct labels. The same reduction works.

## Scope and dependencies

The negative result uses [Takeshi Tsukada's theorem and formalization](README.md#reproduction-and-scope) through the product. The positive result uses the repository's proof for leaf targets. The input encoding is the ordinary equation encoding with an empty unknown context. It records the two closed terms and their common type. The decision predicate is the quantified test above. Run the [common checker](README.md#reproduction-and-scope) to verify both parts.
