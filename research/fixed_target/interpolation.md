# Two rows with closed arguments

There is also an undecidable class of **interpolation** problems. Each input consists of two closed terms F and G of the same type `T → o`. The only unknown Z has type `(T → o) → o`. The equations are literally

```text
Z F = a
Z G = c a
```

Here T has order five, F and G have order six and Z has order seven. The signature has one base type and just a and c. The order-five result in [the main note](README.md) permits repeated occurrences of the unknown in the left sides. This result allows exactly one occurrence in each, as the head applied to a single closed argument. It leaves a gap between orders five and seven for this restricted version.

## Why nesting does not help

Given the pure product `Q[Y]` from the order-five reduction, form

```text
F = λ Y. Q[Y] I a
G = λ Y. Q[Y] I (Q[Y] c a)
```

If Y works, the pure term `λ h. h Y` works. Conversely a solution Z could call its argument many times and even use the result of one call inside another. We need to exclude that possibility as a source of false positives.

Interpret the base type by the natural numbers, a by zero and c by successor. Say that i is related to j if j below two forces i to equal j. This relation is reflexive and transitive, and adding one preserves it. At function types, test the two functions on related pairs of **closed terms**. All terms preserve this relation, by induction on their construction. [FixedContext](FixedContext.lean) supplies the closed terms by actual substitution. It never assumes that arbitrary functions on sets can be named by terms.

Suppose no Y works. For every closed Y, the two values F Y and G Y are related. Indeed, [the counting lemma](FixedView.lean) gives F Y equal to k. When the base argument is discarded, G Y is also k. When the base argument survives, G Y is 2k + m. If this last number is below two, either both values are zero or k is zero and m is one. The latter would make Q[Y] Church one, against the assumption.

Now take any related Y and Y'. The values F Y and F Y' are related by preservation. The values F Y' and G Y' are related by the preceding argument. Transitivity gives the relation on F and G, so **every** Z gives related outputs on F and G. But zero is unrelated to one. This contradicts the two equations.

## Checked statements

[FixedInterpolate](FixedInterpolate.lean) proves the context argument. [FixedSeventh](FixedSeventh.lean) verifies the syntax, pure witnesses, open solutions and the literal `Z F`, `Z G` equivalence. [FixedSeventhBits](FixedSeventhBits.lean) gives a machine for the encoded rows and proves the impossibility of deciding them. Use the [common checker](README.md#reproduction-and-scope). This construction uses Tsukada's reduction through the order-five product.
