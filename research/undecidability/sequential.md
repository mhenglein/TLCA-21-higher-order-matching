# Can the hidden bits enforce sequential evaluation?

**Two attempts to represent divergence fail in opposite ways.** Repetition
admits an answer that no sequential Boolean program can give. A constant
failure forbids even short-circuit AND. These are tests of proposed
encodings of partial Booleans in [the hidden type B](hidden.md).

The motivation is [Loader's undecidability result for finitary PCF](https://doi.org/10.1016/S0304-3975(00)00194-8).
Here PCF means the simply typed language with Booleans, a strict
conditional and divergence. We test a necessary step for transferring
the result. We do not assume a translation of all PCF terms or a
characterization of their contexts.

## The three positive demands

Write T and F for true and false, and ⊥ for divergence. Consider

```text
H F ⊥ = F
H ⊥ F = F
H T T = T.
```

This is the standard parallel conjunction test. A sequential program
cannot start with either input. One of the first two calls would get
stuck. Without consulting either input it cannot change its answer.

[Sequential](AdvHidden.lean#L139) gives the typed argument. At the
ground type relate a triple (x,y,z) if x is undefined, y is undefined,
or all three agree. At a function type apply related functions to related
input triples. Both Boolean values, divergence, strict if at every type
and all terms built from these primitives preserve this relation. Each
input column above is related, while the output column is not. This is
a proof about the partial Boolean model. The Lean file does not formalize
the operational semantics of PCF.

## Repeating a call admits a false positive

Take C = (o → o) → o → o and B = C → C → C. Use the exact pure terms

```text
N p f x = p (λ_. f (p id x)) x
T p q f = p (N q f)
F p q f = N p (q f)
Jₖ p q f x = (p (q f))ᵏ x       k ≥ 2.
```

The exponent means iteration. Jₖ tries to mark a failure by repeating
the whole call. On positive Church numerals p and q, the exponent is
at least two, so it cannot give Church one.

Fix an endpoint x. Put M = λg _. m g x, which ignores the input to the
unary function it returns. Write 1 for Church one and I for the
identity on C. The following two observations take B back to C → C.

```text
L b m f x = b M 1 f x
R b m f x = b 1 M f x
```

| b | L b | R b |
| --- | --- | --- |
| T | I | N |
| F | N | I |
| Jₖ | I | I |

The last row holds because repeating a constant function at least once
has the same effect as using it once. These identities hold on *arbitrary*
m. Now take the single closed term

```text
H b c p q f = (L b (L c p)) (R b q f).
```

[Parallel.all_counts](AdvHidden.lean#L301) proves all three demands as exact
βη equations at B. The two occurrences of ⊥ can even use different
repeat counts. The proof establishes the three responses only. They
already exclude sequential evaluation.

## An inert failure blocks a valid program

Try any closed value D at B that always returns false in the repository's
[bit model](../../formal/Signals.lean) with every rigid constant dark.
A function returning a fixed rigid ground error is one such value.
Short-circuit AND must satisfy at least

```text
H F D = F
H T F = F
H T T = T.
```

These demands have no solution, even with arbitrary spare constants.
Decode a reply b by applying it to Church two and one. The two Boolean
replies decode to different numerals. The first test would force the
second and third replies to decode to the *same* numeral.

The stronger [Silent.independent](AdvHidden.lean#L375) explains why. Let
t take a hidden bit and a second argument of **any** type, returning C.
Run it with a dark second argument. Apply the result to identity and
the true marker in the bit model. If that marker survives, it also
survives after flipping the bit. Now the result at either bit is
βη-independent of the second argument, even for arbitrary replacements.

The proof relates one bit calculation to two calculations in the
normalization model. At ground type a true bit requires the other two
values to agree. A dark argument therefore relates to any two
replacements. Identity in the first run relates to any common unary
function in the other two. A surviving marker forces equality on every
such function and any common endpoint. This yields βη equality at C.

Run `python3 -B research/undecidability/check.py` from the repository root.
