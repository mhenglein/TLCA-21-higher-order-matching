# A numerical interface for arbitrary data terms

[Probe.term_view](AdvProbeView.lean#L603) and
[Probe.view_good](AdvProbeView.lean#L447) check the numerical step of
the [unrestricted proposal](candidate.md). The [typed operations](engine.md)
and [game tests](gates.md) use this result.

## What is uniform?

Let o be the data atom. A Church numeral at C = (o → o) → o → o
iterates its first argument. A box takes d arguments of type C and
returns C. Write n for the corresponding numeral when clear.
The counter interprets o as natural numbers or failure. Every rigid
constant in this model gives failure after all its arguments.

Allow a different interpretation of the supplied boxes in each row.
For ordinary data code, the syntax is the same in all rows. This code
can apply boxes, pass them around, nest arbitrary lambdas and use rigid
constants of any type. In particular the arguments it passes to a box
need not be numerals. We feed the final result d independent **positive**
numerals. Exactly one of the following behaviours holds over all rows
and all such inputs, provided there is at least one row.

1. Applying the output to identity and any endpoint gives failure.
2. The output acts like numeral 0.
3. The output acts like a positive numeral. A single circuit computes
   its value capped at 3.

The [circuit grammar](AdvProbeIterator.lean#L262) uses input wires, positive levels
1, 2 and 3, capped addition and multiplication, and an arbitrary specified
set G of unary row-dependent gates. The grammar is part of the theorem.
No argument from testing arbitrary functions for monotonicity is needed.

## What assumptions do the boxes need?

Each supplied value must have a closed term in each row. It must also
preserve a [logical relation](AdvProbeView.lean#L5) when applied to
definable arguments satisfying that relation. These are the two fields
of [Basis](AdvProbeView.lean#L496). For the second field it suffices to
take **any** raw box with the three behaviours above and protect it
with the following interface.

```text
clean(u) f x  = u id (u f x)
test(p,u) f x = (p id)^3 (p (λ_. u f x) x)
guardBox(h) p₁ ... p_d =
  test(p₁, ... test(p_d, clean(h p₁ ... p_d)) ...)
```

A positive p passes u exactly. Zero returns zero. The soundness
argument also covers every other definable p in the logical relation.

## Why the fresh endpoint matters

A ground family, up to the cap, must be a fixed tape coordinate plus
a uniform cost. The cost is zero everywhere or comes from a positive
circuit. A fixed zero does **not** satisfy this condition when the tape
is arbitrary. So a proof that supplied zero directly to test an open
term would have a gap.

1. Apply p to identity and a fresh coordinate. By [unary](AdvProbeView.lean#L82)
   it ignores its endpoint up to the cap, shifts it by a uniformly
   positive cost, or preserves it. In the first case the outer test
   itself determines the result. In the second the three shifts
   saturate. Both conclusions hold for an arbitrary inner expression.
2. In the last case p at a fixed row and tape is definable with
   successor and zero. The [substitution proof](AdvProbeView.lean#L483)
   supplies this fact even inside nested abstractions. The
   [word argument](AdvProbeIterator.lean#L101) now applies p to an arbitrary
   unary function g and endpoint x. Identity at 0 and 1 rules out an
   endpoint independent of x. Identity at 0 rules out every successor.
   Thus p acts like a fixed number of iterations on **every** g.
3. Apply p to successor and a fresh coordinate before instantiating
   that coordinate at zero. If the answer uses an older coordinate,
   set the fresh one to failure first. Every iterate of successor
   preserves failure, so the old result must be saturated, even when
   we later set the fresh coordinate to zero. Otherwise we read the
   uniform cost directly. This is [read_cost](AdvProbeView.lean#L178).
4. Only positive numerical arguments reach a raw box in the case where
   the proof uses its specification. [Composition](AdvProbeView.lean#L409)
   substitutes their circuits into its circuit. A failed result becomes
   constant failure through clean. [Powers](AdvProbeView.lean#L93) handles
   every definable unary argument of the resulting numeral.

Finally, the terminal C value on closed numerical inputs has no
successor or fixed zero available. [closed_shape](AdvProbeIterator.lean#L138)
forces it to be a numeral or to fail on identity. Testing at a fresh
endpoint and then reading at zero distinguishes these cases uniformly,
even when the numeral is large.

The [issue discussion](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/2#issuecomment-7710066568)
also identified the need for a fresh endpoint. The Lean proof uses
pointwise syntax and the word lemma for the second step.
