# One written call, including after normalization

Write `q y = r`. The expression `q` can use its input `y` many times.
The two expressions may also depend on other parameters, such as
`f` and `x`. The witness for `y` has to be closed.

Introduce a fresh variable `g`, bind it outside the equation and ask for
a closed `z` instead.

```text
z (λy. g (q y)) = g r
```

This equation has **one head call** of `z`. A solution may call its
argument many times. The new variable `g` can use a type already present
in the problem. The [equivalence](AdvMarker.lean#L159) works for any
types and any parameter context in the repository's matching convention.

## Why a nested call cannot help

Suppose a candidate is `λk. k (u k)`. When `k` becomes the test
`λy. g (q y)`, its outer call yields

```text
g (q (u (λy. g (q y)))) = g r.
```

1. **First cancel the outer g.** Both sides have the same free head
   variable. Its arguments must have identical βη normal forms.
   [Cancellation](AdvMarker.lean#L92) is syntactic. It does not assume
   every interpretation of `g` is injective.
2. **Now set g to a constant function.** Inside the remaining equation
   the argument supplied to `u` becomes `λy. c`, independent of every
   parameter. The [closed witness](AdvMarker.lean#L118) is `u (λy. c)`.
   Reversing the two steps would only show `c = c`.

Why do we get a candidate of this form? Its long normal form starts
with `λk` and ends at a ground type. The head is either `k` or a rigid
constant. In a model where all rigid constants return the empty value,
let `g` return a nonempty value. The equation rules out the constant
head. [The argument](AdvMarker.lean#L60) permits arbitrary constants and
types inside the supplied term.

In the other direction `λk. k t` works whenever `t` solves the original
equation. This direction preserves purity. Extracting an arbitrary
solution in the first direction can use a spare constant, as permitted
by the [general convention](../problem.md). The queue construction
separately [supplies a pure witness](AdvMarkerFragment.lean#L156) on
each positive input.

## Application to the independent queue proof

For the [direct equation](direct.md), take the two parameters `f, x`
and the answer `f (f x)`. Only the final result is observed. The target
is always `λf x g. g (f (f x))`. The [printer](AdvMarkerMachine.lean#L53)
produces the entire typed equation. The fixed answer type has order
three when atoms have order one.

* At `j = 0`, all types use atom 0, including the result of `g`.
* At `j = 1`, only atoms 0 and 1 occur. The target is
  [literally the earlier continuation target](AdvMarkerQueue.lean#L26),
  including its type.

The old unknown type `T` has order seven. With repeated calls, an
[outer observer alone](AdvMarkerQueue.lean#L145) suffices at that same
order. With one call the new type is `(T → oⱼ) → oⱼ`, of order nine.
The [restrictions](AdvMarkerFragment.lean#L112) check every subterm in
both inputs. The witness family meets the same bound. The argument
passed to the unknown can refer to the target binders, so this is
not a single closed interpolation test.

The [literal counter](AdvMarkerFragment.lean#L267) counts occurrences
of variable level zero before and after normalization. That is the
unique free variable. All lambda binders have higher levels. The
[one-atom machine theorem](AdvMarkerMachine.lean#L133) makes both counts
explicit. The [order-seven theorem](AdvMarkerMachine.lean#L140)
retains the earlier two-atom target with unrestricted occurrence count.
These results do not establish that the orders are optimal.

Run the focused check from the repository root with
`python3 -B research/undecidability/check.py --once`. It adds four
files to the order-seven proof and imports no external undecidability
theorem. The [earlier origin argument](origin.md) tracks the source of
a successful observation and remains available in the full archive.
