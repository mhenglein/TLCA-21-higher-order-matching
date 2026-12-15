# One call with a numeral on the right

Start with a Church-typed expression `p[y]` and ask whether some
closed `y` makes it Church two. The expression may use `y` many times.
We can ask an equivalent question with **one written call** of a new
unknown `z` and Church four as the entire target. There is no additional
observer parameter.

Write `C = (o → o) → o → o`. For a term `v : C` define

```text
B(v) f x = v (λ_. v f x) (f x).
```

On genuine numerals, zero becomes one and every positive number stays
the same. For example, if `v` represents two, the constant function
returns `f (f x)` both times. Now form the [typed equation](AdvNumeral.lean#L250)

```text
λf x. z (λy. f (f (B(p[y]) f x)))  =  λf x. f (f (f (f x))).
```

In the syntax we bind the argument of B once. If `y : T` then
`z : (T → o) → o`. For a solution `t` of the original equation,
[choose](AdvNumeral.lean#L304) `z = λk. k t`.

## Why a nested call cannot supply the missing steps

The [general lemma](AdvNumeral.lean#L319) uses a target `n ≥ 2`,
a prefix of `r ≥ n` copies of `f` and the new target `r+n`. It allows
arbitrary auxiliary types and rigid constants in the original test
and the candidate.

Evaluate a numeral on successor and zero. A surviving rigid constant
returns failure. The [counter lemma](AdvCounter.lean#L121) proves that
a numerical answer characterizes the corresponding numeral up to βη.
By the [head argument](AdvMarker.lean#L60), a successful candidate has
the form `λk. k (u k)`. Its outer call contributes `r`, so the result of
B must be `n`. But `u` itself may use `k` as often as it likes.

Three evaluations of `p[u k]` resolve this problem. In the first two
we give `k` the callback in the equation, with outer successor and zero
already fixed.

1. Count steps from zero and call the answer `w`.
2. Start at one and let every step return `w`. This gives the result
   of B, hence `n`.
3. Count from zero again with every inner `k` replaced by a constant
   function that fails.

There is a subtlety at `r = n`. In the first evaluation a nested call
may receive a captured zero. Only the prefix of `r` steps is guaranteed.
In the second evaluation the input is safe. To see this, compare two
runs by the rule “if the first yields zero, the second yields one.”
This [relation](AdvNumeral.lean#L48) extends to functions by testing
related arguments. If `w` were zero, the second evaluation would be
one, contrary to `n ≥ 2`. So its constant step and starting point are
both safe. [B cannot return zero on safe data](AdvNumeral.lean#L56).
Now each nested callback on safe data either fails or contributes at
least `r+1`.

The [three-way relation](AdvNumeral.lean#L86) records two implications.
A first result below `n` must survive erasure. A second result of `n`
forces `w = n`, and if the first result is `n` it too must survive.
Successor uses the first implication to justify the last step. A
nested call satisfies both implications because its first result
cannot be below `n` and its second cannot equal `n`. Induction over
the typed term covers calls under binders. [Recovery](AdvNumeral.lean#L133)
and [erasure](AdvNumeral.lean#L210) give a closed witness for the
original equation.

## The exact limit of this construction

Try a prefix of just one for the target two. Take `y : o → o` and
`p[y] = λf x. y (f x)`. No closed `y` can turn this into two. A nested
candidate can cheat in the new equation with target three.

```text
z = λk. k (λ_. k (λa. a))
```

The inner call uses the identity and returns two including its prefix.
The outer argument copies that result, and the outer prefix adds one.
[Every positive prefix shorter than n](AdvNumeral.lean#L382) fails by
the same example with `n-r` steps in place of one. A [different example](AdvNumeral.lean#L397)
covers no prefix. Thus [the exact condition](AdvNumeral.lean#L420) for
this transformation to work on **all** tests is `n ≤ r`. This says
nothing about the minimum numeral for other transformations.
