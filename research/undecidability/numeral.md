# One call with a numeral on the right

## Preserve the exact target

Take the smallest example that matters for the [queue proof](direct.md).
We want a closed `y : T` with `p[y] = λf x. f (f x)`. The expression
`p[y]` may mention `y` many times. Put `I = λa. a` and `H(v) f x = v I (v f x)`.
Give the new unknown `z` type `(T → o) → o`. The new equation is

```text
λf x. z (λy. H(p[y]) f x)  =  λf x. f (f x).
```

[Lean proves equivalence for every Church numeral n](AdvAvoid.lean#L202),
including zero and one, for any type T and any expression
`p : (o → o) → o → o` in context `y : T`. The target stays exactly the
same. This is a transformation. Hardness at a particular n still needs
a hard source test at that n.

The test H is the [cleaning operation in the queue proof](AdvSyntaxWalk.lean#L17).
Using it here was suggested by G in the repository's
[two-row interpolation proof](../fixed_target/interpolation.md).
Here f and x are bound outside the call. They are unavailable as
constants to z. The argument for this one equation uses no external
undecidability theorem.

### Why it works

If `t` solves the old equation, [use](AdvAvoid.lean#L188) `z = λk. k t`.
The outside copy of a numeral iterates the identity, so H keeps all
numerals unchanged.

For the converse, suppose no closed input solves the old equation.
Count with `f` as successor and `x` as zero, sending rigid constants
to failure. A ground result is safe when it is **anything except n**.
A function is safe when it sends safe arguments to safe results.
Only test arguments [represented by terms](AdvAvoid.lean#L23) in the
two variables f and x. Substitution and induction on terms show that
every closed candidate z preserves safety. This covers arbitrarily
nested calls, including calls inside lambdas.

It remains to show that the callback is safe. Suppose a safe input
represented by u makes it return n. Write `v = p[u]`. Then v is safe.

1. The function `v I` is safe. If it takes `v f x` to n, then
   `v f x` already equals n. Hence `v I n = n`.
2. The value `v I failure` cannot be n. Thus v cannot discard its
   own last argument.
3. The [word lemma](AdvTraceWord.lean#L354) now says that v applies
   a sequence of steps to that argument. These steps are its own
   step and copies of the captured f. With its own step set to I,
   any captured f would strictly increase n. So there are none.
4. We can [replace both free variables by rigid constants](AdvAvoid.lean#L96)
   and still get n on successor and zero. The [counter lemma](AdvCounter.lean#L121)
   turns this into a genuine closed solution of the original equation.
   This contradicts our assumption.

Thus the [callback preserves safety](AdvAvoid.lean#L140). No closed z
can use it to obtain n. The restriction to terms in step 3 matters.
An arbitrary function on sets need not have a word representation.

## An alternative with a sharp prefix bound

**[Matching is undecidable](AdvNumeralMachine.lean#L221) for each
fixed Church numeral at least four**, even with one order-nine unknown
occurring exactly once before and after normalization. The inputs are
pure and use one ground atom. At four the entire right side is
`λf x. f (f (f (f x)))`. The construction below is independent of
the [fifth-order transfer](../scans/README.md).

### The transformation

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
returns `f (f x)` both times. Now form the [typed equation](AdvNumeral.lean#L243)

```text
λf x. z (λy. f (f (B(p[y]) f x)))  =  λf x. f (f (f (f x))).
```

In the syntax we bind the argument of B once. If `y : T` then
`z : (T → o) → o`. For a solution `t` of the original equation,
[choose](AdvNumeral.lean#L280) `z = λk. k t`.

### Why a nested call cannot supply the missing steps

The [general lemma](AdvNumeral.lean#L295) uses a target `n ≥ 2`,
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
and [erasure](AdvNumeral.lean#L208) give a closed witness for the
original equation.

### The exact limit of this construction

Try a prefix of just one for the target two. Take `y : o → o` and
`p[y] = λf x. y (f x)`. No closed `y` can turn this into two. A nested
candidate can cheat in the new equation with target three.

```text
z = λk. k (λ_. k (λa. a))
```

The inner call uses the identity and returns two including its prefix.
The outer argument copies that result, and the outer prefix adds one.
[Every positive prefix shorter than n](AdvNumeral.lean#L358) fails by
the same example with `n-r` steps in place of one. A [different example](AdvNumeral.lean#L373)
covers no prefix. Thus [the exact condition](AdvNumeral.lean#L396) for
this transformation to work on **all** tests is `n ≤ r`. This says
nothing about the minimum numeral for other transformations.

### From queues to the fixed target

Use the [order-seven queue test](direct.md) as `p[y]`. Its target
is always two. For any fixed target `N ≥ 4`, choose `r = N-2`. The
[general transformation](AdvNumeral.lean#L295) applies since `r ≥ 2`.

* The [restrictions](AdvNumeralMachine.lean#L67) cover every subterm,
  the absence of constants and both counts of the unique unknown.
  The [count proof](AdvNumeralMachine.lean#L51) uses the fact that the
  argument has only the two target binders in scope.
* The [queue reduction](AdvNumeralMachine.lean#L87) covers arbitrary
  well-typed substitutions. Every positive instance also has a
  [pure witness](AdvNumeralMachine.lean#L92) within the same order bound.
* The [printer](AdvNumeralMachine.lean#L172) produces the full typed
  instance. Lean checks the [diagonal](AdvNumeralMachine.lean#L215),
  the [pure](AdvNumeralMachine.lean#L225) and [open](AdvNumeralMachine.lean#L229)
  variants and the [absence of a recognizer for negative instances](AdvNumeralMachine.lean#L237).

The earlier [observer transformation](marker.md) works for an arbitrary
right side and parameter context. This numerical argument uses the two
binders of a Church numeral. Its prefix condition applies only to B. The first argument above
uses H and needs no prefix.

From the repository root, run

```sh
python3 -B research/undecidability/check.py --numeral
```

This builds 53 modules, audits 1,276 local theorems and runs fresh
kernel replay. The [independent export check](README.md#independent-export-check)
accepts the same flag.
