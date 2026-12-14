# Can the queue proof return its result directly?

[Issue #4](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/4)
asks whether the independent proof can use an unknown of order seven.
This is a partial result. The [order-eight proof](README.md) remains
the complete argument.

## The change under test

Suppose a callback gets a fresh number `y` and can also see an older
number `z`. It can return `z` while ignoring `y`. At `z = y = 2` this
looks just like the identity. Test it a second time at `y = 1` and
multiply its first answer by the square of that second answer.
The identity still gives 2. The captured 2 now gives 8.

The existing construction passes an answer of type `A = C → C`
through a continuation `(A → r) → r`. Here `C = (o → o) → o → o`
is the Church type. With a register `T = C → … → C → C`, try

```text
H = T → A
S = T → T → (T → T → A) → A
Y = T → H → S → S → S → A
```

This drops the second atom and reduces the order of the unknown by
one. It also lets a substitution put an operation inside a register
or a register inside an operation. The preceding example is why we
cannot assume these terms respect the intended input boundaries.

## What Lean checks

* [Support](AdvDirectPolynomial.lean#L72). In any positive polynomial,
  an evaluation to 1 forces every relevant input to equal 1. This
  holds with arbitrary constants and any number of variables. It
  does not require the polynomial to be a power of one variable.
* [Removing captured parameters](AdvDirectPolynomial.lean#L123).
  Cap positive values at 3. Suppose the actual output agrees with
  a polynomial whenever the actual output is 1 or 2. If
  `F(z,1)² F(z,y)` is small, both calls are small, so the polynomial
  at `(z,1)` returns 1. Replacing every component of `z` by 1 leaves
  its answer at `y` unchanged. Large actual outputs need no prediction.
* [Recipes](AdvDirectPolynomial.lean#L247). This argument works through
  nested register selection and calls to a child. One circuit across
  rows is required in addition to a polynomial for each row. After
  replacing captured parameters by 1, the existing [stop and step
  gates](AdvDirectPolynomial.lean#L279) apply.
* [Arbitrary terms](AdvDirectWorld.lean#L168). The logical relation
  handles lambda abstraction by allowing more registers, positive
  numbers and tape coordinates. It retains both the exact capped
  answer and the circuit predicting small answers. A [single genuine
  positive sample](AdvDirectWorld.lean#L332) rules out all failure
  cases uniformly in the enlarged family. Pointwise definability is
  required for the [fresh endpoint argument](AdvProbeIterator.lean#L130).

## What remains

Verify the supplied operations in this relation, including a child
that can mention older registers. Then show both directions for closed
syntax, check the numerical target and print the whole equation from a
machine code. These obligations remain separate from the arithmetic
lemma above. Run `python3 -B research/undecidability/check.py` to check
the current results together with the earlier proof.
