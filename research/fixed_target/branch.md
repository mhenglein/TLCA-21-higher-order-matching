# Testing exact depth with a closed child

Suppose a test ought to return `c a`. Replacing each c by a function
that always succeeds loses information. Both `c a` and `c (c a)`
then pass. We can use this weak test to get a lower bound. We need
a separate upper bound.

This note concerns the fixed target [J](child.md). It uses Takeshi
Tsukada's [fifth-order reduction](https://hexagonmath.org/pdf/2612.02069v1)
and his [Lean formalization](https://github.com/agent-tsukada/hom-lean).
The [closed-children investigation](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/8d365e98958b74a19e72a31e0de7ae7885a2bed7)
introduced the unary branches and the idea of checking a state at
depth one. Here we use a different proof of the converse. It reuses
the original extraction theorem at its original type.

## Project to the old type

Write S for `o → o`. A state in the original reduction takes three
ground arguments and returns one ground result. In the new unknown X
it takes three unary arguments of type S. The four word slots are
unchanged. This gives an [order-six unknown](FixedBranch.lean#L22)
for any nonempty alphabet.

Form [one old candidate Y](FixedBranch.lean#L51) from any X.
Use b for the ground zero. Define

```text
K x       = λu. x
send d    = λp q r. d (p b) (q b) (r b)
take k    = λx y z. k (K x) (K y) (K z).
```

The old root is sent to X. The reader decodes its input with take.
Each allocator decodes its input and encodes every state supplied
to its callback. In particular the new state after ordinary forwarding
is `send (take k)`. The original identity `take (send d) = d` holds,
but the reverse identity can fail.

On the [lifted positive witness](FixedBranchChain.lean#L148) this gives
exactly the old answer for every query. Each call of the callback passes
an encoded state, even if the allocator calls it repeatedly.

## Compare two tests

For each of the three choices i, the old HM test has root
`λx₀ x₁ x₂. c xᵢ`. The allocators forward the state with zero slots.
The reader calls the state on three zeros. Interpret a as zero and c
as successor. We want the answer to be one.

* **Lower bound.** Run Y with a root that always returns one. This
  root lies below every HM root. The [marker test](FixedBranch.lean#L176)
  therefore gives a lower bound of one whenever it succeeds.
* **Upper bound.** Run X directly with a root `λp₀ p₁ p₂. g pᵢ`.
  Forward each state unchanged. The reader uses three identities.
  Interpret g as `λf. 1 + f(0)`. The required answer `g I` has
  value one. The old HM answer is
  [at most this value](FixedBranch.lean#L146).

For the upper bound, compare ground values by ≤. Compare two functions
when they take related arguments to related results. Closed terms
respect the comparison by induction on syntax. In particular a related
pair k and k' remains related if we [replace only the left member](FixedBranch.lean#L129)
by `send (take k)`. On each related pair of branches p and p', this
amounts to comparing the constant function returning p(0) with p'.
It works because every possible input to p' is at least zero. The same
comparison relates the three constant zeros to the three identities
at the reader. This handles allocation under lambdas without an
assumption that a proposed solution already has the intended shape.

The two inequalities [force exactly one](FixedBranch.lean#L197).
The [positive witness](FixedBranchChain.lean#L125) passes the stronger
depth test because the unmodified state reaches the three identities.

These are Lean results for the state tests. An end-to-end reduction
also needs the other rows, the printed matching equation and the
machine theorem. See [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).
