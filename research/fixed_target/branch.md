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
unchanged. This gives an [order-six unknown](FixedBranch.lean#L24)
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

The two inequalities [force exactly one](FixedBranch.lean#L198).
The [positive witness](FixedBranchChain.lean#L125) passes the stronger
depth test because the unmodified state reaches the three identities.

## From the state comparison to an equation

For every binary Post correspondence problem (PCP), Lean now
[constructs a matching equation with target J](FixedBranchMatch.lean#L20).
The [typed reduction](FixedBranchMatch.lean#L79) proves the two problems
have the same answer. There is just [one order-six unknown](FixedBranchMatch.lean#L47).
Both sides are pure over one atom. If there is a solution, there is
a [pure witness](FixedBranchMatch.lean#L59). The converse permits extra
atoms and rigid symbols in a proposed solution.

Use the [product for J](child.md) to require each row to return
`g I` in the temporary variables b and g. In every row, supply the
unknown with `λ_. g I` and b before using it at the unary state type.
These extra parameters are the same in all rows. They do not raise
its order.

First reuse the entire list of original factors from the
[fixed identity reduction](README.md). Apply each to the projection
of the same unknown, then to the constant success function and b.
This loses the number of successors. For a row where c occurs only
in the literal `c a`, it [loses nothing needed](FixedBranchLink.lean#L31).
The zero row needs a separate test.

Add thirteen tests. In the following list, a bracketed test applies
g to the indicated unary function. The ordinary root and allocator
are as in the named original query, except at the marker.

* **Zero.** In Shape, bracket the entire call with its reader returning
  the bracket's argument.
* **Scrub.** The reader brackets the composition of all four words.
* **Return, three choices.** The reader brackets `λx. k x x x`.
* **Wrap, three choices.** The reader brackets the O word.
* **Payment.** The reader uses the bracketed O word inside the
  first branch. A call that re-enters a site uses the second branch.
* **Marker and three depth tests.** Use the comparison above.

The [case split over the old rows](FixedBranchTests.lean#L175)
shows that these tests cover every remaining obligation. All the
queries for the constraints lie in the literal fragment.

For the converse, interpret b by zero and g by `λf. 1 + f(0)`.
The shared arguments of the unknown are now the constant one
function and zero. Interpret any extra rigid symbols by the same
[collapse](../scans/ScanCollapse.lean) in every test. This gives
[one recovered term](FixedBranchLink.lean#L97), hence one old
candidate on all rows. Apply Tsukada's implication from a solution
of his system to a PCP solution.

For the other direction, use the lifted witness of a satisfying
two-order structure. Give b value zero. Give g value one on a
function f if f sends 2 to 2, and zero otherwise. This is precisely
the [three-color test](FixedBranchLink.lean#L66) for the identity
child. The [positive calculation](FixedBranchForward.lean#L94)
uses the fact that the O word in Payment returns its argument on a
re-entry. Checking only that it returns zero on zero would be too
weak. Each original factor is Church one, so also passes at the
constant success function.

## From syntax to a machine result

The [projection printer](FixedBranchProjection.lean#L88) visits
the label positions in reverse. It carries the type of the remaining
arguments and their program. At position j the ground placeholder
is two binders deeper for each earlier allocator. The program
therefore adds 2j to its starting index before printing that step.

The [complete printer](FixedBranchPrint.lean#L222) handles all
thirteen extra tests, reuses the original factor list and packs
the result. It prints the binary syntax of the actual matching
problem. The [hardness theorem for J](FixedAll.lean#L16) thus
includes a computable reduction. Together with the [transfer](child.md)
it gives the [classification at every order](functional.md).
