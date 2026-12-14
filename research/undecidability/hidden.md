# Arbitrary Boolean tests inside one class of leaf observations

**Two fixed, pure inputs suffice.** No context can tell the inputs
apart by asking for a ground variable or constant, even after opening
leading lambdas. At the single target `F a`, a term using n such inputs
can accept *any* subset of the n-bit strings. The same is true with
the pure target `λf x. f x`. All types here use one atom.

This is a result about what the terms can test. The term varies with
the truth table. It does not follow that a matching equation can force
an unknown to implement a particular verifier.

## One small example

Use D = o → o, C = D → D and the two pure controls at C → C

```text
I p f x = p f x
N p f x = p (λ_. f (p id x)) x.
```

Take p to be Church one or two. One applies f once to x. Two applies
it twice. N turns either numeral into one.

| Does c p F a give F a? | one | two |
| --- | --- | --- |
| I | yes | no |
| N | yes | yes |

Changing one coordinate of a successful pair to the value from a
second successful pair can lose the only application. Both coordinates
range over pure closed terms. The production of F is outside the inputs.

Why do leaf tests miss the change? Apply the
[reconstruction](README.md#can-more-tests-repair-the-transfer) to the
unary slot f of the body `p f x`. This gives exactly N. Hence I and
N agree on all cellular bit observations, even if p is an arbitrary
realizable argument. Apply the same reconstruction to `f (f x)` to
get `f x`. This proves the same fact about two and one. The argument
covers arbitrary contexts, including repeated occurrences under binders.
See [Trim.leaves and Trim.table](AdvProduct.lean#L78).

This strengthens the example with the mixed supplies (F,I) and (I,F)
in [first visits](../trace-cuts.md#three-limits). It is consistent with
the [paired numeral theorem](../meet.md#example-with-unbounded-sensitivity).
The controls on the other axis need not be paired.

## From the example to all finite tables

Use two inputs at the same fixed type B = C → C → C, of order four
when the ground atom has order one. Define

```text
True  p q f =   p   (N q f)
False p q f = N p   (q f).
```

Since I and N are interchangeable in every leaf test, so are True and
False. This holds independently at each occurrence supplied from a
list of n inputs. Arbitrary other parameters can be held fixed.

On p and q drawn from one and two, True returns p and False returns q.
These are exact βη equalities at C. For example `False two one` gives
one. To compile a predicate, take a binary decision tree. Label success
leaves one and failure leaves two. At an internal node, apply the input
for that position to the two compiled children. Induction gives one
exactly on success, otherwise two. Opening the result on F and a yields
`F a` or `F (F a)`. No lookup bound on n enters the types of the two
inputs or the target. The compiled tree can be exponential.

[Hidden.leaves](AdvHidden.lean#L63) proves contextual agreement for any
number of inputs. The same file proves the selector law, compilation
and both target statements in `pick`, `computes`, `pure` and `realizes`.

## Parity defeats three possible simplifications

Apply the compiler to even parity. [Parity](AdvHidden.lean#L431)
checks all three consequences for these particular success sets.

* **Proper subsets of coordinates.** A necessary condition that ignores
  one coordinate holds everywhere. Any failing assignment can become
  successful by changing just that coordinate. Even an arbitrary
  conjunction of such necessary conditions cannot recover parity.
* **Unions of independent choices.** A box allows changing any one
  coordinate of a member to that coordinate of another member. A box
  of successes is a singleton if nonempty. At length n+1, any exact
  cover by boxes needs at least 2ⁿ boxes. The proof injects all n-bit
  strings into the index set by prefixing a parity bit.
* **Redirecting variables.** At odd length, suppose a redirection
  preserves every success and omits some position j. Set just j to
  False and all other inputs to True. Even parity holds before the
  change. After redirection all inputs are True, so the test fails.
  This covers simultaneous redirections.

The arity grows. There is no claim here about a bound allowed to depend
on the whole input, about arbitrary replacements by programs, or about
a single negative instance surviving all finite tests.

Run `python3 -B research/undecidability/check.py` from the repository root
to replay this result together with the [first checkpoint](README.md).
