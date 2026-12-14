# A width bound for calls supplying unary functions

[Lean theorem](../formal/ProfileSolve.lean) · [Examples](../formal/ProfileExamples.lean) · [Problem conventions](problem.md)

[The later proof](relay.md) removes the height condition by retaining more calls.

## Decision

Let o be any atom. Write

```text
D        = o → o
K(0)     = o
K(k+1)   = D → K(k)
Relay(k) = K(k) → o.
```

The [executable guard](../formal/ProfileSolve.lean) checks each direct
parameter of every unknown. A type of order at most three passes.
A relay also passes if each **application** in the target normal form
at its result atom has tree height at most two. Leaves have height
one and each syntax node adds one to the maximum child height.
The traversal starts at the result atom, keeps the atom on entering
a lambda or an application prefix, and uses the argument type's
result atom on entering an argument. Thus `F a` passes. Multiple
outputs can be packed under a larger constructor of another atom.
Each relay can have its own atom and any number of unary slots.
There is no condition on the left term or the types of its rigid heads.

For every input passing this test, `Profile.auto` proves

```text
Profile.solve P (fun _ => 0) = true ↔ Solvable P.
```

The [more general theorem](../formal/ProfileBound.lean) uses a supplied
atom ranking r. Each direct parameter can instead satisfy
`Visibility.allowed (countFunctions r) false`. The earlier
[function ranking](../formal/Fourth.lean) applies at all other
ordinary heads. A computable sufficient width for both statements is

```text
(H + Q + 1) · M
H = number of heads in the target normal form
Q = maximum over unknown types A of
    (number of raw queries at A) · (maximum head count in the frame)
M = maximum over the input palette of
    (number of function parameters + rank of the result atom).
```

Empty maxima are zero. The [query list](../formal/CallCount.lean)
uses the target frame. It lists every tuple of values of the
argument types in the full finite model and every readback slot.
This bound is very large. The computed width requires no test for
definability. The actual width program is [Live.solve](../formal/Whole.lean).
Its completeness under the guard comes from a bound on the number
of nested function binders.

## Why the same deletion can serve many calls

Consider a particular closed answer in long form. Number the calls of
its leading relay parameters by the number of argument edges from the
body root. A mask retains a set of numbers. At every unretained call
to y of type Relay(k), use the following replacement.

```text
y W   ↦   W I … I             I = λx.x
```

It need not be safe to do this at every call. To see what must remain,
temporarily give y a value with all its own rigid symbols and probe
variables erased. A blank at ground type prints nothing, and a blank
at arrow type ignores its input and returns a blank. The callback W
may still print rigid heads and y may call it repeatedly.

A **generated** value starts with a reflected symbol or blank, or
results from evaluating an ordinary term on generated inputs with
such symbols. [ProfileBasis](../formal/ProfileBasis.lean) allows even a
fixed optional code as a symbol. At an atom, success means printing
the selected code at the selected slot. Track a family of outputs
indexed by masks. For each success in the original run require a
list of at most as many numbers as heads in that code. Every mask
retaining the list must reproduce the success. At arrows require this
property after applying to every family of generated arguments that
has the property.

[ProfileSupport](../formal/ProfileSupport.lean) proves the rule for
application and quotation. An application concatenates supports. A
lambda tests its body with one fixed probe and uses the same support.
A fixed generated value has the property. Switching all originating
symbols in a generated input to blank at a single number has it too.
Each visible original symbol can pay for that number, even under
reentry. [ProfileMask](../formal/ProfileMask.lean) gives the erased
companion and its preservation of every ground predicate containing
blank, lifted to arrows.

## The uniform replacement lemma

Put z = W I … I. [Profile.relay](../formal/ProfileSingle.lean)
proves that every success of the erased y on W at height at most two
is also a success of z. W can be any generated value. Here is the
reason for the height restriction.

* If z prints a leaf at some slot, it is the clipping of that one
  symbol at all slots. Use the invariant consisting of this value and
  blank. Compare identities with the unary inputs preserving the
  invariant. A rigid application cannot generate the leaf. Therefore
  W returns an invariant value on those inputs, so erased y does too.
* Otherwise let z miss a particular code c at a slot, with height at
  most two. Use the invariant of missing c there and printing no
  leaves anywhere. Compare W on invariant-preserving unary inputs
  with W on identities. Require all leaf successes to transfer, and
  any success at c to transfer or give a leaf on the right. A unary
  input g sends blank into the invariant. If g x prints c, comparing
  x with blank forces x to print c there or some leaf. The reason is
  that all proper parts of c are leaves. A leaf printed by g x
  requires that same leaf on x. This proves the comparisons for
  the inputs and hence the invariant for the result of W. Applying
  erased y preserves it.

[ProfileOrder](../formal/ProfileOrder.lean) and
[ProfileCopies](../formal/ProfileCopies.lean) give these comparisons.
A lambda code is also harmless as a ground token since a ground
application cannot build it. No bound on the size of the supplied y
or on the number of copies of W occurs in this argument.

Consequently we can replace the erased companion by the identity
call in every changed run, keeping the same support. This works even
when W itself depends on the mask. [One support per query](../formal/ProfileModes.lean)
suffices. [Concatenate them](../formal/ProfileSelect.lean) for all
successful generated queries in the finite list. The length is at
most Q. The list depends on the original answer. Its size bound uses
only the input. Comparison on identical generated inputs lifts to
comparison on related generated inputs. Applying this relation to
the actual left term preserves the target, including when one unknown
appears inside an argument to another or is shared among equations.

## Paying for retained calls

First use the [rigid cut](../formal/Layer.lean) shared across the
tuple of long solutions. This spends at most H rigid layers. For
each component now use its one mask from the previous step. A
retained relay spends one of the Q labels when descending into
its argument. The same label can occur on several branches, but
the argument depth strictly increases along that descent.

At a deleted relay the entire block of k unary binders contracts.
[Substituting identities](../formal/ProfileCompress.lean) creates
only redexes that contract to the existing ground argument, without
copying. [The cost proof](../formal/ProfileHead.lean) saves exactly
the needed allowance of k even in the presence of other ranks.
Each retained call or rigid layer can use at most M, with one more
M at the root. [Profile.afford](../formal/ProfileBound.lean)
assembles one closed long answer tuple inside the permitted alphabet.

## Checks and boundary

* The positive and negative [constructor examples](../formal/Constructor.lean)
  at a bound variable both get verdicts. They also have earlier
  [individual solutions by a different test](../formal/ProjectExamples.lean).
  The strict inclusion here is relative to `Cellular.answer?`.
* A [two-atom instance](../formal/ProfileExamples.lean) shares an
  order-five unknown across two calls, has overall target height
  greater than two and admits no ordinary function ranking.
* The same file proves `no_default`. At the target `F (F a)` the
  two erased arguments `λk.k I` and `λk.k (λx.k I)`, applied to
  `λq.F (q a)`, require `F a` and `F (F a)` at the same slot.
  No one value dominates every erased input. One would have to
  allow further retained calls or change the argument.

The guard checks reduce by computation. The verdicts use correctness
and independent solvability proofs. We did not execute the full
width search on these examples. No bound for the relaxed row search
follows from the cost proof.

The [earlier argument on paper](neutral.md) covers arbitrary target
heights with one unary slot and lower-order other parameters.
The checked criterion here permits many slots and a larger class
of other parameters. General termination remains **open**.
