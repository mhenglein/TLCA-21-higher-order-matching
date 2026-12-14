# Moving a choice past local binders

[Reduction](../formal/ChoiceFamily.lean) · [Two-callback obstruction](../formal/ChoiceGates.lean) · [Reentry](../formal/ChoiceLimit.lean)

## Count the output heads together

A test of a value of type A is an open term with a distinguished
input of type A. Other free names are rigid. Read its long normal
code at a given level. The input can occur under binders or inside
the arguments of another call to the same input. A list of tests
compares two values by equality of all their codes. Its cost at a
value is the sum of the head counts of those codes. Lambdas cost
zero, a head together with its spine costs one plus the costs of
its arguments.

[Choice.focus](../formal/ChoiceMaps.lean) normalizes each test with
the input left free. Descend through leading lambdas, giving their
variables fresh levels. At a rigid head descend into its arguments.
Stop on reaching the input as head. Keep the **whole call** there,
including reentry in its arguments. The resulting list has three
properties.

1. Two values pass exactly the same comparison as before, including
   under simultaneous replacement of the input everywhere.
2. Every remaining test is at ground type. If the input always returns
   a fixed ground value, the test just reads it at its own level.
   Call these tests *open* here. An open test [preserves any predicate](../formal/ChoiceStatic.lean)
   true of all results of the input on arbitrary arguments.
3. The cost cannot increase. If a ground test was not open, its
   rigid head saves at least one. Each residual test costs at least one.

The formal rows allow arbitrary reflected names, represented by
functions from levels to codes. The statements include ordinary
open terms and remain valid on that larger domain. One can also
[substitute a new test expression](../formal/ChoiceSplit.lean) at
every use of the input and focus again.

## One position with many children

A trial has an open test on A, a ground template at the result atom
of A and one expression per child taking a common input type B to A.
These expressions can supply static outer arguments to a child.
They may differ between trials. The children themselves are terms of
type B shared across all trials.

Apply the template pointwise. For each tuple of local arguments of A,
compute all the child results on that tuple and put those **ground**
values into the template. The template can use a hole many times,
under binders, or omit it. It can use rigid names at any type.
It has no separate access to the tuple of local arguments.
[Choice.build](../formal/ChoiceBuild.lean) and
[Pattern.comp](../formal/ChoiceAssemble.lean) construct the pointwise
action by ordinary typed terms. [Case.job](../formal/ChoiceApply.lean)
does this with the siblings fixed, in preparation for varying one child.

Fix a filling and a child i. Consider omitting the template and
using that child alone, still with the expression of each trial
supplying its arguments. If any trial changes, the [child theorem](../formal/ChoiceFamily.lean)
gives a list of open tests on B with **strictly smaller total cost**.
For every replacement of child i, agreement on the new list is
equivalent to agreement of the original outputs with that child
replaced and the other children unchanged.

For the proof, [a ground template](../formal/ChoiceTemplate.lean)
either selects one fixed hole for every filling or has fixed
outer head at each level. This follows by normalizing with the
holes left free. At a trial where child i alone fails there are
only two possibilities.

* A different hole is selected. This trial ignores i and can be
  removed when testing changes to i.
* The template supplies a rigid head. Every application of the
  compound value then has the same head at the test level.
  An open test preserves this property. The test of i cannot
  be open since giving a constant answer cannot change that head.
  Focusing saves at least one unit.

The other trials cost no more than before. This argument needs
only one trial of either kind, with all the trials still imposed
on the new answer.

[Choice.shrink](../formal/ChoiceFamily.lean) is the simultaneous
form. Assume every cheaper list on B has a small representative
whenever we are given a filling. This assumption covers arbitrary
rigid names and levels as above. Smallness can be any chosen
predicate on closed terms. Either one **original** child gives the
whole answer without the template, or we can make all children
small together. [Process the children one after another](../formal/ChoiceList.lean)
and recompute the tests after each change. The original cost does
not change because the exact outputs are preserved. Each unprocessed
child still has its original value. We can skip repetitions.

This is a step for an induction on total target heads. It supplies
no bound on the cost of constructing the template itself, the type
B at a deep cut, or the other cases in the induction. A cheaper
list can have more rows. This result uses tests formed from typed
terms. It does not recover a term for arbitrary semantic columns.

## Why separate head tests on locals do not suffice

Put D = o → o and I = λx.x. Supply

```text
z  = λb.b I (λx.b F I)
y₁ = λk.k I
y₂ = λk.k (λx.k I)
```

where F is a unary constructor. At the innermost position the two
tests are `z (λr h.yⱼ (λq.p r h q))`. On constant inputs each
returns the constant. With p using any one of r, h, q on the same
fixed value, each also returns that value.

Nevertheless these expressions yield different pairs of results.

```text
z (λr h.yⱼ (λq.r (q (h a))))        F a, F (F a)
z (λr h.r (yⱼ (λq.q (h a))))        F a, F a
```

Reentry through h changes r from I to F. A template inspecting r
directly has access to a varying local argument. The preceding
proof does not allow that. [Lean checks](../formal/ChoiceLimit.lean)
all the displayed tests, including universal quantification over
the fixed value.

## Two callbacks cannot always be replaced by independent choices

Write K = D → o. Use one unknown U of type
`(K → K → o) → K → K → o` and the two positive tests

```text
U Y k₁ l = f (g x)
U Z k₂ l = g x

Y  = λk l.k (λz.l (λv.z))
Z  = λk l.k (λz.l (λv.k I))
k₁ = λq.f (q x)
k₂ = λq.q (q x)
l  = λr.g (r d).
```

Here f, g and x are inaccessible rigid names, as when opening
binders on a target. The ground d is a spare. The term
`λy k l.y k l` [passes both tests](../formal/ChoicePair.lean).

An independent choice, called a gate here, can use the three inputs
as often as it likes, at any depth, with any rigid constants.
On the first trial we require only the following single test.
Choose a direct ground input position of the gate at its result
atom. Put a fresh marker there and constant darkness everywhere
else. Ask for that marker. The marker is a special variable code
read at level zero. [Choice.from_test](../formal/ChoiceSingle.lean)
proves that the gate then acts on the first trial as projection
to this position on **all** inputs. [Choice.gate](../formal/ChoiceMarkers.lean)
proves exactly the same projection on the second trial.

Here is the comparison behind that conclusion. At ground type
compare left and right via `P(s) → Q(t)`, lifted through arrows.
P recognizes the marker. Q can be arbitrary. All rigid constants
preserve this implication, because no left constant head supplies
the marker. The left k₁ and l always print applications, so they
also preserve it. For Y and Z take related pairs k,k′ and l,l′.
Write h(z) = l(λv.z). If Q holds of `l′ (λv.k′ I)` then h is
related to the constant function returning that value, as needed.
Otherwise h is related to I. Indeed if P(z) fails then
`λv.z` relates to `λv.k′ I`, so P(h(z)) fails. Applying the
relation on k,k′ to h and I now gives Q(k′ I) whenever P(k h)
holds. Then `λv.z` relates to `λv.k′ I` for every z and the
original comparison follows. [Choice.duo](../formal/ChoiceSignals.lean)
uses no restriction to definable values at this step.

Allow an arbitrary finite list of such gates of arbitrary types.
A postprocessor can use the list, both callbacks and any constants
in any typed term. Replacing each gate by its projection gives a
single term P over just k,l with the same observed answers.
[Choice.double](../formal/ChoiceForce.lean) shows this is impossible.
In long form, to print f on trial one, P must begin with k.
To print g next, it must call l. To print x it must return the
ground variable bound in the argument of k. The other ground
binder supplies d. This forces the body of Y. With k₂ the result
is `g (g x)`, so it fails. The conclusion is [Choice.separation](../formal/ChoiceGates.lean).

This rules out a restriction on access to the first parameter.
Arbitrary summaries of that parameter are outside the theorem.
The unrestricted pair is solvable. It forces one interaction that
these gates cannot provide. It gives no growing lower bound on
the number of such interactions.

Run `python3 -B research/choices_check.py` for an independent finite
check of the comparison on 491,520 assignments of paired callbacks
and ground predicates on two points. The script also evaluates the
two required results and the forced third one.

**Open.** Can a bounded number of interactions exposing local
function arguments suffice before another template or strict
decrease becomes available? We need this uniformly for a shared
answer. The reduction above applies only once the indicated
decomposition has been obtained.
