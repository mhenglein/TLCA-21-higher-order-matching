# Can we replace the register by ordinary numbers?

Suppose a register should pass its input through in one state and
return Church one in the other. Test it on Church one and Church two.
Here are the four required outputs.

| State | Input 1 | Input 2 |
| --- | --- | --- |
| Off | 1 | 1 |
| On | 1 | 2 |

**No finite tuple of positive Church numerals can encode those two
states for a typed decoder.** For example, coding off by one and on
by two fails even if the decoder can copy the code, use higher-order
auxiliary functions and use arbitrary rigid constants. All it takes
to rule this out is the difference in the two rows. One is constant
and one changes.

Lean proves [the tuple statement](AdvFactor.lean#L588) for arbitrary
positive codes. Zero matters. Given a code `b` equal to zero or one,
[`λb n f x. b (λ_. n f x) (f x)`](AdvFactor.lean#L606) does implement
the table. At zero the result is `f x`, and at one it is `n f x`.

## The exact bound for the queue registers

**The guarded register test needs an interface of order at least
four. One value at order four suffices.** This includes every
positive register size in the queue compiler.

Fix two [register terms](AdvCode.lean#L138) whose masks disagree
at slot `j`. For example, `high` enables every slot and `low` disables
every slot. Set all arguments to one except `j`, and try one and two
there. Lean checks [the actual outputs](AdvFactorMask.lean#L248) of
the terms. They give the table above, up to exchanging the rows.

Can we first turn a register into a tuple of lower-order values and
then recover just these four answers? The same encoder and decoder
must work on both rows. Both can depend on the chosen pair and slot.
Only the decoder receives the varying input. [Realizes](AdvFactorMask.lean#L308)
makes these quantifiers explicit. [The exact bound](AdvFactorMask.lean#L314)
says such a tuple with all types of order at most `r` exists exactly
when `4 ≤ r`. At order four, [store the function](AdvFactorMask.lean#L297)
from the remaining input to the answer.

The lower bound uses two different views of the same register.

* The numerical test above can tell the masks apart.
* In the monotone Boolean interpretation below, [all guarded masks
  agree](AdvFactorMask.lean#L207). At a given ground point a guard
  either erases the difference or [forces each of its arguments](AdvFactorMask.lean#L42)
  to act as the identity there. Then selecting any subset gives the
  [same result](AdvFactorMask.lean#L93).

The theorem rules out a local replacement of the existing registers.
A redesigned protocol could expose different data to the encoder,
or choose different terms for the two rows. [The selector theorem](selector.md)
checks when such new codes can hide the bit from the candidate.

## A stronger test for a proposed encoding

Interpret every ground type as the two-element chain, every rigid
constant as the top value at its type, and compare functions on
monotone arguments. Lean spells out the relation at each type in
`Below` and uses both directions in `Same`. It never assumes that
arbitrary set functions are monotone.

The [factorization theorem](AdvFactor.lean#L546) applies to any two
closed terms of the same type that agree in this interpretation.

1. Use a fixed family of typed terms to turn the source into a tuple.
   Each output type has order at most three, with atoms at order one.
   The family may use the source any number of times.
2. Give that tuple and an independent Church numeral to any fixed
   decoder returning a Church-typed term. The input numeral is
   unavailable to the encoder.
3. Change the numeral from one to two. The counter observation stays
   equal on the two trials for one source **if and only if** it stays
   equal for the other source.

The counter returns `some k` exactly on terms convertible to Church
`k`, by [recognition](AdvCounter.lean#L121). All other outputs give
`none`. The theorem allows the two sources to yield different numbers.
It constrains whether the number changes. It makes no claim about
arbitrary changes of the protocol or about decidability at any order.

## Why it works

At ground type we track a single input coordinate and a nonnegative
offset, or failure. Track the same coordinate in the two runs. The
offsets can differ. We ask only whether each starts positive and
whether it grows from the first trial to the second. These two answers
must agree between the runs. Addition combines the flags by disjunction.
Applying the varying [probe](AdvFactor.lean#L137) twice on the second
trial makes growth depend on positivity. A fresh coordinate handles
unary arguments that discard their input.

For each flag, mark an arbitrary set of coordinates. A ground term
reports true if its coordinate is marked or its flag holds. Failure
reports true. Using all markings and a separate test for the coordinate
recovers exactly the original relation. The [first-order lemma](AdvFactor.lean#L427)
uses one fresh coordinate per argument. Substitution then gives a
common monotone Boolean response at every arity. An [order-three
function](AdvFactor.lean#L446) only receives such first-order arguments.
This is the step that uses the bound on the interface.

Every monotone endomap of two elements is the identity or a constant.
All its positive powers agree. Hence [all positive numerals](AdvFactor.lean#L575)
have the same Boolean interpretation. The [decoder theorem](AdvFactor.lean#L509)
now gives the first example even for codes chosen by hand.

## Check

From the repository root, run

```sh
python3 -B research/undecidability/check.py --factor
```

This checks the general test in eight modules. To include the actual
guarded registers, run

```sh
python3 -B research/undecidability/check.py --register
```

The second check covers 17 modules and 334 local theorems. Both use
fresh kernel replay. Neither is needed to check the [order-seven
undecidability proof](direct.md).
