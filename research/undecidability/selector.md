# When can a register hide a bit?

A register accepts a Church numeral. Suppose its answers are as follows.

| Hidden bit | Input one | Input two |
| --- | --- | --- |
| Off | One | One |
| On | One | Two |

A candidate would like to use the bit to choose between two arbitrary
ground values. Can the register support the two numerical tests without
letting the candidate make that choice?

**Order four is necessary and sufficient.** At orders one through three,
any such test gives the candidate a typed selector. This holds even if
the two codes were designed separately. At order four a single guarded
register supports the table and hides the bit. [Lean checks the exact
threshold](AdvSelector.lean#L382).

## Statement (C216)

Let `C = (o → o) → o → o`. A code is a tuple of closed terms without
constants. Fix a common finite list of interface types over one atom
`o`, each of order at most three. Atoms have order one. The terms may
use arbitrary auxiliary types internally.

Choose any family of codes and any assignment of one bit to each member.
The family can be infinite. [The following are equivalent](AdvSelector.lean#L327).

1. A single typed decoder has the code and one extra input of type `C`.
   It returns a term of type `C`. The observed answer changes between
   Church one and Church two exactly on members assigned true.
2. A single term of type `o → o → o`, with only the code as input,
   converts to `λx y. x` on every true member and `λx y. y` on every
   false member. It has no constants, introduces only ground binders and
   [uses order at most three throughout](AdvSelector.lean#L123).

Observation returns the exact numeral when one exists, or a single
failure value otherwise, by [recognition](AdvCounter.lean#L121). The
decoder can use arbitrary constants and auxiliary types. We only ask
whether the two observations differ. For example, a switch between
two different constant answers across codes need not reveal a bit.

## Why a single selector exists

1. Use the [two-trial argument](factor.md#why-it-works). At ground type
   a test either fails or follows one coordinate with an offset. For one
   fixed flag and one marking of the coordinates, it reports a Boolean.
2. At order two all arguments are ground. Give each a fresh coordinate.
   Across every assignment of Boolean marks to those arguments, the
   response is a constant or [one fixed projection](AdvSelector.lean#L23).
   The endpoint is fixed before the marks are chosen. A positive flag
   can force true. The two outer variables provide the constants.
3. An order-three code receives only arguments of order at most two.
   Thus a typed candidate can [supply every argument](AdvSelector.lean#L90)
   used by this test. If two codes agree on all such binary choices,
   [every decoder agrees on whether its answer changes](AdvSelector.lean#L134).
4. There are finitely many Boolean observations of the fixed tuple
   types. Build a [decision tree](AdvSelector.lean#L290) by splitting on
   those represented by an actual term. Skip any observation without a
   term. At a leaf all remaining codes have the same bit, so a constant
   choice works. The proof uses classical existence for these splits.
   It makes no efficiency claim about finding a shortest selector.
5. For each constant-free code the Boolean answer describes a genuine
   [choice in every model](AdvSelector.lean#L171), hence a
   [βη conversion](AdvSelector.lean#L202). This justifies composing
   the tests inside the term. Conversely, [use the selector](AdvSelector.lean#L315)
   to choose between `n f x` and `f x`. This recovers the exact table.

## What order four adds

Take a one-slot guarded register in HIGH or LOW. Its type is `C → C`.
It gives the [numerical answers](AdvFactorMask.lean#L248) in the
opening table. Yet the two terms agree on [monotone Boolean
tests](AdvFactorMask.lean#L207). A selector that returned opposite
projections would separate them at the arguments true and false.
[This is impossible](AdvSelector.lean#L367) even with arbitrary binders
and constants in the selector.

[The earlier bound](factor.md) concerns a common encoder applied to
the existing registers. C216 also covers newly designed codes. It
concerns hiding a change of sensitivity through this interface.
It gives no lower bound on the order of matching itself.

## Check

```sh
python3 -B research/undecidability/check.py --selector
```

This selection is separate from the [direct proof](direct.md).
