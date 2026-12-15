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

## How the candidate skips both games (C217)

Consider the [board with three colours](AdvSelectorQueue.lean#L276)
that accepts no state and allows no move. The original order-seven
equation has no solution. With an exposed register of order three, the
[order-six equation has a solution](AdvSelectorQueue.lean#L376)
for **every** choice of the three transition terms.

The register lists three bits. It takes the function that selects
the first, second or third of three ground arguments. It returns the
corresponding [bit as a selector](AdvSelectorQueue.lean#L292). The
stop operation uses the three bits to [rebuild the guarded register](AdvSelectorQueue.lean#L311)
in the counter model, then applies the original stop operation.

Number the slots from zero. The spare colour is 0. The [candidate](AdvSelectorQueue.lean#L367)
reads slot 1 of the first register. Its entire decision is

```text
λa b stop write1 write0 read n f x.
    a (λu v w. v) (stop a n f x) (n f x)
```

The KILL mask enables all slots, so the candidate stops. In both
GAME rows only slot 0 is enabled. The candidate returns the input
unchanged. Every other row accepts either action. A separate
[three-level check](AdvSelectorQueue.lean#L457) exercises all 44 rows.

| Candidate | Rows that fail |
| --- | --- |
| Always return the input | KILL (row 0) |
| Always stop | Both games (rows 3 and 4) |
| Read slot 1 and branch | None |

The register has order three. A child receiving two registers has
order four. The transition has order five and the unknown has
[order six](AdvSelectorQueue.lean#L273). For a concrete choice where
the transition calls the child on both current registers, Lean checks
[all subterms](AdvSelectorQueue.lean#L444) of the input, target and
solution before normalization. They use one atom, no constants and
order at most six.

### What makes the failure general

Keep the [same script and numerical scoring](AdvSelectorQueue.lean#L32)
as the direct proof. Each row supplies an arbitrary list of closed
arguments of fixed types to the same unknown. Suppose the candidate
can compute both of these from those arguments.

* A term that passes the [non-game tests](AdvSelectorQueue.lean#L61).
  This means sending 2 to 1 in KILL, fixing 1 and 2 in HIGH, LOW and
  MIX, and fixing 1 in SAME and GROUP. [Every original literal plan](AdvSelectorQueue.lean#L88)
  does so, including immediate stop.
* A constant-free tuple as in C216, with [different sensitivity](AdvSelectorQueue.lean#L195)
  on KILL and each of the two GAME rows. The two comparisons can
  use different decoders.

[Lean constructs a solution](AdvSelectorQueue.lean#L219) regardless
of the board. Keep the first term on rows that no binary selector
can distinguish from KILL. On every other row use the identity.
C216 gives a single selector for the split. Each GAME row takes the
identity. Both choices are legal on the other rows, except KILL
where the first term is used. The [substitution proof](AdvSelectorQueue.lean#L179)
ends in conversion to Church two.

For the direct register protocol even [one slot other than the
spare colour](AdvSelectorQueue.lean#L238) suffices. Its answers are
1,2 in KILL and 1,1 in both games. The full table therefore
[always passes](AdvSelectorQueue.lean#L251) with a low-order tuple
and the stated calibration. Changing only the transitions cannot fix
this failure. A new encoding could change what the root can observe
or change the scoring tests. Whether a different independent proof
can reach order six or five remains open here.

## Check

```sh
python3 -B research/undecidability/check.py --selector
```

This checks C216 in 20 modules with 351 theorem audits. For C217
including the example and both controls, run

```sh
python3 -B research/undecidability/check.py --bypass
```

The second check includes C216 and covers 28 modules with 557 theorem
audits. Neither selection adds imports to the [direct proof](direct.md).
