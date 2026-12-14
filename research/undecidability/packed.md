# One fixed target for the queue proof

The entire right side is now the same for every machine.

```text
λ f : o → o. λ x : o. λ g : o → r. g (f (f x))
```

The two ground types o and r are distinct. The result has order three.
There is one order-eight unknown. Its type still depends on the size of
the machine. Both sides contain no constants. [The scope theorem](AdvPackTarget.lean#L359)
also checks every subterm type.

## A single number carries all the tests

[Control extraction](control.md) says that after substituting any
closed term for the unknown, either every call fails or every call
returns a function h on Church numerals. Each row can have its own h.
The family has a common classification. It fails a probe with the
identity step, always returns zero on positive inputs, or gives
positive numerals and satisfies the [three-level rules](gates.md).

In the positive case start with 2, and fold the rows from the right.
Write z for the number returned by the rest of the list.

| Row | New number | What returning 2 requires |
| --- | --- | --- |
| KILL | h(2)² × z | h(2) = 1 and z = 2 |
| Guard | h(1)² × z | h(1) = 1 and z = 2 |
| Positive | h(1)² × h(z) | h(1) = 1, h(2) = 2 and z = 2 |

For positive integers a and b, the only way to get a² × b = 2 is
a = 1 and b = 2. This explains the square. With a single factor,
a wrong 2 could combine with a wrong 1 to pass.

In the last row, why does h(z) = 2 imply z = 2? We already know
h(1) = 1. On levels 1, 2 and 3 or more, [the shape lemma](AdvGate.lean#L5)
then allows three behaviours. A constant one never gives 2. A raised
value jumps from 1 to at least 3. Only the identity on levels can
give 2, and it requires input 2. [detect](AdvPackTarget.lean#L52) proves
these implications in both directions. Induction recovers every
original test, including the requirement that all rows use the same
substitution.

The [actual arithmetic](AdvPackTarget.lean#L91) first checks the factor
with [pass](AdvProbeView.lean#L331). It preserves the result for a positive
numeral. It gives zero or failure in the other two uniform cases.
KILL is outermost, so such cases cannot reach 2. This detail lets
the proof cover arbitrary constants and higher-order terms.

## From the number to matching

[The fold](AdvPackTarget.lean#L193) binds each returned function once.
A continuation passes z to the current row. At the end a small
[readout](AdvPackTarget.lean#L298) applies the result to f and x, then
applies g. If the number is 2, exact numeral recognition gives βη
equality to the displayed term. Conversely, evaluate f as successor,
x as zero and g as the identity on the counter. Equality forces 2.

`packed_iff` preserves every substitution of the [original equation](equation.md).
This is stronger than preserving the yes or no answer. It relies on
the specific control and data theorems for these rows. It makes no
assumption that arbitrary Church functions are increasing or that
one scalar test can check an unrestricted list of equations.


## A machine cannot solve this fixed target

[The row printer](AdvPackMachine.lean#L6) emits one partially applied step
per row. [A right fold](AdvPackMachine.lean#L85) joins them into the actual
term, including all the de Bruijn levels under binders. The right-hand
term and the result type are constant parts of that printer.

[The compiler theorem](AdvUndecidable.lean#L150) isolates the part of the
[direct diagonal](diagonal.md) that works for any exact encoding of
queue acceptance. [Packed.undecidable](AdvPackMachine.lean#L165) instantiates
it for the displayed target. It also covers pure and open solutions,
and rules out recognition of the negative instances alone.
