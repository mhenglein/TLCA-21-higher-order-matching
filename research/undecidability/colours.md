# Seven trials check every read in a script of any length

Consider this candidate program.

```text
write 0, binding x
write 1, binding y
read t(x,y)
write 0, binding z
read u(x,y,z)
stop
```

The arguments t and u may be arbitrary typed terms over the variables
shown. They can contain constants. We want to know if each read selects
one particular earlier write, independently of the values stored there.
The two reads need not agree on which position to select.

**One fixed matching equation checks this for any number of writes
and reads, in any order.** The statement is conditional on the candidate
having the displayed grammar. The equation does not impose the grammar.
It admits `stop`, and even an unrestricted answer ignoring all operations.

## How to tag a write

Use three colours and C = (o → o) → o → o. Give each register the type
P = C → C → C → C. A set of colours becomes a value at P by combining
three [switches](switches.md). On positive Church arguments a, b and c,
it multiplies the arguments corresponding to the colours in the set.
For example, the singleton green selects b. The set red and blue gives
a times c.

Concretely use E in the positions in the set, and N in the remaining
positions. Apply each to its argument, then multiply the three results.
E passes a positive numeral through. N gives 1. [ColourCode](AdvColourChoice.lean#L99)
checks the terms. [ColourOrder](AdvColourChoice.lean#L206) uses the switch
invariant to establish the following comparison. If a test gives 2 on
one assignment, adding colours to any registers cannot drop the same
answer to 1. This holds even for an arbitrary body at P.

## The local argument

Fix a read with n registers in scope and write v for the resulting P
value after assigning the registers. Let vᵢ(m) feed m at colour i and
1 at the other two positions. Let v₋ᵢ(m) feed 1 at i and m at both
other positions. Run these seven trials.

| Number | Choices at each write | Test at each read |
| --- | --- | --- |
| 1 | Any singleton | v(1,1,1) = 1 and v(2,2,2) = 2 |
| 3 | All writes get the same singleton i | vᵢ fixes 1 and 2 |
| 3 | Independently choose singleton i or its complement | v(1,1,1) = 1 and vᵢ(v₋ᵢ(2)) = 1 |

In the last two rows, run one trial per colour i.

1. On every ordinary assignment the [two-number theorem](calibration.md)
   forces v to act as a projection on **all positive triples**. Thus
   each assignment of n colours has a well-defined output colour.
2. If all registers have colour i the output must be i.
3. Whether i wins depends only on *which* registers carry i. Otherwise
   take two assignments with the same i positions but different answers,
   one of them i. Keep i at those positions and put both other colours
   everywhere else. By the comparison above, neither vᵢ(2) nor v₋ᵢ(2)
   can give 1 on this enlarged assignment. But both unary functions
   preserve 1, so each is a power on positive inputs. Their composite
   can give 1 at 2 only if at least one of them gives 1 at 2.

[position](AdvQueueMachine.lean#L104) gives the finite argument that
these properties force a single register. Call the positions carrying
the winning colour the support of an assignment. Two supports must
meet. If their colours differ and they are disjoint, give each its
own colour and everything else the third colour. Both would win.
For two disjoint supports of the same colour, colour the first support
with one other colour and the rest with the third. The winner would
have to meet both supports, again impossible.

Any two supports contain a third support in their intersection. Colour
the intersection, the part of the first outside the second, and the
complement of the first with three distinct colours. Only the first
piece meets both supports. As there are finitely many positions, one
position belongs to every support. [choose_input](AdvColourChoice.lean#L365)
extracts this position. [The converse for a literal register](AdvColourChoice.lean#L300)
shows every choice is available. We infer the projection law only on
the single-colour assignments.

## Why the number of trials is fixed

All seven interpretations produce functions at C → C. At a write,
compose the results of calling its continuation once for each allowed
supply. At a read, compose the current test with the continuation.
Use identity at stop. A demand t = 1 can be checked by the map
x ↦ t times x. This map fixes 1 and 2 exactly when t = 1.

By [factorization](AdvProduct.lean#L534), the whole composition fixes 1 and
2 if and only if each component does. This checks every read on
every allowed assignment, even when more writes follow the read.
Finally compose the seven trials themselves.

* [ColourFold](AdvColourChoice.lean#L405) builds the seven interpretations.
* [QueueScript](AdvQueueScript.lean#L5) defines the grammar and renders
  its terms at a fixed simple type. A state argument S is available
  for extra tests. The seven interpretations use a fixed value z at S.
* [QueueTrial](AdvQueueScript.lean#L114) handles every interleaving.
* [fixed_iff](AdvQueueScript.lean#L302) checks the single positive
  matching equation, with one shared unknown and a closed target.
  The theorem `verify` allows further observations of the same program.

The [stable check command](README.md#reproduce-the-checks) replays
the proofs. The remaining issue for TLCA 21 is whether unrestricted
solutions can be made to yield scripts.
