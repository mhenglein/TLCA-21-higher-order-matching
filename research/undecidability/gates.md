# A single plan from all the probes

The [test schedule](candidate.md#the-modes) extracts one plan from a
successful circuit. A plan fixes its next instruction and the earlier
registers it uses. The same choices must work in both games, including
every branch of each game. [Board equivalence](AdvArenaBridge.lean#L504)
identifies success on the specific queue board with
[acceptance of the source machine](queue.md).

This part concerns finite circuits. The [numerical proof](guard.md)
explains how such circuits arise. The [typed implementation](engine.md)
and [control proof](control.md) connect this argument to arbitrary solutions.

## A necessary correction

Take a stop with a literal register in SAME(c). Its local test returns
1, and it has no child. As [first proposed](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/8059249c8de4afd0fc2d59bf07c936f458f98fcc/research/undecidability/candidate.md),
stop would send 2 to 1. This violates the comparison with LOW, where
stop returns the input. In particular a stop used around a bad result
could hide an error. Multiply by **x** in both negative modes, at every
operation including stop. This keeps the test at 1 and forces every
operation to send 2 to at least 2.

## Which gates can a circuit use?

At one row, a [wire](AdvGate.lean#L6) maps the three levels 1, 2 and 3
to themselves. The last level represents all numbers at least 3.
Every unary computation has one of the following forms.

| Values at 1, 2, 3 | Meaning |
| --- | --- |
| 1, 1, 1 | shut |
| 1, 2, 3 | fixes both probes |
| 1, 3, 3 | transmits a change but misses the second probe |
| all above 1 | already above 1 on entry |

Call the middle two forms live. A wire is open when it sends 2 above 1.
A [gate](AdvGate.lean#L156) assigns a wire to each row. It must have the
displayed form in every row, preserve the following comparisons, and
supply one plan whenever the whole test schedule passes. In that last
condition we may require arbitrary sets of game profiles. Every
calibration remains mandatory.

* Live in LOW implies open in HIGH and every negative row.
* Live in MIX or GAME implies open in HIGH and in any GROUP(c) row
  with the same positions coloured c.
* Live at homogeneous c in MIX implies open in SAME(c).

These are **implications**. No claim that a bias in one positive
row transfers to another is needed. [Register masks](AdvGateForce.lean#L102)
obey all three comparisons and cannot pass LOW alone.

## Why a single factor works across all rows

[Gate.product and Gate.compose](AdvGate.lean#L228) prove closure by
induction, with no search for paths through a circuit.

* A sum of positive numbers misses the first probe. A product fixing
  both probes has exactly one fixing factor. Choose that factor in
  HIGH. If another positive row chose the other factor, the comparison
  would make both open in HIGH. The negative and KILL products equal
  1 only if both factors return 1.
* If a composition fixes both probes, each factor fixes both.
  The outer factor is live in LOW and thus open in all negative
  rows. A negative answer of 1 now forces both factors to give 1.
  If both were open in KILL, the composition would send 2 above 1.
  Choose a factor shut in KILL.

These arguments give a single plan through the selected factor. They
apply to an arbitrary positive [circuit](AdvProbeIterator.lean#L247) by induction.

## Why a single register works across all rows

Fix the argument s of an operation. In MIX the diagonal of s must fix
both probes for every colour assignment. The [input lemma](AdvGate.lean#L287)
finds a coordinate that can push the output above 1, while the all-ones
input gives 1. It also handles a GAME table of unary functions plugged
into s. If the result fixes both probes, such a coordinate has a fixing
table entry. No independent uniqueness assumption is needed.

[SAME and GROUP](AdvGateForce.lean#L5) constrain the choice. The homogeneous
assignment c must select c. Otherwise the complement test would give
a result above 1 in SAME(c). If two assignments with identical c positions
disagreed about selecting c, one would open the singleton probe and
the other the complement probe in the same GROUP(c) row. Their
composition on 2 would exceed 1.

[Rule.position](AdvGate.lean#L355) restricts to any triple of colours.
The [three-colour theorem](AdvQueueMachine.lean#L5) fixes a register. Binary
recolourings then extend that choice to the entire palette. A GAME
selection also agrees with the MIX selection at the same assignment
by the GROUP test.

## Why recursion preserves the same plan

[Stop](AdvGateForce.lean#L183) needs an accepting entry at the selected slot.
For a [step](AdvGateForce.lean#L435), the [table](AdvGateForce.lean#L350) has to
be defined at the selected state and label. Both child observations
must fix the probes. In MIX every pair occurs in the composition. In
GROUP every pair occurs in the product. In the remaining modes the
relevant extension is the homogeneous one. [Propagation and step_gate](AdvGateForce.lean#L506)
therefore let the child use the entire test schedule again, including
all the game profiles required by the parent. One child plan handles
all these profiles simultaneously.
