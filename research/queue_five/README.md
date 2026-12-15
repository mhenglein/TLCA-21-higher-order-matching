# Order five by queues

**The [queue proof](../../paper/queue-five.pdf) reaches order five.**
The equation has one atom, no rigid input constants and the fixed target
Church two. The same unknown occurs [41 + 4m times](QFOccurrences.lean#L86)
for m controller states, counted before reduction. The
[equation](protocol.md) passes functions that can refer to an open
answer. The [machine theorem](QFMachine.lean#L46) uses the local
controller diagonal. [Tsukada](https://hexagonmath.org/pdf/2612.02069v1#page=4)
first proved order-five undecidability by binary Post correspondence.

[Paper](../../paper/queue-five.pdf) · [LaTeX](../../paper/queue-five.tex) · [Source bundle](../../paper/queue-five-source.zip) · [Theorem guide](result.md) · [Checks](integration.md) · [Internal review](../../reviews/queue-five.md)

With Lean 4.36.0 and its bundled tools on the path, run
`python3 -B scripts/reproduce.py queue-five` at the repository root.

The rest of this file explains the earlier failed route. Its
hypotheses exclude the calls used in the new construction.

## Closed registers need order four in the direct queue protocol

**A new score alone cannot get this protocol to order six or five.**
This is an ordinary obstruction for [issue 5](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/5).
It applies even if the transition and stop terms, interpretations, number
of calls and entire scoring expression change. Its scope is the closed interface below.

Here is the smallest example behind the proof. A register stores
`λf x. f (f x)`. If we skip the second visit to `f`, it stores
`λf x. f x`. Sometimes that loses the target. But when the *whole*
answer is Church two, at most one independent register site needs its
repeat visits. Every other site can be replaced by finite choices made
when its argument arrives. This bounds the number of function variables
a positive witness needs to remember.

## The interface that fails

In the [order-seven proof](../undecidability/direct.md), a plan stops on
an old register, or picks a move and two old registers and continues
under two new ones. Write `R` for the register type and `A` for the answer.

```text
P ::= halt r | move r s (λu v. P)
```

The first two registers and the operations are parameters of the
unknown. Each interpretation of a move calls its child on closed pure
registers. In C203 these arguments are fixed before evaluating
other registers. A child result may itself be a function. Its uses and
the values passed to that function are unrestricted in the scoring
context. There can be many calls with different register supplies.

For this syntax, the parent can be expanded by substituting the child
at every call on a fixed pair, leaving the two supplied values symbolic.
Do this down the finite plan, in every copy made by the score. No
symbolic register needs to be opened to expand another child call.
The [proof](proof.md) gives the precise condition, including for syntax
outside this grammar.

**The stronger version allows a write to compute new registers from
earlier ones.** The [argument at each step](cuts.md) preserves one
intact old name across each subtree boundary. That name can change
from step to step. It requires closed supplies that do not depend on
the recursive child's result. At five even some
[dependent calls](proof.md#at-five-the-projection-case-is-simpler)
are covered because the registers are projections.

The obstruction needs the following promises.

* Every accepting controller has a **pure** solving witness of either
  stated kind, with computably bounded types and boundedly many other
  live function variables per subterm. The bounds may grow with the
  controller. There is no size, call depth or ground-variable bound.
* Every rejecting controller has **no** solution, including outside the
  proposed witness grammar. In fact it suffices to exclude pure solutions.

If all the registers covered by these conditions have order at most
three, these promises give a decision algorithm for the source
controllers. This contradicts the project's own [machine argument](../undecidability/diagonal.md).
The decision algorithm searches a larger set of genuine substitutions.
It never assumes arbitrary solutions behave like plans. Captured answers,
repeated calls and discarded inputs are allowed in that search.

## Where the two orders go

Let `o` have order one, `C = (o → o) → o → o`, and take two initial
registers and three moves. The figures are orders of types.

| Type | Original | Lower register | Lower again | Lower both |
| --- | ---: | ---: | ---: | ---: |
| Register R | 4 | 3 | 2 | 2 |
| Answer A | 4 | 4 | 4 | 3 |
| Child K = R → R → A | 5 | 4 | 4 | 3 |
| Halt H = R → A | 5 | 4 | 4 | 3 |
| Move S = R → R → K → A | 6 | 5 | 5 | 4 |
| Unknown R → R → H → S → S → S → A | 7 | 6 | 6 | 5 |

In the first three columns `A = C → C`. In the last, take `A = C`.
Lowering only R to two still leaves a sixth-order unknown. A closed
pure order-two register is already a projection. No exception for
repeat visits is needed there.

**This is sharp for the interface.** A register of order four passed
through a child of a move costs at least seven at the unknown. The
[actual witness](../undecidability/AdvDirectWitness.lean#L275) and
[closed calls](../undecidability/AdvDirectOps.lean#L378) at seven
satisfy the other hypotheses. The order-four register escapes the
compression. This also gives a test for less literal designs. For a
pure long normal witness of order at most six, every function binder
below its leading lambdas has order at most three. If all but boundedly
many live ones can be supplied independently as above, this route
still fails. At five the corresponding internal bound is two.

**Subterm order is a separate measurement.** In C203 the left side
and a complete witness family have maximum order seven, with a
[checked bound before normalization](../undecidability/AdvDirectFragment.lean#L253).
The explicit C217 false positive has maximum six on the left and in
the substitution. A [new dead-board false positive at five](controls.md#a-concrete-failure-at-five)
has maximum orders 5, 3 and 5 for the left side, target and witness.
All targets here have maximum three. The compression introduces only
subtypes of witness types and does not raise maximum subterm order. The no-go result allows arbitrarily high
internal types in the score. The last three columns describe candidate
interfaces only.

## Evidence and limits

* [Ordinary proof](proof.md) gives the symbolic expansion condition,
  compiler, counting argument, finite search and diagonal. It includes
  a version allowing unbounded ground references.
* [Starting point and failed alternatives](controls.md) reconstruct
  C203, C216 and C217, and show why ordering first visits alone fails.
* [Lean](Closed.lean) checks the reconstruction of a register from
  probes and the one-site theorem for ground long forms. It has its
  own syntax. The translation from the project's matching syntax,
  expansion, compilation and decision argument are ordinary mathematics.
* [Checks](checks.md) separate those lemmas and their fresh replay from
  the finite tests. No shared claim number is proposed here.

**Follow-up.** A write can supply a function that depends on a
still-open answer. The [delimiter](word.md) keeps track of the
queue position. [Extraction](fields.md) deals with arbitrary
legal substitutions. This is the point at which the proof for
closed supplies ceases to apply.
