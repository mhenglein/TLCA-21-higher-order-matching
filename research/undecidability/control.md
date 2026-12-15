# Extracting control from an arbitrary solution

[Code.reduction](AdvReduction.lean#L339) proves, for each finite binary
[queue machine](AdvQueueMachine.lean#L331) M,

```text
Queue.acceptsQueue M ↔ Matching.Solvable (Code.instanceOf M)
```

There is no hypothesis on M or on its solutions. [open_reduction](AdvReduction.lean#L343)
gives the same statement for simultaneous replacements with free parameters.
The underlying [conversion relation](../../formal/Syntax.lean) is ordinary
typed βη. The [equation](equation.md) uses a single unknown of order eight,
counting atoms at one. Its arity parameter depends on the machine.

## Why the first call matters

Suppose the unknown is given a step operation. When it invokes the step,
its callback receives two registers and a local continuation. It could
ignore that continuation and send its answer to an older one. Trying
to read all of its calls as an execution of a queue would be unsound.

Instead, each step [first calls the callback](AdvSyntaxWalk.lean#L287) on
two copies of the distinguished register g. When the callback exits
to an older continuation, that first call already determines the whole
answer. When it returns locally, the step collects answers for all
register pairs and combines them. The crucial point is that the local
return works for **all pairs at once**.

## Uniformity under binders

[A row](AdvGraph.lean#L356) specifies a test mode and values for all
currently available slots, including g. An environment also assigns
values to bound data variables and to a list of observers. Observers
take answers at type A to results at the control atom r.

[Good](AdvControl.lean#L102) is a relation on families of semantic values.

* At the data atom o, one expression of the data language supplies
  the whole family. It is independent of the observers.
* At r, when the data context is empty, the family either always
  fails or calls **one fixed observer** on a data expression of type A.
  With data variables in scope this clause asks for nothing.
* At other atoms, the value is failure. At arrows require preservation
  under application after every renaming of slots, data variables
  and observers.

The semantic data context is separate from the syntax context of the
candidate. [fundamental](AdvControl.lean#L243) proves the relation by
induction over **all** typed terms in related environments. A rigid
constant of any type is interpreted as returning failure. The
[reflection proof](AdvControl.lean#L288) identifies the relation at every
type built from o alone with the existence of a data expression.
The control result is read only with empty data context. In particular
the opaque result atom can never feed an uninspected result back into
a pure expression.

## One probe for every pair

[child_cases](AdvControl.lean#L426) extends the slots by two independent
names. It shifts the old observers by one and puts the local observer
at index zero. Apply the callback to both new tokens and observer zero.
The r clause of Good now holds over every extended row. This is one
application to **variable** tokens. Inspect its exit.

1. On failure, using g at both new slots gives failure independently
   of the local observer.
2. At observer j+1, specialize the two new slots to g. The argument of
   the old observer j is still a data expression by reindexing. Thus
   the result is again independent of the local observer.
3. At observer zero retain both slots. Instantiating them with any
   pair gives the callback equation with the very same expression.

In the first two cases the step [escapes](AdvControl.lean#L443).
In the third it uses the join rule of the [verified engine](AdvAcceptance.lean#L252).
The [commands](AdvControl.lean#L489) therefore preserve Good. Apply the
fundamental theorem to the unknown and supply those commands.
[extract_control](AdvControl.lean#L536) follows by making all initial
observer names refer to the one outside observer.

## Finishing the equivalence

By [solve_iff](AdvReduction.lean#L324) every solution passes the numerical
tests. Extraction and the [data classification](guard.md) either fail,
give zero or supply a positive circuit. The KILL test excludes failure
and zero. [The circuit proof](gates.md) extracts one plan for both
games. The [board theorem](AdvArenaBridge.lean#L504) yields a run
of M. Conversely a run gives a plan and its [literal term](engine.md)
passes all tests. For a quick check see [the rejecting sink and a
two-bit FIFO example](AdvQueueReduction.lean#L419).

This equivalence is a reduction theorem. The [source argument](queue.md)
identifies the undecidability result used with it. The record of a
finite controller uses functions on finite domains. One can compute
the construction with ordinary finite tables. No oracle for queue
acceptance is used to construct the equation.
