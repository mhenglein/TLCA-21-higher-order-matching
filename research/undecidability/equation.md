# One equation for a finite board

[Code.instanceOf](AdvProblem.lean) takes the finite queue machine
directly to the repository's [Problem](../../formal/Search.lean).
The left side uses one shared unknown. The target is closed. A
[control premise](AdvReduction.lean) remains in the reduction theorem at
this checkpoint. It concerns **all** typed terms of the unknown's type.

## The types

There are two ground atoms o and r. The letters C, A and T stand for
numerals, numerical answers and registers. The machine has m states.
Put d = m + 9 and read C^d → C as d curried arguments of type C.

```text
C    = (o → o) → o → o
A    = C → C
T    = C^d → C
Out  = (A → r) → r
Step = T → T → (T → T → Out) → Out
X    : T → (T → Out) → Step → Step → Step → Out
```

The [orders](AdvScope.lean) start at one for atoms. The unknown has
order eight. The equation result has order seven. The register arity
grows with the machine.

## A single trial

Use the row's [typed operations](engine.md) as the five arguments
of X. Write this application as run(X). For a numerical probe i ↦ j
the test and target are

```text
λk. run(X) (λa. k (a i))
λk. k j
```

Here k has type C → r and is bound locally. An unrestricted solution
cannot refer to k as a free parameter. A [Church list](AdvBundle.lean)
collects all the tests into one positive βη equation. The elimination
proof applies the lists to a rigid constructor and an end marker to
recover equality in each position. The symbols used for that argument
are absent from the two list terms.

[recognizeEnd](AdvObserver.lean) proves that for any closed term of
type (C → r) → r, applying it to the counter observer and getting j
is equivalent to βη equality to the displayed target. To see why,
put the term into long form. Its useful head must be k. For the
argument of k, count unary applications at o and impose no constraint
at r. This gives the exact numeral even in a context containing k.

[solve_iff](AdvReduction.lean) therefore identifies solutions with
passing the numerical tests, with no restriction on the replacement.
There are 1 + 2(4 + d²) + d(1 + d²) trials. They include a single
KILL check, two probes in each positive row and one in each negative
row. Nothing here asserts that expanding these finite terms is cheap.

## What remains at this checkpoint

[Code.reduction](AdvReduction.lean) takes a premise called Controls.
An arbitrary candidate must either fail for every observer, or call
the observer with a single [data expression](AdvProtocol.lean) valid
across all rows. The [general logical relation](AdvControl.lean) and
[reflection at pure types](AdvReflect.lean) are steps toward that claim.
Passing numerical tests alone does not establish the premise.
