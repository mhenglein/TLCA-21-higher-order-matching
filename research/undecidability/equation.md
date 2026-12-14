# One equation for a finite board

[Code.instanceOf](AdvReduction.lean#L290) takes the finite queue machine
directly to the repository's [Problem](../../formal/Search.lean).
The left side uses one shared unknown. The target is closed. [Control
extraction](control.md) covers all typed terms of the unknown's type.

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

The [orders](AdvBareWitness.lean#L387) start at one for atoms. The unknown has
order eight. The equation result has order seven. The register arity
grows with the machine.

## Constants and atoms

[PureInput](AdvBareWitness.lean#L362) checks both sides syntactically. Their
combined list of rigid symbols is empty. Every subterm has a type built
from atoms 0 and 1. The proof follows the construction, including each
[arithmetic operation](AdvBareWitness.lean#L152) and [nested callback](AdvBareWitness.lean#L232).
A [structural lemma](AdvBareWitness.lean#L30) propagates the binder checks to all
subterms.

[all_conventions](AdvBareWitness.lean#L493) shows that whenever any solution
exists, there is a closed one with no rigid symbols and only those
two atoms. It builds the term from a winning plan. Even a solution
using extra names, constants or atoms gives such a plan. This result
is for the generated family. In general a closed witness can need
a rigid symbol or a free parameter.

## A single trial

Use the row's [typed operations](engine.md) as the five arguments
of X. Write this application as run(X). For a numerical probe i ↦ j
the test and target are

```text
λk. run(X) (λa. k (a i))
λk. k j
```

Here k has type C → r and is bound locally. An unrestricted solution
cannot refer to k as a free parameter. A [Church list](AdvReduction.lean#L6)
collects all the tests into one positive βη equation. The elimination
proof applies the lists to a rigid constructor and an end marker to
recover equality in each position. The symbols used for that argument
are absent from the two list terms.

[recognizeEnd](AdvReduction.lean#L191) proves that for any closed term of
type (C → r) → r, applying it to the counter observer and getting j
is equivalent to βη equality to the displayed target. To see why,
put the term into long form. Its useful head must be k. For the
argument of k, count unary applications at o and impose no constraint
at r. This gives the exact numeral even in a context containing k.

[solve_iff](AdvReduction.lean#L342) therefore identifies solutions with
passing the numerical tests, with no restriction on the replacement.
There are 1 + 2(4 + d²) + d(1 + d²) trials. They include a single
KILL check, two probes in each positive row and one in each negative
row. Nothing here asserts that expanding these finite terms is cheap.

[Code.reduction](AdvReduction.lean#L357) composes this characterization with
the [control proof](AdvControl.lean#L535), the numerical argument and
the board theorem. It takes just the machine as input.
