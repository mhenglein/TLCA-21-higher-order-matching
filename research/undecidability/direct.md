# Direct answers at order seven

[Issue #4](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/4)
asks whether the independent proof can use an unknown of order seven.
Lean checks [both directions of the reduction](AdvDirectWitness.lean#L266)
from queue-machine acceptance to a single equation with [one order-seven
unknown](AdvDirectWitness.lean#L287) and the fixed target Church two.
The [order-eight proof](README.md) already has a machine-level printer
and diagonal argument. Those final steps for this version are pending.

## Why the extra test matters

Suppose a callback gets a fresh number `y` and can also see an older
number `z`. It can return `z` while ignoring `y`. At `z = y = 2` this
looks just like the identity. Test it a second time at `y = 1` and
multiply its first answer by the square of that second answer.
The identity still gives 2. The captured 2 now gives 8.

The existing construction passes an answer of type `A = C → C`
through a continuation `(A → r) → r`. Here `C = (o → o) → o → o`
is the Church type. With a register `T = C → … → C → C`, take

```text
H = T → A
S = T → T → (T → T → A) → A
Y = T → T → H → S → S → S → A
```

The [unknown](AdvDirectOps.lean#L104) takes two initial registers.
The old proof obtained a spare register by returning early from a
callback. With direct answers we supply it explicitly. This drops the
second atom and reduces the order of the unknown by one. It also lets a substitution put an operation inside a register
or a register inside an operation. The preceding example is why we
cannot assume these terms respect the intended input boundaries.

## What Lean checks

* [Support](AdvDirectPolynomial.lean#L72). In any positive polynomial,
  an evaluation to 1 forces every relevant input to equal 1. This
  holds with arbitrary constants and any number of variables. It
  does not require the polynomial to be a power of one variable.
* [Removing captured parameters](AdvDirectPolynomial.lean#L123).
  Cap positive values at 3. Suppose the actual output agrees with
  a polynomial whenever the actual output is 1 or 2. If
  `F(z,1)² F(z,y)` is small, both calls are small, so the polynomial
  at `(z,1)` returns 1. Replacing every component of `z` by 1 leaves
  its answer at `y` unchanged. Large actual outputs need no prediction.
* [Recipes](AdvDirectPolynomial.lean#L247). This argument works through
  nested register selection and calls to a child. One circuit across
  rows is required in addition to a polynomial for each row. After
  replacing captured parameters by 1, the existing [stop and step
  gates](AdvDirectPolynomial.lean#L279) apply.
* [Arbitrary terms](AdvDirectWorld.lean#L168). The logical relation
  handles lambda abstraction by allowing more registers, positive
  numbers and tape coordinates. It retains both the exact capped
  answer and the circuit predicting small answers. A [single genuine
  positive sample](AdvDirectWorld.lean#L332) rules out all failure
  cases uniformly in the enlarged family. Pointwise definability is
  required for the [fresh endpoint argument](AdvProbeIterator.lean#L130).
* [Registers](AdvDirectRegister.lean#L138) are probed in fresh
  numerical inputs. A [child](AdvDirectRegister.lean#L187) first
  receives two fresh registers. Its one circuit must work for all
  choices of those registers. Both [typed operations](AdvDirectOps.lean#L163)
  preserve the relation, so [any closed replacement](AdvDirectOps.lean#L270)
  does too.
* [Converse](AdvDirectConverse.lean#L103). The [one equation](AdvDirectConverse.lean#L28)
  has Church two as its right side. Its first test ensures one genuine
  positive answer. If the total is 2, the same holds in the predicting
  circuit. The [gate argument](AdvDirectConverse.lean#L81) yields a
  winning plan. This implication has no restriction on the form of a
  closed replacement.
* [Forward direction](AdvDirectWitness.lean#L251). Compile a winning
  plan to six lambdas. On each relevant row its wire takes 1 to 1,
  so the extra square changes nothing. A SAME row for colour c needs
  this fact only on the constant assignment c. The operation calls the
  child only at the pair (c,c) there. [The proof](AdvDirectWitness.lean#L30)
  avoids a stronger and unnecessary claim about arbitrary SAME rows.
* [Syntax certificate](AdvDirectFragment.lean#L283). All types in both
  sides use just atom zero. Every subterm has order at most seven.
  This includes any intermediate redexes. The same bounds hold for the
  [witness family](AdvDirectFragment.lean#L306). Neither side nor these
  witnesses contain constants. Arbitrary solutions and pure witnesses
  give [the same solvability answer](AdvDirectFragment.lean#L322).

## What remains

Implement the machine that prints this version of the equation. Run
`python3 -B research/undecidability/check.py` to check these results
together with the earlier proof.
