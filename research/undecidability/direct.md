# Direct answers at order seven

**[No tape machine decides these matching problems](AdvDirectMachine.lean#L266).**
There is one unknown of order seven, one ground atom and no rigid
symbols. The target is always Church two, `λf x. f (f x)`. Both inputs
and a complete family of solving substitutions have order at most
seven at every subterm. The unknown's arity grows with the controller.
The converse covers arbitrary well-typed substitutions.

This answers [issue #4](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/4).
It lowers the bound in the [queue proof](README.md). Takeshi Tsukada's
[earlier result](https://hexagonmath.org/pdf/2612.02069v1#page=4)
reaches order five. This construction uses the independent queue
simulation and no external undecidability theorem.

```sh
python3 -B research/undecidability/check.py --direct
```

This builds 35 modules with the pinned Lean, audits 872 local
theorems and replays the proof in a fresh kernel. For local edits,
add `--edit` to reuse unchanged modules and skip replay.

The order-seven and order-eight proofs share the
[register terms](AdvCode.lean#L133) and the [scoring test](AdvScore.lean#L261).
The direct proof can be checked without importing the older
[continuation argument](control.md). The [machine argument](AdvTape.lean#L298)
can be checked without importing either equation.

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

The [unknown](AdvDirectOps.lean#L289) takes two initial registers.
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
* [Arbitrary terms](AdvDirectWorld.lean#L167). The logical relation
  handles lambda abstraction by allowing more registers, positive
  numbers and tape coordinates. It retains both the exact capped
  answer and the circuit predicting small answers. A [single genuine
  positive sample](AdvDirectWorld.lean#L331) rules out all failure
  cases uniformly in the enlarged family. Pointwise definability is
  required for the [fresh endpoint argument](AdvProbeIterator.lean#L122).
* [Registers](AdvDirectOps.lean#L138) are probed in fresh
  numerical inputs. A [child](AdvDirectOps.lean#L187) first
  receives two fresh registers. Its one circuit must work for all
  choices of those registers. Both [typed operations](AdvDirectOps.lean#L348)
  preserve the relation, so [any closed replacement](AdvDirectOps.lean#L462)
  does too.
* [Converse](AdvDirectWitness.lean#L114). The [one equation](AdvDirectWitness.lean#L39)
  has Church two as its right side. Its first test ensures one genuine
  positive answer. If the total is 2, the same holds in the predicting
  circuit. The [gate argument](AdvDirectWitness.lean#L92) yields a
  winning plan. This implication has no restriction on the form of a
  closed replacement.
* [Forward direction](AdvDirectWitness.lean#L356). Compile a winning
  plan to six lambdas. On each relevant row its wire takes 1 to 1,
  so the extra square changes nothing. A SAME row for colour c needs
  this fact only on the constant assignment c. The operation calls the
  child only at the pair (c,c) there. [The proof](AdvDirectWitness.lean#L135)
  avoids a stronger and unnecessary claim about arbitrary SAME rows.
* [Syntax certificate](AdvDirectFragment.lean#L253). All types in both
  sides use just atom zero. Every subterm has order at most seven.
  This includes any intermediate redexes. The same bounds hold for the
  [witness family](AdvDirectFragment.lean#L276). Neither side nor these
  witnesses contain constants. Arbitrary solutions and pure witnesses
  give [the same solvability answer](AdvDirectFragment.lean#L292).
* [Printer](AdvDirectMachine.lean#L225). A finite program prints the
  unknown type, the full left side and the numeral. Each row binds
  the result of one call to the unknown. The three uses of an operation
  in its arithmetic test also share a single body.
* [Diagonal](AdvDirectMachine.lean#L262). For every proposed decider,
  the [machine construction](diagonal.md) gives a problem solvable
  exactly when the machine answers no. This also [rules out a
  recognizer for the negative instances](AdvDirectMachine.lean#L282).

## Scope

The input is an ordinary typed matching equation under βη conversion.
The word “order” counts a ground atom as one. The bound controls the
types of all subterms, but does not bound type size. This proof neither
claims optimal order nor settles whether a fixed bound on type size is
possible. The [one-call construction](numeral.md) preserves Church two
and raises the unknown's order to nine.
