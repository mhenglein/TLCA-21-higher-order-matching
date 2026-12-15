# One fifth-order unknown and Church two

**Yes for [issue 5](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/5).**
A finite binary queue controller can be compiled into one matching
equation. It has a solution precisely when the controller can run
from an empty queue to an accepting state with an empty queue.
The compilation, both implications and the tape-machine consequence
have [Lean proofs](QFMachine.lean#L37). See the
[paper](../../paper/queue-five.pdf), [LaTeX](../../paper/queue-five.tex),
[source bundle](../../paper/queue-five-source.zip),
[current verification](integration.md) and [worker checks](open_checks.md).
[Tsukada's earlier proof](https://hexagonmath.org/pdf/2612.02069v1#page=4)
uses binary Post correspondence. The queue reduction is independent.

For example, a controller may allow only **put 1, get 1** before
it accepts. The put binds two new names, one for the next state
and one for the bit. The get must refer to both. It binds one new
state name, which the stop uses. Changing the allowed get to 0
leaves all the same control edges but makes the equation unsolvable.
The [two four-state controllers](QFControls.lean) both give 57
occurrences of the same unknown. The fixed target has no information
about the controller.

## Exact statement

Use [the project syntax](../../formal/Syntax.lean) and
[simultaneous substitution](../../formal/Search.lean). The order
of an atom is one. Equality is alpha, beta and eta conversion.
For `M : Queue.Machine m`, let `P = equation M`, let h be the
number of final states, and write `o` for atom zero.

| Item | Bound or identity |
| --- | --- |
| Context | One unknown X of order exactly 5 |
| Arguments of X | 16m move operations, 4h stops, four unary fields and one binary tag |
| Rigid symbols on either side | None |
| Atoms in every subterm type | Only o |
| Common result type | `(o → o) → o → o`, order 3 |
| Right side | Exactly `λf x. f (f x)` |
| Occurrences of X on the printed left | `41 + 4m`, one per row |
| Maximum subterm order, left and right | 5 and 3, before reduction |
| Maximum subterm order of constructed solutions | 5, closed and pure |
| Order of subterms of a candidate in the converse | Unrestricted |

The arity and number of occurrences grow with the controller.
Counting the root type of the equation would miss the peak.
See [shape and pure_reduction](QFBounds.lean) and
[the two exact counts](QFOccurrences.lean).

The [two equivalences](QFEquation.lean) are
`Queue.acceptsQueue M ↔ Solvable P` and
`Queue.acceptsQueue M ↔ OpenSolvable P`. Both accept the full
supply of typed constants in substitutions. Open solutions may
use arbitrary extra parameters from a common finite context.
`pure_reduction` gives the same equivalence when every substituted
term must be closed, use only o, contain no constants and have peak
exactly five. In particular, forbidding all constants in solutions
does not affect any instance produced here.

For the [project prefix code](../undecidability/AdvQuote.lean#L441),
no deterministic tape machine decides solvability on all inputs
with the promise `Restricted` of [QFBounds](QFBounds.lean).
The promise includes the type, exact target, signature and input
peaks above. The exact occurrence count is a property of the
constructed instances. The contradiction uses only such instances.
[QFMachine](QFMachine.lean) also proves this for open solutions
and for the pure convention. It rules out a recognizer for the
negative closed instances on that promise. Its `tape_reduction`
gives the effective reduction from reaching the yes state of
any machine. The proof uses the project's own queue simulation
and [controller diagonal](../undecidability/AdvTape.lean).

## How the order drops

[The old protocol](README.md#the-interface-that-fails) delivers
closed registers. At order two these are projections. In the
new protocol a move can call its child with a constant function
`λz.y` while y is still open. It can also put a second call to
the same child inside that function. Closing those arguments in
advance loses the counting test. The child's parameters are
functions only. It gets no fresh ground endpoint.

* [Protocol](protocol.md) specifies the curried types, tests and
  Church product. Fields and tags have order two. A child binds
  these and returns ground, hence order three. A move accepts a
  child, hence order four. X accepts moves, hence order five.
* [Field extraction](fields.md) permits arbitrary nested operations
  and captures. Four independent paths are forced to agree on
  the same subsequence of moves. The [reference tests](extraction.md#4-references)
  then rule out names from discarded moves. They still permit
  nonempty **lists** of names at this stage.
* [The delimiter](word.md) separates the remaining references
  from the counts made while checking them. Reentry counts both
  total uses of a name and uses before the next name. Exactly one
  of each forces the order of use. Once the two lists of data
  agree in order, alternating put parity prevents several data
  names from passing as one get.
* [The printer](machine.md) uses only the finite table. The solution
  test never enters the printer.

## Why one body suffices for arbitrary terms

The logical relation in [QFWorld](QFWorld.lean) avoids imposing a
grammar on a solution. A context here records the available frames,
tags and ground variables. An interpretation gives them values
and chooses arbitrary operations on natural numbers with error
value 3. At ground type one [body](QFSource.lean) must give the
specified answer **simultaneously** in every interpretation. This
must still hold after changing the names in the context. At arrow
type require preservation of this property on arguments after
each change of names. This allows, in particular, fresh names.

Variables satisfy the relation by assumption and each constant
has the failing interpretation. Application uses the arrow clause.
A lambda extends the environment by the related argument. Thus
all typed terms preserve the relation. The supplied operations
satisfy it by opening a field with one new ground name, a reference
with two, and a child with new fields and tags but no new ground
name. Older names remain available throughout. On a get the second
potential fresh tag is unused. Consequently
[uniform_body](QFPorts.lean) supplies a single body for the
substituted X across every row and every call to a child.
This handles arbitrary redexes, unrelated types, constants, and
captured arguments.

[QFProduct](QFProduct.lean) justifies using ordinary numbers.
For a closed term of Church type numerical observations 0, 1, 2
are exact. In the project's [counter interpretation](../undecidability/AdvCounter.lean)
a missing numeral can only give 3 or more in the numerical
interpretation. A present numeral is recognized by conversion.
A product giving a positive numeral splits into numerical factors.
A right fold ending at two cannot give one. Thus two at the root
forces each row to give one. Conversely rows giving one multiply
back to two. These facts hold even when the replacing term uses
rigid constants. Open solutions can first be closed by substituting
the project's spare terms for all extra parameters.

## Executable correspondence

Use the namespace `Matching.Adversary.Five` and [QFRecover](QFRecover.lean).
The functions use the original four actions of
[Source.Log](../undecidability/AdvRun.lean). For a fixed controller,

* `compileLog M l` returns none exactly when the log fails the
  final-state test or the FIFO replay from empty to empty. Otherwise
  it returns a pure, typed solution. [byLog](QFScript.lean) tracks
  the pending tag names as the queue changes.
  [realizeScript](QFWitness.lean) binds precisely the listed operations.
* `recover M X` makes a separate evaluation of X. It stores a
  list as a number, using zero for empty and `4n + d + 1` to prefix
  action d to a tail coded n. A kept move restarts the child through
  its fresh a-field and prefixes the action. A skipped move gives
  the older answer unchanged. This evaluation adds no row or
  occurrence to the equation. It returns a valid log on **every**
  closed solution. `recoverOpen` has the corresponding guarantee
  for any open solution.
* `compile_valid` proves the round trip from any valid log through
  a solution to the **same** log. `log_image` characterizes the image
  of the closed solution set. A non-solution can also return a log.
  Use [testRows_iff](QFDelay.lean) to check a given closed assignment.
  This does not decide whether an assignment exists.

[Examples](../../experiments/queue_five/Recover.lean) cover a put
whose child ignores all its new variables, a nested move capturing
a ground argument, and open candidates with a peak of seven.

## Can a free parameter choose the recovered run?

**No, if the term solves the equation in its open context.**
[recover_open_same](QFStable.lean) proves this for every further
well-typed substitution of the parameters, including substitutions
into a new open context.

The choice of dummy values has a precise role. On the left close
the parameters with spares and use a second reader that doubles
the usual log codes. Zero still denotes the empty list. Prefixing
an action to 3 returns 3. On a doubled code it doubles the result
of ordinary prefixing. On the right close the parameters by any
terms and use the original reader. Relate values L and R when
`L = 3` or `L = 2R`. Lift the relation to functions by requiring that
related arguments give related results.

Each spare on the left is related to every right value of its
type. The stop and move operations preserve the relation. At a
move compare the calls on the identity field first. Prefixing
preserves the relation, so the constant fields for the outer calls
are again related. Induction on the given replacement now relates
the two results. Since the left closure solves the equation, both
readers applied **to that closure** see the same extracted plan.
The doubled result there is even, never 3. Thus the right result
under any closure must equal the original reading under the spare
closure. Composing with a final closure handles open substitutions.

The same file proves `testOpenRows_iff`. A given open substitution
solves the equation iff its spare closure passes the closed factor
test. For the reverse implication use the counter interpretation.
A spare evaluates to the missing value at its result atom and can
therefore be compared with any value assigned to that parameter.
If the counter recognizes a numeral after closing, the open term
denotes that exact iterate for every assignment in the project's
normalization model. This gives conversion before closing.
No spare appears in the printed input or in a constructed witness.

The [mixed-path example](../../experiments/queue_five/Recover.lean)
replaces a tag t by `λl r. t l (t (z l r) r)` with z free.
Instantiating z with the two projections changes the normal form.
Both instances and the open substitution itself give the forced
pair. A bare variable of the unknown's type can have
two solving instances with different logs. That particular variable
fails the open test even when the problem has many solutions.

## Scope

This work uses the local queue proof and local computability argument
only. The [older obstruction](README.md) still applies to its
closed supplies. The independent fifth-order result uses a different
interface and score. There is no arity bound independent of the
controller. For a single occurrence in long normal form, the
[separate decision proof](../once_five/rigid/RigidSix.lean#L61)
covers unknowns through order six. The order-five queue result
uses many occurrences.

One next question is how many structural rows are essential.
The proof already avoids using the four Count rows for extraction.
The printed family here keeps the full list, for comparison with
the original experiments.
