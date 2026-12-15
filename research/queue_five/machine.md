# Computability

The [formal compiler](QFMachine.lean) prints the actual typed
[equation](protocol.md). It uses the project's controller diagonal
as the source of undecidability.

## The checked compiler

1. [QFTable](QFTable.lean) and [QFSelect](QFSelect.lean) build the
   finite lists and choose the templates from a controller table.
   A state lookup only needs the original state number. Equality
   of augmented states also compares both bits.
2. [QFEncode](QFEncode.lean) identifies the output tree with
   `Run.Print.encode` applied to the typed problem, including the
   unknown's type. The unknown has level 0. Under f and x at
   levels 1 and 2 the closed templates start at level 3. Products
   and the last factor start at level 1. The right side starts
   at level 0.
3. [print_equation](QFPrinter.lean) gives a single finite tree
   program computing `Run.output (equation c.machine)` on every
   `Run.controllerCode c`. It uses the shared callback form of
   the word test, with one occurrence of X per row. Output is a
   binary prefix word encoding the whole tree. See also the
   existing [decoder and injectivity proof](../undecidability/AdvDecode.lean#L352).
   The latter is separate from this build.
4. Instantiate [Compiler](../undecidability/AdvTape.lean#L296)
   with that program, [the promise](QFBounds.lean) and
   [the equivalence](QFEquation.lean). For any deterministic tape
   machine D, `Compiler.reduction` supplies a computable map on
   input words. It simulates D reaching yes, translates the tree
   program to a queue, preloads the encoded input, and composes
   with the matching printer. The resulting problem is solvable
   exactly when D reaches yes.
5. For a decision procedure the diagonal `Compiler.self D false`
   supplies one promised problem P with
   `Stops D (output P) false ↔ Solvable P`. A correct total decision
   on that P gives a contradiction. For a recognizer accepting
   exactly the negative instances, use true instead. No behavior
   on malformed inputs is used. The corresponding compiler instances
   for open and pure solutions use the same printer.

## Ordinary construction

Read the [controller table](../undecidability/AdvLoad.lean#L234).
Enumerate the state numbers in order, then the parity pairs in
lexicographic order. For each state and parity pair list put 0,
put 1, get 0 and get 1. Append the available stops in the same
state order. Emit the corresponding curried type Y and the row
terms by finite loops. Each operation refers to a finite list of
expected and bound colours obtained from that table entry and
the parity update. A row only needs equality comparisons, a sort
test and finite choices of templates. The path rows use projection
order L then R. The fields are ordered a,g,d,s. Use that order and
lexicographic order for the pair rows, then the three aggregate
word rows, the state colours as above and the four data colours.
Every helper expands by substitution or a finite list fold.
For example Bind uses four textual copies of the local call
template in its displayed expansion. No use depends on whether
the controller will accept.

Output one entry for Y in the context of unknowns, result type C,
the right fold of the rows with final two, and the numeral two.
Use atom zero. Each expansion uses fresh binders. A stack of
binder indices suffices to emit variables by level as in the
[project encoding](../undecidability/AdvQuote.lean#L48). These
finite string and tree operations are tape computable. A complete
run of the printing algorithm on a valid code therefore halts.
The distinction between the syntax of the equation and the form
of a solving term is important. The printer never searches for
a run.

## An alternative source-only diagonal

The first argument predates the formal printer. For this alternative
use [Compiler.self](../undecidability/AdvTape.lean#L319)
on controllers themselves. Take the identity as build, the always
true promise, queue acceptance as yes and the word code
`frame (bits (controllerCode c))`. The printer for this identity
instance is [Builds.input](../undecidability/AdvCompute.lean#L42)
followed by [Builds.frame_bits](../undecidability/AdvCompute.lean#L734).
This avoids assuming a formal printer theorem for the new
lambda terms. The valid framed codes have a computable inverse.
Remove the outer frame, and for a nonempty tree word decode the
first frame as the left child and unescape the rest for the right
child. An empty tree word denotes a leaf. See the [code
definitions](../undecidability/AdvRun.lean#L277).

If there were a tape decider for the indicated matching instances,
decode the controller on this valid input, print the equation and
run the decider. The [pure witness](protocol.md#a-pure-witness)
and [converse](extraction.md) give a decider for queue acceptance.
Compiler.self with the negative halting state supplies a valid
controller that accepts exactly when this last machine says no.
The contradiction is independent of its behavior off the promise.
The same argument using the positive halting state rules out a
recognizer of all negative instances that accepts no positive ones.
The answer on this family is unchanged by allowing extra constants
or parameters, or by requiring a pure solution whose subterm
orders are at most five.
