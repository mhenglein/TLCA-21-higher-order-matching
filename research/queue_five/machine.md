# Computability

This is an ordinary effectiveness argument for [the equation](protocol.md).
It uses only the project's controller diagonal as a source of
undecidability.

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

For precision, use [Compiler.self](../undecidability/AdvTape.lean#L319)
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
