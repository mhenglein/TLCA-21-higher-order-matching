# Route for checking the reduction

This log preserves the investigation order. The [final result](result.md)
and [verification record](open_checks.md) give the completed scope.

The first ordinary proof and finite tests are at
[7b13a04](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/7b13a04c49697aa4cb7250ded44876be209f317f).
The key risk is the inference from the rows to a single chain when
an argument captures an endpoint. Check this first. The intended
formal argument below can avoid the general tandem duplication
lemma. Keep the mathematical statement and printed rows unchanged.

1. Use a language of long ground bodies with named frames, tags,
   ground ends, rigid failures and operations. Move children bind
   only fields and tags. Other arguments bind ground ends and can
   use arbitrary operations and captured names. Interpret it over
   arbitrary ground types. Prove a relation lemma for this evaluator.
2. For a field argument run Copy with internal stops set to failure,
   over words recording old letters and optional ground ends.
   A successful symbolic word speaks for all actual Copy evaluations
   and for the first field in a pair. Compare Charge to a Boolean
   test of reachability with stops marked false. Compare First to
   the test of the leading letter with stops marked true.
   The step comparison uses the two calls to the same child.
3. On the spine, require Charge and First. Compute an open Copy word
   of live letters with a successful first letter. If that word has
   length one, inductively extract a path and the individual
   singleton arguments feeding it. Compare fields by Pairs, check
   the direct syntax walk, and derive the joint path. Project and
   check the two tag paths and their scope.
4. Relate the remaining evaluations to the open word computation.
   Prove the prefix, suffix count, order criterion and extraction of
   a controller run from lists with colours. Check the usual literal
   positive direction.
5. Link these results to the project's actual typed syntax and
   semantics where possible. Read back the hypotheses, audit axioms
   and replay from fresh objects. Keep explicit any ordinary bridges,
   especially for the effective printer and diagonal. No declared
   proof coverage follows from this plan alone.

## Typed equation

Steps 1-4 now have a Lean endpoint in `QFEquiv.body_equivalence`
(module and theorem name). The reverse direction of step 5 uses
a logical relation on variable contexts in `QFWorld`. At ground
type it requires a **single** body working for every interpretation
of the ports and every assignment of the named variables. At arrow
types it permits extensions of the variable context. This opens a
field with an extra end, a reference with two, and a child with
fields and tags but no ends. `QFPorts.uniform_body` applies the
result to *any* typed closed substitution. `Matching.open_iff`
covers open ones. The forward direction (`QFWitness.render_closed`)
types a literal script. A get only binds one tag. Agreement at the
unused second slot is never assumed.

`QFProduct` uses the existing counter model to justify the numerical
error value and right fold. `QFTemplates` abstracts f and x on each
fixed template and specializes them in the row. `QFCalls` passes
the unary marker to a callback of order three. Both forms are
finite ways of sharing the expressions in [protocol.md](protocol.md).
`QFEquation.reduction` relates the original `Queue.acceptsQueue` to
`Matching.Solvable`. `QFBounds` checks every subterm, including
unreduced helper redexes.

## Extending the check to effectiveness

Use the existing `Run.Print.encode` and `Run.output`. Read the state
table with the finite programs of `AdvCompute`. Print four augmented
states per entry. For each row print the template applications at
levels one and two, then assemble the typed left side by folding
over the ports and over the rows. Use only finite choices between
fixed closed templates. Prove agreement with the actual typed
terms before using `Run.Compiler` and the project's tape diagonal.
Check the output signature and occurrence counts separately.
Record actual checks and their limits in the evidence record.

## Direct extraction of the log

Strengthen the controller part of the proof to preserve the actual
list of puts and gets. State its validity using `Source.drive` and
`Source.replay` and recover `Queue.Runs` by `Source.runs_log`.
Use one additional **external evaluation** of a proposed replacement
in the natural-number model. At a retained move the a field restarts
its child and prefixes the action to the result. At a skipped move
the result is unchanged. This uses the uniform interpretation theorem
and does not add a row or a call to the equation. Encode the four
actions as digits in a natural number. Decode the log and check the
actual initial state and empty queue, even for replacements with
extra parameters. This construction should work without a search
for a run. Recheck the affected proofs and the complete theorem list.

Make the literal script renderer return an actual typed term, while
retaining its semantic theorem. Test the constructed witnesses by
executing the matching checker and reading their recovered logs.
Include a term that uses an older frame so that raw syntactic moves
differ from the returned log.

The strict normalizer in the experiment reached the 18-second CPU
limit on both product and separate rows. On a 60-second retry with
progress output, the older-frame checks and recovery of both logs
finished. Normalization of the closed pair rows was still in progress.
Keep those runs inconclusive. To avoid evaluating discarded arguments,
delay each application argument. Prove agreement with `Matching.nf`
on every typed term. Use the resulting checker on whole products.

The delayed checker passed both products. Two additional bad terms
(`X` itself rigid and a captured endpoint passed to the fresh g)
reached the interpreter stack limit when trying to print the entire
normal form. The evaluations were inconclusive. For closed terms
`testRows_iff` proves exact equivalence with checking each factor for
one. Use this method on the negative examples. Keep whole-product
normalization for all the positives, including the open ones.

## Reconstructing a solution from an arbitrary accepting log

Keep the executable result for typed scripts. Replace the existential
construction of a script by a function of the original action list.
Under a put, raise the pending names and append the new data name.
Under a get, use and remove the first name. Prove that the numbered
and named queues agree. The existing proof for `Fits` then supplies
scope. Require both controller acceptance and replay from empty to
empty. Prove that recovery returns this exact input log. Check failures
on shifted bits, impossible gets, unconsumed puts and nonfinal states.

## Dependence on the closing substitution

Test whether changing the closing substitution can change the log
of an open solution. Compare the reader on the right with an auxiliary
reader on the left that doubles all log codes. Keep 3 for error.
Relate numbers when the left is 3 or twice the right. A dead value
on the left is then compatible with arbitrary values on the right.
Prove preservation at every type and by the ports. A solving term
gives an even answer on the left by the uniform body and the recovered
plan, so every closure on the right must give the same log. Try a
candidate that fails matching and can change its log as a control.

Also check the converse for the chosen spare terms. A spare has the
missing value in the existing counter model. Compare that value with
an arbitrary interpretation of the corresponding free variable.
If the closed term yields a numeral, the original open term must yield
the same numeral. This makes the factor test exact for a particular
open assignment as well.
