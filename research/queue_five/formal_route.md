# Route for checking the proposed reduction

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
