# Compare the two endpoints

15 December 2026. Keep C208 and the original checker scripts unchanged.
Use only the import closure of FixedOnce and our decision results.
Check that their occurrence predicates and solvability statements agree.
Call the pure target Church one. Prove in one Lean environment that
every instance below seven is decidable by the supplied Boolean function
and that no machine decides the specified class at seven. Record that
the positive side concerns typed syntax.

Also normalize the generated left side and prove that the maximum order
of a subterm is exactly seven. This uses the existing typed decoder, the
subformula property and an explicit proof that normalization introduces
no constants. Separate this typed transformation from the earlier
bit-level printer. Use the pinned proof of Tsukada and the local imports
without editing either. Audit both endpoints and replay one fresh build.

## Stronger check on the actual bit printer

Read back the syntax of the pinned queries. Test all 32 fixed templates
and the five compiled constraint shapes for a bound on every subterm of
each argument. These templates depend on an arbitrary label type.
Split on the finitely many Boolean observations of the current label.
Use induction on the supplied alphabet to cover all the arguments of
a row. Transfer the bound through abstraction, the product and the
one-call wrapper. Combine it with the old machine printer and the new
normalized bound. This would cover the input redexes too.

## Optional stronger site count

Use a separate marker for each original occurrence in a body. Number
the variables in traversal order. Reuse the semantic support argument
and the price gap for simultaneous replacement. Count the fresh labels
of the minimum directly, with no order hypothesis. This would check
the stronger site lemma of the ordinary proof in Lean.
