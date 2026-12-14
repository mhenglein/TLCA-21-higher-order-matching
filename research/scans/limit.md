# A permanent failure of the two-sided search

[Theorem](ScanLimitFailure.lean) · [Diagonal](ScanLimitDiverge.lean) · [Matching reduction](README.md) · [Replay](README.md#reproduce)

**One unsolvable fifth-order problem q satisfies `OneWorld.stage q k = none` for every k.** In the finite target model one fixed assignment gives each row the required value and wins the packed equation before readback. It passes every valid seed. No actual substitution denotes it. This refutes [LimitTest.Suffices](../../formal/LimitTest.lean) for q. The function `LimitTest.solve` takes a proof of that condition as an argument. It is the [unconditional stages](../../formal/OneWorld.lean) that return no verdict.

The table has the form `selfCards d.write` for a finite WHILE program d. The proof supplies d existentially and specifies its halting behavior. It does not list the tiles or exhibit a small equation. No evaluation of this large instance is used as evidence.

## A uniform family of finite tests

Fix a binary PCP table p and use [Tsukada’s system](https://github.com/agent-tsukada/hom-lean/blob/main/Reduction.lean) of rows. For each test choose

* a nonempty finite carrier C for the base type, with arbitrary interpretations for a and c,
* a nonempty finite set J of positions and a monoid of reindexings of J,
* a relation on columns J → C closed under those reindexings.

[Extend the relation to higher types](ScanLimitSeed.lean). A column f of functions qualifies if, for every allowed reindexing r and every qualifying input column x, the column sending j to f(r(j))(x(j)) qualifies. A test passes if **one value** for the unknown has a qualifying constant column and gives the required semantic equality on every row. We use all functions between finite sets. The value need not be denoted by a term. Write `Full` for passing every test. At this point the value may vary with the test.

Every PCP solution gives [a pure term](https://github.com/agent-tsukada/hom-lean/blob/main/NormalForms.lean) for the system. [The induction on pure terms](ScanLimitModelPure.lean) works without a closure requirement on the interpretations of constants. The row equalities follow by βη soundness for each interpretation. Thus a PCP solution implies Full.

Conversely, suppose Full and consider a valid native seed. Use the actual target carrier and the seed's [restriction to atom zero](ScanLimitModelSeed.lean). All argument types of the compiled system use just this atom. Satisfaction of the separate rows implies [the packed equality](ScanLimitModel.lean) by congruence, for any interpretation of the binary constructor. Hence the seed cannot refute the input.

We get more. Use [the packing of all tests of bounded arity](../../formal/Packing.lean) for each budget. The sets of successful assignments retained at these budgets decrease inside the same finite environment table. [One assignment](ScanLimitDivergeTuple.lean) therefore satisfies the original row equalities and survives every budget. This is the fixed assignment in the theorem. The argument fixes the target frame here and does not assert that the same value works in unrelated carriers.

## Why failure of Full is recognizable

[One WHILE program](ScanLimitProgram.lean) tests any two given sizes. [The equivalence](ScanLimitFinite.lean) quantifies over all such sizes. In particular, the proof does not assume a computability theorem about arbitrary Lean functions.

1. [Number a finite carrier](ScanLimitSize.lean) by consecutive integers. [Represent functions by complete graphs](ScanLimitTable.lean) and [enumerate all graphs](ScanLimitMapRows.lean) by updating one key at a time. Repeated keys get the same value. A [tree traversal](ScanLimitTree.lean) and a bit comparison implement equality.
2. [Check the monoid and stability](ScanLimitLegal.lean). For a type, store its list of values together with a table of which columns qualify. [Construct the table for an arrow](ScanLimitArrow.lean) from the two input tables. [Iterate](ScanLimitFamily.lean) once per allocator, so the number of arguments need not be fixed in advance.
3. [Evaluate each closed argument template](ScanLimitEval.lean) in the finite interpretation. The [printer](ScanLimitPrint.lean) produces sequences of values in place of sequences of syntax trees. [Apply one function](ScanLimitRows.lean) on every row by successive lookups. [Enumerate all choices](ScanLimitFit.lean) of the interpretations of the two symbols and of the semantic answer.
4. [Search increasing squares](ScanLimitDivergeSquare.lean) of the two size indices, starting at zero. [The loop](ScanLimitDivergeLoop.lean) halts exactly when a finite test fails. There is no efficiency claim.

## Self-application

The program d on input x applies this search to the system for Tsukada's self-application table on x. On its own description, [the table has a solution exactly if d halts](https://github.com/agent-tsukada/hom-lean/blob/main/Computability/Diagonal.lean). By the [verified halting specification](ScanLimitDivergeProgram.lean), this is equivalent to failure of Full. But a solution implies Full. Consequently this one table is unsolvable and satisfies Full.

[The same equation](ScanLimitFailure.lean) has the single-group property. All finite tests here refer to the particular logical relations just defined. The proof makes no assertion about arbitrary mathematical tests of an instance.

## Undecidable even with the promise

Suppose an algorithm may assume that the supplied system passes **every** test in Full. It still cannot decide whether one term realizes all the rows. Nor can it compute a sufficient live width. The promise comes with no proof, no semantic assignment and no bound.

[The reduction](ScanLimitPromise.lean) works more generally. Fix any uniformly effective sequence of Boolean tests on PCP tables that accept every solvable table at every stage. We reduce arbitrary PCP to PCP on tables passing all those tests. The sequence must be fixed before constructing the reduction.

1. For any program d and original table p, [build a new table](ScanLimitParameter.lean) whose solution means that d halts on the pair consisting of its own program text and p. This construction uses the universal interpreter and does not run d.
2. Choose d to count upwards from zero. At stage n, stop if p has a nonempty match of length at most n, or if test n rejects the **new** table. The input supplies all the information needed to rebuild that table. One program d works for every p.
3. A rejection would force the program to halt, giving a match in the new table and contradicting soundness of that very test. So every output passes every test. The only possible reason to halt is a match in p, and any such match suffices.

Take test n to be the conjunction of the model tests at all pairs of size indices below n. The theorem `promised` now gives an effective map preserving solvability in both directions with image inside Full. [The machine theorems](ScanLimitDecision.lean) cover the raw ordered group and the packed equation. For the native equation, `Assured` requires the fifth-order signature, no rejection by any OneWorld budget and one common assignment winning before readback, reading correctly and passing all valid seeds. Full implies this promise on compiled systems.

[The width argument](ScanLimitEstimate.lean) bounds a match in the **new** table. That suffices to decide the old table by the equivalence just proved. A proposed estimator must return a number on every promised input including the negative ones. Whatever number it chooses there, `hard_full` supplies a solvable fully passing system where a single ordered sample needs more width than estimated. The estimator may see either the raw rows or the packed equation. A procedure that halts only on solvable inputs is outside this result.
