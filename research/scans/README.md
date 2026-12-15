# Undecidability for one ground equation

**[Lean result](ScanMachine.lean).** No Turing machine correctly decides all positive simply typed βη matching problems, even with these input restrictions.

* There is one equation with ground result and one unknown of order five. The unknown can occur repeatedly. Its arity varies.
* Only one base type o occurs. The allowed input constants are a ground symbol a, a unary symbol c and a binary symbol p.
* The solution may use all the extra constants and atoms of [our syntax](../../formal/Syntax.lean). [Closing spare variables](../../formal/Search.lean) also covers open answers.

This gives a negative answer to [TLCA 21](https://tlca.di.unito.it/opltlca/opltlcasu28.html) under the [stated conventions](../problem.md). Atoms have order one. [Fourth-order decidability](../../formal/Fourth.lean) and the positive results under additional conditions remain valid. The [two numerical counterexamples](../../paper/audit.pdf) are independent of this proof. The [queue argument](../undecidability/diagonal.md) proves undecidability without using the reduction below.

## What is imported

The reduction from binary Post correspondence to matching systems is due to Takeshi Tsukada, [Undecidability of Fifth-Order βη-Matching](https://hexagonmath.org/pdf/2612.02069v1#page=1), Theorem 1.6. [Section 6.3](https://hexagonmath.org/pdf/2612.02069v1#page=48) describes the [Lean artifact](https://github.com/agent-tsukada/hom-lean). Its formalized theorem concerns systems. A single ground equation appears in [Corollary 1.7(iii)](https://hexagonmath.org/pdf/2612.02069v1#page=4). Here we verify that transfer to our exact problem and give a machine theorem on its bit encoding.

1. [HOM.PCP.reduction_correct](https://github.com/agent-tsukada/hom-lean/blob/main/Reduction.lean) equates a nonempty solution of a binary tile table with one closed term solving every compiled row. [HOM.Matching](https://github.com/agent-tsukada/hom-lean/blob/main/PaperSyntax.lean) records the unknown type by its parameters. Each row applies that term to closed arguments and asks for a or c a. The [source equality](https://github.com/agent-tsukada/hom-lean/blob/main/GroundConversion.lean) is inductive βη conversion. The natural number interpretation is complete at **closed ground type** in the source signature.
2. [The diagonal proof](https://github.com/agent-tsukada/hom-lean/blob/main/Computability/Diagonal.lean) rules out a finite WHILE program deciding binary PCP. [The simulator](https://github.com/agent-tsukada/hom-lean/blob/main/Computability/MachineSimulation.lean) implements halting runs of tape machines in this language. [Printing operations](https://github.com/agent-tsukada/hom-lean/blob/main/Computability/PCPPrinter.lean) implement the allocation and test rows.
3. We import the typed reduction directly. The proof needs no assumption about the transcription of formulas from the preprint and no step from Stirling's game.

## Why extra symbols cannot give a spurious solution

[ScanJoin](../../formal/ScanJoin.lean) packs each row L = R by putting `p L R` on the left and `p R R` on the right. Join these pairs by right-nested applications of p, ending at a. Equality of two such nodes implies equality of both children by comparing long normal forms. This holds for each fixed substitution, including one using p. The same unknown is shared across rows.

[Embed](ScanEmbed.lean) sends the source atom to atom zero and a and c to their designated constants. It commutes with renaming and substitution and preserves βη conversion. In the other direction, [collapse](ScanCollapse.lean) sends every base type to o. It fixes c and sends every other constant to a function ignoring all arguments and returning a. [A logical relation](ScanValues.lean) compares that syntax to one full interpretation of the original term. At ground type it gives equality of natural numbers. Evaluate **each already separated row** in that interpretation. The recovered term solves every row, by source ground completeness. This gives [equivalence of solvability](ScanRows.lean). A failing candidate can become successful under collapse, which is harmless in this direction.

[Matching.Scan.from_stated](ScanPost.lean) gives the exact mathematical statement with the binary words and tile indices exposed. [ScanSignature](ScanSignature.lean) checks all type and symbol restrictions syntactically.

## Why the translation is effective

[ScanSyntax](ScanSyntax.lean) prints the context, result type and both terms. It includes indices, binder types, atom names and typed constant identifiers. [ScanParse](ScanParse.lean) reconstructs intrinsically typed terms and [ScanBits](ScanBits.lean) proves the decoder is a left inverse on **all** problems.

In the [printer](ScanWrite.lean), a source row is one node followed by two printed terms. Drop that node and prepend the fixed application prefix for p to both terms together. Fold the resulting words into the left tree. [The targets](ScanPrintRows.lean) start with a and all remaining targets are c a. Their number follows from the same list. [Scan.effective](ScanEffective.lean) proves one finite program prints exactly the bits of the resulting equation, for every valid binary PCP table.

If a proposed [tape machine](https://github.com/agent-tsukada/hom-lean/blob/main/MachineDiagonal.lean) halts with the right answer on just these outputs, run that printer followed by its simulator. This decides PCP, a contradiction. [ScanMachine](ScanMachine.lean) proves the image restriction, the order-five restriction and the unrestricted statement. It also rules out deciding the language of bit strings. The image version imposes no behavior on invalid encodings.

## Why no computable width works

Count distinct free function variables in a subterm of a long solution, and take the maximum over subterms. The [checked lower bound](ScanShort.lean) is

```text
Live.ExistsWidth (instanceOf p) n  →  Short p n.
```

In words, **every** width-n solution of the compiled equation gives a nonempty match of at most n tiles in table p. The proof does not assume the solution is the canonical one built from a tile sequence.

* [Tsukada’s extraction](https://github.com/agent-tsukada/hom-lean/blob/main/Reduction.lean) uses symbolic evaluation of the recovered term. Along the initial chain of allocations number the physical positions from zero. Each position supplies four unary fields. A reader examines several words. The O word determines which of the earlier positions are active. Read off the active labels in allocation order and retain the tile starts.
* [Track the positions](ScanCharge.lean) by assigning each field variable the tag of its position. All four fields of one allocation get the same tag. At depth d, references below d in a field path must have their tags available. At a [ground body](ScanChargeTerms.lean) one may restrict the available tags to the image of the original free function variables there. Thus at most n distinct earlier positions can occur on this path. Extra constants cause no difficulty. We charge the original term during the symbolic evaluation, without claiming that collapsing it preserves long form.
* [A new allocation](ScanChargeHeads.lean) passes tag d to the continuation and advances the depth by one. This cannot supply any missing earlier tag. At the reader the bound for the O argument pays for the positions used. [The selected indices](ScanChargeRead.lean) form a filtered range without repetition, even when their labels repeat. Mapping to labels and dropping non-starts cannot increase their number.
* [A finite WHILE program](ScanBounded.lean) enumerates [exactly the nonempty sequences up to a given length](ScanBoundedSearch.lean) and [compares the two words](ScanBoundedWords.lean). Compose the equation printer, any proposed total estimate and this test. On solvable inputs the estimate would include a match. On unsolvable inputs the test always fails.

So [no tree-WHILE program](ScanNoWidth.lean) on the equation bits returning a unary natural can supply a sufficient width, even if required to halt only on the image of this reduction. On negative instances in that image **any number** is allowed, but the program must still return one. Each solvable instance has some finite witness. The proof needs no translation of [the bounded search](../../formal/Whole.lean) into machine code.

## One ordered group is enough

[Lean rules out a tape machine](ScanVisitMachine.lean) deciding simultaneous realization even with the following promise. The input is the literal list of Tsukada’s rows, in the source bit encoding. Every argument supplied to the unknown is closed. Open its leading lambdas to get a ground body with the parameters free. Each row now gives one static substitution for those parameters.

* **One fixed first row works for every marking.** Before the first ordinary head, its list of visits is a prefix of every row’s list, [including repetitions](ScanVisitOne.lean). In particular this holds for first visits after deduplication. The full list is one [maximal group](../../formal/TraceCutGroup.lean) relative to these trials, even for an unsolvable input. Two later rows need not be comparable.
* **Two trivial parts.** The first row asks for a. Every other row asks for c a. A constant answer works at width zero for the first row, and another constant answer works at width zero for the entire tail. [The difficulty is satisfying both parts with the same term](ScanVisitDemand.lean).
* **The exact width is preserved.** [Opening and closing the leading lambdas](ScanVisitWidth.lean) preserve existence at every width n, with no overhead. At a lambda the set of live variables is a subset of the body's. For any successful body the actual list satisfies [TraceCut.Sample](ScanVisitApply.lean) for the packed equation. Every demanded output belongs to its target pool. [Counting distinct right subtrees](ScanPool.lean) shows that the number of rows fits the key bound. The definition of Sample does not require these probes to be the particular witnesses chosen by Positive.finite_tests.

To prove the prefix assertion, [interpret ground terms as lists](ScanVisit.lean), with ordinary rigid heads returning the empty list and each mark prepending its label. Lift prefix to a logical relation on functions. The first row supplies the least possible state and reader. [Every allocator](ScanVisitCalls.lean) starts by calling its callback. The first row passes that callback the least state and four least fields. Thus [the entire first substitution](ScanVisitRows.lean) is related to every other one. The arguments to the callback in other rows can themselves reenter it. The proof puts no bound on these later visits.

### Estimators and machines

[An explicit diagonal construction](ScanVisitDiagonal.lean) builds a table depending on a proposed tree-WHILE estimator. A fixed program builds the self-application table, a printer presents it to the estimator, and a bounded search tests the returned number. Halt just when that search fails. On its own description, this program halts exactly when its table has a solution. So if the estimator returns a number there, the table is solvable and the shortest match exceeds that number.

[ScanVisitChallenge](ScanVisitChallenge.lean) allows the estimator to see either the entire system of rows or the packed equation. Both encodings include the demands. It does not receive a successful body. For a total estimator the challenge gives a solvable input violating the proposed width for a **single ordered sample**. Consequently [TraceCut.Bound](../../formal/TraceCutSuite.lean) fails at that width, independently of any threshold in the pasting theorem. The proof quantifies over fixed auxiliary programs whose existence is verified. It does not print out their potentially large descriptions.

[ScanTape](ScanTape.lean) keeps the complete final configuration of Tsukada’s simulator. It rules out an estimator using any effective numerical readout. The concrete unary convention counts consecutive twos immediately to the right of the head. The decision convention reads the symbol under the head. [ScanVisitMachine](ScanVisitMachine.lean) proves the result for raw rows. A machine that diverges on its challenge need not have a solvable challenge. The totality promise includes negative inputs.

## The two-sided search can run forever

[One fixed negative instance](limit.md) passes every stage of the relaxed search. [Lean proves](ScanLimitFailure.lean) that a single assignment in its target frame wins and satisfies every valid seed, yet no candidate denotes it. The diagonal supplies a program with a proved specification, without expanding the table or the equation.

[The stronger reduction](limit.md#undecidable-even-with-the-promise) preserves PCP solvability and produces systems passing every finite model test in the stated family. Even under this promise, [deciding simultaneous realization](ScanLimitDecision.lean) and [computing a sufficient width](ScanLimitEstimate.lean) are impossible. The input carries no witness to the promise. A width estimator must return a number even on promised negative cases.

## Reproduce

Use Python 3, curl and Lean 4.36.0. From the repository root run

```sh
python3 -B research/scans/check.py
```

The [script](check.py) downloads the upstream source archive and verifies a digest of all 175 Lean source files before using them. For offline replay give `--archive path/to/archive.tar.gz`. It compiles the required modules serially, compares [exact theorem dependencies](verified.json) and runs the pinned Lean kernel checker with `--fresh`. Only the three core axioms are allowed. The bridge treats warnings as errors. It isolates imports because the two projects both contain modules called Reduction and Reentry. The [main check](../../scripts/check.py) does not fetch the external source.

The snapshot is [agent-tsukada/hom-lean](https://github.com/agent-tsukada/hom-lean) at `c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0`, by Takeshi Tsukada, licensed [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). External source links above are for browsing. The pin and source digest control the replay. We verify the original sources before applying the [two compatibility edits](check.py#L57) below. ScanTape adapts the loop proof from Computability/MachineSimulation.lean to return the entire configuration. ScanLimitPrintRows and ScanLimitPrint adapt the Boolean templates and row printer in Computability/Templates.lean and Computability/PCPPrinter.lean to finite model values. We adapt the representation of source terms and output rows to the larger local language in separate modules. The proof of the single-equation machine theorem, encoding, parser and verification harness are local contributions.

### Lean 4.36 compatibility

In the temporary copy of `AsciiNotation.lean`, the `substIn` macro now passes
the right operand of `▸` as `e.raw`. The earlier `mkNullNode #[e.raw]` wrapper
causes an elaboration error in Lean 4.36.

In `Computability/Alphabet.lean`, only `atPos_eq` gives priority to
`instLawfulBEq`. This proves the Boolean equality law from decidable equality.
The new default goes through an order instance and adds `Classical.choice`
to two printer theorems. The theorem statement and proof text stay intact.

The checker verifies all 175 source files both before and after these edits.
[The record](verified.json) gives the original upstream digest and a separate
digest for the imported sources after this edit. Supply the original archive
for offline use.

### Second kernel

The optional [export check](check_export.py) uses the tools bundled with Lean 4.36.0. Run

```sh
python3 -B research/scans/check_export.py
```

The bundled `leanexport` exports the named theorems and their dependencies. The default Lean kernel and Nanoda check the same export. The script checks theorem names, the union of axioms and the declaration count. Both kernels share the elaboration and exporter. The per-theorem dependencies come from the separate Lean audit. For offline use, supply the hom-lean source archive with `--archive PATH`.

The [published transfer](https://github.com/mhenglein/TLCA-21-higher-order-matching/tree/9bfbcda847c7c73c1ef1414a26e0eefffa1bb7fa/research/scans) places ScanJoin in `research/scans/`. [The integrated version](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/f61efcc4986a70db92616b05c0e2bbc38b2219b5/formal/ScanJoin.lean) and this branch keep it in `formal/` for the main build. The replay uses one copy with the logical name `bridge/ScanJoin.lean` in either layout.

### Compare the two reductions

The [joint check](common/README.md) also reads the independent queue proof at `ad4242e` from local Git. The two bit formats agree after translation on all strings. The two hard input families have different type restrictions. Neither undecidability theorem depends on translating between the formats.
