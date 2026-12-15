# Independent audit of Tsukada's fifth-order matching proof

15 December 2026 · [scope](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/3#issuecomment-7728828279) · [first reading](first-reading.md) · [commands and evidence](checks.md) · [41 theorem closures](closures.json)

I found no counterexample or missing hypothesis in the checked reductions.
The simplest distinction is the one-tile input (0,1). A proposed term passes
44 of 45 equations. The one failure matters because a solution must be a
single term that passes **all** rows. Different constant functions could
solve the rows separately.

| Question | Verdict |
| --- | --- |
| What does upstream prove? | **Pass.** No tape machine decides the simultaneous problem of [Definition 1.5](https://hexagonmath.org/pdf/2612.02069v1#page=4), even if required to answer only on generated instances. |
| Can the proof be checked afresh? | **Pass.** Clean 4.34.1 build and empty-environment kernel replay of both main entry points. See [checks](checks.md) for the wider replay and independent export. |
| Does this agree with the paper? | **Supported for Theorem 1.6.** The transcribed trees are related to the typed compiler by Lean. Comparing the printed paper with those trees remains an external check. |
| Does the project reach one equation? | **Pass, separately.** The local compiler gives one ground equation with a binary constructor. Extra sorts and constants in a witness cannot introduce false positives. |

I used the [problem list](https://tlca.di.unito.it/opltlca/opltlcasu28.html)
and [paper v1](https://hexagonmath.org/pdf/2612.02069v1) first. I committed
the [reconstruction](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/2adad64f9c5924b128dfb928f215b1e14c6e2b92)
before opening the proof bodies or transfer. The scope here is the
[pinned upstream tree](https://github.com/agent-tsukada/hom-lean/tree/c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0) and local C184-C185 at
[2383660](https://github.com/mhenglein/TLCA-21-higher-order-matching/tree/2383660b3492d17202fb7bb29f25ed88eeb00b0e).
The paths below link to those sources. The local extensions on issue #3
and the independent queue proof are outside this review.

## What the statements say

[HOM.Theorem16.reduction](https://github.com/agent-tsukada/hom-lean/blob/c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0/Theorem16.lean#L15) is an equivalence.
For every list of tiles, it equates existence of a nonempty matching list
of indices with existence of one typed, closed syntax tree satisfying
every generated equation by βη conversion. Its right side uses literal
substitution. Read it together with `instance_specification`, which
proves validity, the type, the count and the exact ordered targets, and
`undecidable_on_outputs`, which supplies the negative machine statement.
The latter has its own proof path through the typed theorem.

* [PCP.Solution](https://github.com/agent-tsukada/hom-lean/blob/c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0/PCP.lean#L5) uses a head bit and a tail for each
  word. Each index has type `Fin P.length`. Repetitions and duplicate tiles
  are legal. The empty index list is explicitly excluded. An empty table is
  legal and unsolvable. [PCP.empty_unsolvable and shorter_unsolvable](https://github.com/agent-tsukada/hom-lean/blob/c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0/PaperInstance.lean#L29)
  also rule out solutions of the corresponding systems.
* [Matching.Solvable](https://github.com/agent-tsukada/hom-lean/blob/c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0/PaperSyntax.lean#L7) puts the existential
  outside the row quantifier. The input spine is a list of closed terms
  with the declared argument types. The target bit selects a or c(a).
  [ValidRow and Valid](https://github.com/agent-tsukada/hom-lean/blob/c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0/SurfaceProblem.lean#L10) enforce the head,
  all arguments and literal targets. `valid_exact` recovers the typed
  representation. `Judgment.Solvable` alone does not impose this grammar.
  `literalSystem_valid` supplies it here. The bit language explicitly
  conjoins validity. An empty system of order five is legal and has the
  constant-a solution. It is never produced from a PCP table.
* [Order](https://github.com/agent-tsukada/hom-lean/blob/c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0/TypedSpines.lean#L70) starts at one. The unknown takes
  a ternary ground selector, m allocators and a reader. Each allocator
  accepts a selector and a callback that takes a selector and four unary
  functions. Hence the callback has order three, an allocator four,
  the unknown five. There are always at least three labels. With d twice
  the total input word length and t tiles, m = 3 + d. Arity is 5 + d.
  There are 42 + d - t equations, the first targeting a and all others c(a).
  Order bounds the unknown. It does not fix its type, internal arities
  or the number of equations. Ground order zero would give four.
* [Surface.Judgment.BetaEta](https://github.com/agent-tsukada/hom-lean/blob/c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0/SurfaceJudgment.lean#L8) has
  reflexivity, symmetry, transitivity, two congruences, β and η.
  Under a binder, substitution fixes index zero and shifts the terms
  substituted for older indices. η weakens the function before applying
  it to the new variable. `conversion_exact` relates this to intrinsic
  [GroundConversion.Eqv](https://github.com/agent-tsukada/hom-lean/blob/c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0/GroundConversion.lean#L98).
  [sound, fundamental and at_ground](https://github.com/agent-tsukada/hom-lean/blob/c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0/GroundConversion.lean#L127)
  justify comparing values with numerals at **closed ground type over a,c**.
  The reverse implication uses a logical relation. Nothing needs all
  semantic functions to be expressible, or equality in a finite model
  to imply higher-type conversion.

## How the two reductions compose

The following is my reading of the argument. The named implications are
also checked Lean declarations. [Manuscript.orderInput_correct](https://github.com/agent-tsukada/hom-lean/blob/c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0/Manuscript/Instance.lean#L135),
[order_reduction_correct and literal_factorization](https://github.com/agent-tsukada/hom-lean/blob/c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0/Manuscript/OrderSystem.lean#L15)
connect both intermediate problems and identify the final tree.
The main proof takes the direct route through
[HOM.Manuscript.literal_reduction_correct](https://github.com/agent-tsukada/hom-lean/blob/c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0/Manuscript/Reduction.lean#L21),
`literalSystem_eq`, `Judgment.solvable_exact`, `Surface.write_iff` and
[HOM.PCP.reduction_correct](https://github.com/agent-tsukada/hom-lean/blob/c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0/Reduction.lean#L80).

### Binary PCP and two orders

[The constraints](https://github.com/agent-tsukada/hom-lean/blob/c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0/PCP.lean#L24) separate each bit with a leading
marker. For example, indices [0,1] in (0,01),(10,0) spell 010 on both
tracks. The source spells #0#1#0. Put the source first, then complete
tile blocks. Visit each source position followed by its upper and lower
offsets. The two tracks can cross tile boundaries at different times.
[Encoding](https://github.com/agent-tsukada/hom-lean/blob/c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0/Encoding.lean#L128) supplies a model and then a
canonical term satisfying all rows.

Conversely, [BiOrder](https://github.com/agent-tsukada/hom-lean/blob/c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0/Chain.lean#L8) requires a nonempty
duplicate-free list and a permutation. All relevant positions are in
the list. Thus `idxOf` cannot exploit a missing position. The first visit
is a source. [Factorization](https://github.com/agent-tsukada/hom-lean/blob/c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0/Factorization.lean#L55) uses the
physical successor and end conditions to force a source prefix and
at least one complete tile block. A tile cannot lead back to a source,
and a source cannot end the list. For an empty table this is impossible.

[model_partition](https://github.com/agent-tsukada/hom-lean/blob/c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0/Decoding.lean#L83) extracts a track entry
after each source and before **every physically later source** in visit
order. This forces source order. At the last source that upper cutoff
is vacuous, but existence on both tracks still applies. Each track
respects physical order, so each gap contributes a contiguous nonempty
segment of that track. Gap exclusion forces every letter in the segment
to equal the source letter. Adjacent separated letters differ, including
across joins. Each segment therefore has length one. Erasing separators
recovers the two equal concatenations for the very same block indices.
`matching_factor` and `spelling_starts` justify the executable extraction.

### Two orders and matching

[The five tests](https://github.com/agent-tsukada/hom-lean/blob/c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0/Queries.lean#L126) cover the first visit,
physical successor with an endpoint flag, order on selected labels,
existence in a gap and absence from a gap. For gaps, the tested labels
must be among the cut labels and candidates must be disjoint from cuts.
`PCP.wellFormed` supplies these conditions. [atom_test and canonical_models](https://github.com/agent-tsukada/hom-lean/blob/c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0/Canonical.lean#L20)
give both directions on canonical terms and discharge the base rows.
[constraints_reduction](https://github.com/agent-tsukada/hom-lean/blob/c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0/Reduction.lean#L31) needs a nonempty
covering alphabet, a fallback label and well-formed atoms. The three
source labels, all tile offsets and a source separator supply these even
at t = 0. The [numbered version](https://github.com/agent-tsukada/hom-lean/blob/c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0/PaperOrders.lean) uses
positive size and a permutation of the full interval.

The main reverse risk is an arbitrary term that behaves differently on
different rows. I traced these dependencies of `HOM.candidate_model`.

1. [support_from_eleven and links_from_twenty_seven](https://github.com/agent-tsukada/hom-lean/blob/c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0/FirstCalibration.lean#L21)
   start from any closed, typed term. Two shape tests expose the calls
   and reader. Scrub and four word tests expose paths. Four directed
   ring tests enforce common support. Nine state tests, six wrapper
   tests and the payment test recover a state chain covering that support.
   Classical choice selects paths in the argument. The computed decoder
   reads the active word from the term.
2. [forwarded_semantics](https://github.com/agent-tsukada/hom-lean/blob/c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0/ChainExtraction.lean#L50) compares
   callbacks at active sites for **all** states and slots. At an inactive
   site the forwarding property supplies slots at the unchanged state.
   No active path can read that site. This deals with callback re-entry
   without assuming callbacks are used only once.
3. [Admissible](https://github.com/agent-tsukada/hom-lean/blob/c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0/QueryFragment.lean#L7) combines forwarding with
   [a syntactic restriction](https://github.com/agent-tsukada/hom-lean/blob/c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0/TwoValued.lean#L57) allowing c only
   in c(a). In the monotone Boolean model the unary maps pass, always
   reject or always accept. Their compositions only need first occurrences.
   Successor on arbitrary naturals would invalidate this step.
   `Atom.admissible` checks every generated constraint.
4. [base_extraction_data](https://github.com/agent-tsukada/hom-lean/blob/c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0/FinalCalibration.lean#L77) applies the
   last five tests to require nonemptiness, two physical orders and both
   directions of visit-order agreement. It chooses one structure before
   quantifying over admissible queries. This is agreement on tests.
   It neither forces unique syntax nor identifies the term on all inputs.

[PCP.extract_correct](https://github.com/agent-tsukada/hom-lean/blob/c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0/Reduction.lean#L67) uses that one model
and reads tile starts. [decode_exact, decode_correct and witness_tree](https://github.com/agent-tsukada/hom-lean/blob/c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0/Manuscript/Reduction.lean#L32)
check the candidate and recover indices, including the original indices
for a constructed witness. `HOM.Theorem16.pure_normal_solution` guarantees
a pure β-normal witness on positive instances. The equations still use
a and c. Arbitrary solutions need not be pure.

## Where undecidability enters

An equivalence alone would leave a computability gap. The checked
dependency path from [HOM.Theorem16.undecidable_on_outputs](https://github.com/agent-tsukada/hom-lean/blob/c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0/Theorem16.lean#L115)
uses `literalSystem_eq` and `HOM.Undecidability.no_machine_on_image`.
It does not derive undecidability just by invoking `Theorem16.reduction`.

1. [Code and Eval](https://github.com/agent-tsukada/hom-lean/blob/c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0/Computability/Programs.lean#L25) specify
   finite tree programs and finite evaluations. Nil is false, pairs are
   true. `Eval.unique` makes answers deterministic. `Effective` quantifies
   over one program before all inputs. [Universal.universal](https://github.com/agent-tsukada/hom-lean/blob/c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0/Computability/Universal.lean#L126)
   gives the halting equivalence on actual encoded programs.
2. [ProgramCards.halts_cards](https://github.com/agent-tsukada/hom-lean/blob/c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0/Computability/ProgramCards.lean)
   compiles a program with its result cleared through stacks, registers
   and tape operations. `run_iff` checks both directions.
   [Histories.correct](https://github.com/agent-tsukada/hom-lean/blob/c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0/Computability/Histories.lean#L71)
   connects pointed rules, rows and binary cards. For a fixed interpreter,
   `effective_cards` constructs the table from the input.
3. [Diagonal.no_pcp_program](https://github.com/agent-tsukada/hom-lean/blob/c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0/Computability/Diagonal.lean#L41)
   feeds the interpreter the same description as program and input.
   A hypothesized decider followed by `reverseAnswer` spins on yes and
   terminates on no. On that composite program's own description,
   `self_iff` forces the opposite result. No PCP oracle or external
   undecidability premise occurs here.
4. [PCPPrinter.effective](https://github.com/agent-tsukada/hom-lean/blob/c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0/Computability/PCPPrinter.lean) prints
   actual matching bits from the PCP tree data. `Diagonal.no_program`
   composes that printer with an alleged decider and uses
   `PCP.reduction_correct`. It works on the image, without an inverse
   from matching syntax to tiles.
5. [Program and Finishes](https://github.com/agent-tsukada/hom-lean/blob/c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0/MachineDiagonal.lean#L9) quantify over
   a nonempty finite state space and any finite number of extra symbols.
   [The deterministic tape](https://github.com/agent-tsukada/hom-lean/blob/c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0/TapeMachine.lean#L9) is unbounded in
   both directions. State zero starts on the first input letter or blank.
   Symbols 0, 1 and 2 mean blank, false and true. Missing transitions
   halt. Scanning 2 at halt means yes. [MachineSimulation.simulate](https://github.com/agent-tsukada/hom-lean/blob/c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0/Computability/MachineSimulation.lean)
   implements every finishing run in WHILE. Only this direction is needed
   to turn any proposed tape decider into a WHILE decider. The usual
   identification of algorithms with effective machine procedures is
   external to Lean.

**Encoding.** [PCPBitSyntax](https://github.com/agent-tsukada/hom-lean/blob/c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0/PCPBitSyntax.lean) encodes the
table as a prefix tree. A single zero bit encodes an empty list.
The zero-length string is malformed. Empty words, leftover data and
noncanonical encodings fail. [BinarySyntax](https://github.com/agent-tsukada/hom-lean/blob/c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0/BinarySyntax.lean#L42)
prints the type, both sides of each row, binder types and de Bruijn
indices as a tree, with unary-terminated tokens. `bits_exact` and
[MatchingSyntax.system_exact](https://github.com/agent-tsukada/hom-lean/blob/c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0/MatchingSyntax.lean#L109)
check full consumption and exact writing back. [Judgment.Language](https://github.com/agent-tsukada/hom-lean/blob/c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0/SurfaceProblem.lean#L132)
adds validity and solvability. A parser success alone says neither.

[Theorem16.effective_reduction and encoded_stages](https://github.com/agent-tsukada/hom-lean/blob/c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0/Theorem16.lean#L67)
give programs on encoded tables and the separate first-order intermediate
representation. The latter uses positive arity, finite masks and a checked
endpoint bit. It makes promises about valid inputs. The distinct
[Manuscript.literal_many_one](https://github.com/agent-tsukada/hom-lean/blob/c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0/Manuscript/Undecidable.lean#L24)
covers **all** bit strings via `PCPBitSyntax.many_one`. Invalid input
maps to the empty bit string, which is outside the matching language.
`Manuscript.literal_undecidable` rules out a decider for that language.
The promise theorem is stronger about the required domain of correctness.
Neither statement requires a candidate solver to reject malformed data
when tested only on the image. Neither states a theorem about machines
recognizing just the negative cases.

## Single ground equation in this project

[Matching.Scan.reduction](../../research/scans/ScanPost.lean) imports
`HOM.PCP.reduction_correct` directly. No Python transcription or
manuscript identification is needed to prove this result. It is a
separate proof of the ground packing idea in Corollary 1.7(iii).

* [ScanJoin](../../formal/ScanJoin.lean) encodes a row L = R as
  p(L,R) versus p(R,R), then joins the pairs in matching right-nested
  lists ending in a. This duplicates a target compared with the paper.
  `pair_iff` cancels the rigid head by long normal code equality,
  **before** collapsing constants. `rows` works for each substitution
  and `single` extracts one witness for all positions. On zero rows both
  sides are a and the declared unknown is unused. Generated systems have
  at least 42 rows and the unknown occurs once per row.
* [ScanEmbed](../../research/scans/ScanEmbed.lean) preserves substitution
  and conversion. Conversely, a witness can itself mention p, new constants
  and other atoms. [ScanCollapse](../../research/scans/ScanCollapse.lean)
  forgets the sorts, preserves exactly the designated unary constructor
  and translates other constants to terms returning a. The type and
  identifier are both tested. [ScanValues](../../research/scans/ScanValues.lean)
  relates values at arrows on related inputs and naturals by equality.
  [row_back and equivalent](../../research/scans/ScanRows.lean) use the
  same recovered term in each row. Ground completeness is used only after
  returning to the unary signature. Collapsing p before cancellation
  would lose the information needed to recover each component.
* [Fifth](../../research/scans/ScanSignature.lean) restricts the input
  to atom zero, constants a, c and p, ground result and one order-five
  unknown. It does not restrict solution constants. The predicate alone
  permits an unused unknown. The generated terms use it repeatedly.
  [open_iff](../../formal/Search.lean#L26) closes a common environment
  with spare inhabitants in this syntax. `Matching.Scan.open_reduction`
  transfers the equivalence. For a convention restricted to just a,c,p,
  the embedded forward witness already lies in that signature and the
  unrestricted reverse proof still applies.
* [read_bits and faithful](../../research/scans/ScanBits.lean) check
  the local syntax, including the context and result type.
  [Matching.Scan.effective](../../research/scans/ScanEffective.lean)
  produces those bits directly from the PCP **data** encoding.
  [no_machine_on_image, fifth_undecidable and no_machine](../../research/scans/ScanMachine.lean)
  respectively cover the promise, all restricted problems and the
  full local language. The printer need not be the upstream bit printer.
  The closure goes through `Diagonal.no_pcp_program` and `simulate`,
  independently of the upstream system-level machine theorem.

## Paper alignment and limits

I compared the [printed syntax and claims](https://hexagonmath.org/pdf/2612.02069v1#page=3)
with the underlying definitions and checked the route through §§2-5.
For example in [C4-C5](https://hexagonmath.org/pdf/2612.02069v1#page=25)
the exclusion test changes the deposited U slot to zero, changes the
wall response and uses the R fallback in the V scan. All three changes
appear in [gapRow](https://github.com/agent-tsukada/hom-lean/blob/c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0/Queries.lean#L155). The base list has
2 + 9 + 16 + 5 rows. The source, block, track and mismatch constraints
give 10 + d - t more. The printed [example on p. 44](https://hexagonmath.org/pdf/2612.02069v1#page=44)
has 15 labels and 52 equations, including one zero.

[Manuscript.Fidelity](https://github.com/agent-tsukada/hom-lean/blob/c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0/Manuscript/Fidelity.lean#L20) compares
base columns definitionally and constraint columns by membership cases.
`system_exact` assembles the rows. [Manuscript.Instance](https://github.com/agent-tsukada/hom-lean/blob/c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0/Manuscript/Instance.lean#L113)
identifies the constraints and `matching_exact` justifies the option
extraction for every table. The TeX reader selects line ranges, expands
aliases, handles repeated families and supplies parsing conventions.
Regenerating its files tests that process. Lean does not read TeX or
certify the PDF, its provenance, every prose argument or the accuracy
of the reader. This agrees with [§6.3](https://hexagonmath.org/pdf/2612.02069v1#page=48).

The local result suffices for the [project's many-atom question](../../research/problem.md)
because a uniform decider must handle these one-atom inputs, and extra
witness symbols have been dealt with. This gives no decision result for
retractions. It does not assert undecidability for a fixed unknown type,
one occurrence, a single ground equation over a,c alone or a constant-free
input. A pure witness is different from a pure input. I did not verify
priority, diagnose a particular earlier decidability proof, or treat
the other single-equation variants, padding, fixed-type boundaries
or height claims as consequences checked by the upstream kernel run.

The [adversarial follow-up](follow-up.md) compares a second transcription
of the test templates, tries to force false positives and examines the
conflict with the earlier decidability claim. It includes a separate
[argument for terms with one outer call](one-site.md).
