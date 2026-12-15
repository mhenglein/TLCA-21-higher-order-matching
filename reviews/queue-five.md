# Internal review of the order-five queue reduction

**Scope.** Two separate AI reviewers read the mathematical argument
and Lean declarations for the [worker proof](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/5fd747b6ecabfba837c080f3801f2ff7930b7bc5)
against dependencies on [main](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/e225bdb003e510c7694cd512cb30223c5c45ed89).
They worked read-only. Neither ran the build or relied on a kernel result
for the semantic review. The integrator read the interfaces, checked the
port, and ran the [verification](../research/queue_five/integration.md).
This is internal review. There has been no external peer review.

## Controller and matching equation

**Pass at source level.** The first reviewer traced both implications
and tried to break the extraction using duplication, capture and
returns to older variables.

* The [factor test](../research/queue_five/QFProduct.lean#L199) is for
  a right fold ending at two. Its positive result excludes a rigid end
  and requires every factor to be one. The
  [uniform body](../research/queue_five/QFPorts.lean#L97) works for
  arbitrary closed terms. It cannot choose a different body per row.
* The [single-slot argument](../research/queue_five/QFOne.lean#L232)
  uses first-letter and copy tests. [Both orders of a pair](../research/queue_five/QFPair.lean#L169)
  force the same retained moves and the right earlier fields.
  [The two tag paths](../research/queue_five/QFPaths.lean) and
  [scope](../research/queue_five/QFScope.lean) remove references to
  skipped and local tags. At this point a reference can still use
  several names.
* The [nested binder](../research/queue_five/QFCalls.lean#L32)
  and [delimiter](../research/queue_five/QFWord.lean#L237)
  implement the counts in the [word argument](../research/queue_five/word.md).
  The [score test](../research/queue_five/QFScore.lean#L216)
  checks all uses and both ordered lists. In the
  [controller proof](../research/queue_five/QFController.lean),
  put appends to the pending queue and get consumes its front.
  Once ordered balance holds, alternating put parity prevents
  one get from consuming two consecutive data tags.
* In the other direction an [accepting log](../research/queue_five/QFScript.lean)
  supplies literal tag references. [All rows pass](../research/queue_five/QFEquiv.lean)
  on the [typed witness](../research/queue_five/QFWitness.lean).
  The [equivalence](../research/queue_five/QFEquation.lean#L100)
  is between acceptance from empty to empty and solvability.

## Problem, printer and machine theorem

**Pass at source level.** The second reviewer checked the following
independently.

* [Conversion includes eta](../formal/Syntax.lean#L74).
  [One substitution](../formal/Search.lean#L15) applies to the
  whole left side. In the open convention one finite parameter context
  works for the entire equation. The general closure lemma uses the
  [spare at each atom](../formal/Support.lean#L9).
  That lemma alone would not justify a language without such spares.
  For the generated family, close in the larger language, extract a run
  and use [the pure witness theorem](../research/queue_five/QFBounds.lean#L86)
  to get back to the constant-free language.
* [Order five](../research/queue_five/QFRows.lean#L58) is forced by
  the put operation at the start state. The [input promise](../research/queue_five/QFBounds.lean#L69)
  fixes the atom, signature, unknown, result, right term and both
  peaks. The [occurrence count](../research/queue_five/QFOccurrences.lean#L86)
  concerns the printed left side. It is a property of the reduction,
  outside the promise. Sharing redexes can duplicate calls.
* [Equality of raw syntax](../research/queue_five/QFEncode.lean#L72)
  covers binder levels, types, the context and both terms. The
  [printer](../research/queue_five/QFPrinter.lean#L94)
  computes the [public prefix word](../research/undecidability/AdvQuote.lean#L441).
  The [program specification](../research/undecidability/AdvCompute.lean#L14)
  requires existence and uniqueness of the output on every controller
  code. It has no acceptance premise.
* [The three compiler instances](../research/queue_five/QFMachine.lean#L19)
  use the same printer and different solution predicates. The
  [diagonal](../research/undecidability/AdvTape.lean#L319)
  constructs a promised input for the proposed machine. It makes no
  assumption on malformed inputs.

## Transfer to Lean 4.36.0

Compared with the released worker tree, only the following Lean names
changed under the two issue directories. The integrator read all 43
Lean files from the previous revision, applied the substitutions on
whole words and compared the result byte for byte. There were 43
replacements, including three in the earlier closed-register control.

| Old | New |
| --- | --- |
| `if_pos` and `if_neg` | `ite_eq_left` and `ite_eq_right` |
| `dif_pos` and `dif_neg` | `dite_eq_left` and `dite_eq_right` |
| `if_true` | `ite_true` |

The proof imports the current 26 project dependencies. The previous
checks on older sources are historical. The new
[axiom inventory](../research/queue_five/axioms.json)
is per named local theorem. A second kernel checks an export, so it
shares the exporter with Lean. Neither replay checks the English
meaning of the definitions.

## Reading the ordinary proof

The reviewers also examined an earlier 16-page draft of the
[paper](../paper/queue-five.pdf) separately. The review raised the
following points about the exposition.

* **Lists of names.** One reviewer challenged the inference from
  alternating parity to singleton reads. The objection applies to an
  unordered list. Three puts of bit one give the same colour to the
  first and third new data names. The argument needs the order of
  the entire data sequence first. Sections 6–7 now give the scope
  condition, the claim and issue lists and the exact-use argument.
  Each individual colour test forces a claim of that colour and
  the total test precludes any second claim. Thus the sort tests
  discard no wrongly coloured uses when proving balance.
  [State agreement](../research/queue_five/QFController.lean#L139)
  forces alternating put parity. Each get contributes a nonempty
  contiguous block of claims in this order. It must be a
  [singleton](../research/queue_five/QFController.lean#L194)
  from the [front of the pending queue](../research/queue_five/QFController.lean#L183).
  Section 7.1 illustrates why both order and parity matter.
* **Open arguments.** Sections 8–11 specify how a rigid head affects
  a product, where a ground variable may be captured and why reading
  a field record commutes with repeated calls. The proof distinguishes
  a word ending at a particular bound variable from one ending in
  failure. Section 12 separates closure in the ambient signature from
  reconstruction of a pure witness. Restricting the open language to
  a smaller signature is an ordinary corollary for this family. There
  is no general closure lemma for arbitrary uninhabited types here.
* **Effectivity.** Sections 13–14 give the binder levels, two distinct
  bit encodings, and the existence and uniqueness conditions on the
  printer. Section 14 states the invariant for an ordinary one-pass
  update of the simulated tape. Section 14.1 follows the formal
  tree-program simulation instead. The two simulations need not
  produce the same controller.
* **Versions.** The command and the local axiom inventory were absent
  at the first integration revision. They are present and tested at
  [the proof revision](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/3a280d3f05975c90a066ef2f1a9f0a93ce415643)
  pinned by the paper. The [old checks](../research/queue_five/open_checks.md)
  are labelled historical. The new replay uses 4.36.0 throughout.

## Second reading

Both reviewers checked the revised 19-page argument against
[3a280d3](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/3a280d3f05975c90a066ef2f1a9f0a93ce415643).
The draft SHA-256 was
`fbb76d21807585ca6fdf3d1ab8d1a0d6a9958a4071fa2d1158e673471db28ed8`.
The review found no remaining counterexample to extraction or mismatch
in the decision theorem. The following clarifications followed that
reading. The integrator checked the final wording against the linked
definitions.

* The [typed put](../research/queue_five/QFWorld.lean#L138) has
  one reference. The auxiliary [move tree](../research/queue_five/QFSource.lean#L30)
  provides two slots, and [the interpretation](../research/queue_five/QFPorts.lean#L24)
  repeats the reference in the unused slot. Only the state reference
  enters the plan. Section 11 writes out the suffix identity, including
  the first child call with failing tags.
* Section 8 spells out why [no tail of the fold gives one](../research/queue_five/QFProduct.lean#L191).
  The final factor is two. For a product to give one both factors
  would have to give one. This excludes a leading two with tail one.
* Sections 12–14 distinguish the empty-signature corollary from
  closure using spares, state the finite traversal and the exact
  contract on the witnessing printer, and specify the read, write
  and drain phases of the ordinary simulation. The diagonal
  identifies the internal queue word by induction with
  [`frame (bits x)`](../research/undecidability/AdvRun.lean#L277).
  The public word is [`output P`](../research/undecidability/AdvQuote.lean#L445).

The [two failed simplifications](../research/queue_five/word.md#two-ways-to-break-the-read-test)
are extra integration controls. They concern weakened tests on plans.
Neither the Lean proof nor its statement changed during review.
