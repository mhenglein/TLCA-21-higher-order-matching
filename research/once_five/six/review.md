# Review record

15 December 2026. A fresh read-only AI reviewer examined the proofs in
this worktree. It used the local sources, without building, contacting
others or using the network. This was separate from the serial Lean
builds and Nanoda export checks run by the author. No human review is
claimed.

* The reviewer compared the original commit `4805516` with the actual
  occurrence promise, including unrestricted closed and open witness
  conventions. It inspected the support, neutral path, compilation,
  stopping and search steps. No concrete error in either direction
  was reported.
* It checked the order-six minimum, β decrease, binder accounting,
  end theorem and examples in the working tree. It reported no
  counterexample or scope discrepancy. The proof files reviewed are
  the seven local Lean modules in this directory. Their combined
  closure has digest
  `c916ab8a6f8f9a1c8df8953eb6fb67df9a5420a4e7476764587c9e52e6009a76`.
* The reviewer flagged the separate literal-count premise. The proof
  deliberately does not need it. Exactly one normalized occurrence
  suffices. The original rigid-input marker sketch was outside the
  Lean theorem. The reviewer also stressed that the Python trials do
  not prove termination.
* The reviewer requested fresh replay, second-kernel checking and
  committing the then-untracked extension. See [the check record](README.md#evidence)
  for the first two. The containing commit records these files.

This first review concerns the two pure-input Lean results. It does not
certify the literature survey, the older C208 proof, the stronger
site count in the ordinary proof or any later extension.

## Follow-up on arbitrary rigid inputs

The same read-only reviewer inspected the seven decision modules under
[`rigid/`](../rigid/README.md), [NormalInput](../boundary/NormalInput.lean)
and [ExactOrder](../boundary/ExactOrder.lean). It found no concrete error
in the restriction, witness convention, expense bound or normalized
order argument. It noted that `count` visits every level-zero variable.
In a long form every such variable is the head of exactly one spine,
possibly with no arguments. The original literal count also visits
every occurrence, including one passed as an argument.

The reviewer flagged two points.

1. A rigid cut **replaces** a whole application by a spare. Its equality
   is after applying the actual tuple. Section 5 of [the ordinary
   argument](argument.md#5-rigid-symbols-of-arbitrary-order) now says so.
2. During review the stronger site lemma was being written separately
   and was briefly outside the checked imports. The final
   [NormalInput](../boundary/NormalInput.lean) imports
   [RigidSites](../rigid/RigidSites.lean). Both verification plans
   require that every eligible local Lean file belongs to the import
   closure, with both C208-specific files reserved for the joint plan.
   The solver still uses the weaker depth count.

## Final checks of the stronger statements

The same reviewer read [the site proof](../rigid/RigidSites.lean) and
[the printer proof](../boundary/PrintedOrder.lean) at `7643de2`. It found
no concrete soundness or dependency error. It confirmed that the site
count applies to a single observed tuple and that the negative theorem
uses the original unnormalized printer. The review identified no
remaining gap in the import list.

The [typeset section](../manuscript/section.tex) now explicitly scopes
the cut to the actual tuple and names the Lean measure
[`Ground.expense`](../../../formal/Width.lean#L11). This is the maximum
number of arrow-type binders on a syntax branch. The reviewer did not
run any tests or check the external sources. The reported runs were
performed separately and the final wording changes are the author's.
