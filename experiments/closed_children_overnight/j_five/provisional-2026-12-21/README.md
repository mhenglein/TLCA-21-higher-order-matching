# Two-slot proof fragments for review

> **22 December update.** The [review](../ordered_review.md) covers the
> revised proofs now in the [draft](../order-five-j.pdf#page=340).
> All twelve source fragments below are unchanged. The text that
> follows records their status at the [21 December handoff](https://github.com/mhenglein/TLCA-21-higher-order-matching/tree/58bf79398b447577e57af09604aa008056090e64/experiments/closed_children_overnight/j_five/provisional-2026-12-21).

These LaTeX fragments are provisional. They have not been integrated into the [manuscript](../order-five-j.tex) or the [PDF](../order-five-j.pdf). The [21 December handoff](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9#issuecomment-7927827499) records the finite tests and the remaining proof obligations. The base revision is `1879d603faecf0de181cb3787c35f137dfd6d8f3`.

## Reading order

1. Read `oc1.tex` through `oc6.tex` as one proposed replacement for the existing serial section. The revised `oc2.tex` and `oc4.tex` cover the single marked index argument and the RP3 order lemma. The remaining four files provide context.
2. Read `mcproof1.tex` through `mcproof6.tex` in order after `oc6.tex` and before Section 23.4. They propose an exact interleaved cost for two slots with ordered shifts. These files depend on the manuscript's notation and macros.

## What remains open

Check (F5) for exchanged columns with zero previous turns, and for the immediate mate after removing rank-(0,0) rows. The [finite tests](../both_monotone.py) do not prove the passage from an arbitrary solution to a serial step. Independent review stopped before reaching a conclusion. No Lean verification is claimed for this extension.
