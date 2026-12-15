# Closed-register evidence for issue 5

The [integrated checks](integration.md) use Lean 4.36.0. This record
keeps the versions and outcomes of the earlier experiment.

This records the first route only. For the subsequent order-five
construction use [the separate verification record](open_checks.md).

The [working plan](route.md) started from
[2383660](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/2383660b3492d17202fb7bb29f25ed88eeb00b0e).
All new executable sources below are in
[c94313f](https://github.com/mhenglein/TLCA-21-higher-order-matching/commit/c94313f4a676d7bc85943afbbe354c265fe21970).
Run from the repository root, in sequence. Use Python 3.9.6 for the
recorded random samples. Do not enable Python's assertion removal.

```sh
export LEAN_NUM_THREADS=1
python3 -B experiments/queue_five/baseline.py
python3 -B experiments/queue_five/five.py
python3 -B experiments/queue_five/controls.py
python3 -B experiments/queue_five/cuts.py
python3 -B research/queue_five/check.py
```

## Finite checks

| Check | Scope | Outcome |
| --- | --- | --- |
| [baseline](../../experiments/queue_five/baseline.py) | All 44 dead-board rows, capped arithmetic | PASS. Identity misses 0, stop misses 3 and 4, branching misses none. Scores 3, 1, 2 |
| [five](../../experiments/queue_five/five.py) | New typed order-five control on the same rows | PASS. Same misses. Exact scores 8, 1, 2. Maximum orders 5, 3, 5 on left, right and witness |
| [controls](../../experiments/queue_five/controls.py) | All trees to depth 3 with argument arities 2, 1, 0, 0 | PASS. 5,552 trees, 24 distinct shortened trees, 133,248 endpoint and cost comparisons |
| Same script | 4,000 sampled contexts to depth 4, five records from three sites, seed 2105 | PASS. 568 scored two. 143 of those changed if all sites were shortened. Keeping one site sufficed in all 568 |
| [cuts](../../experiments/queue_five/cuts.py) | Chain and 2,000 sampled plans with two root rows, three branching steps and a stop, seed 215 | PASS. 197 scored two. All survived compilation. In 33 cases the retained name changed. The chain required 0, 2, 4, 6 in order |

The tree test recovers representatives from endpoint queries and
evaluates ordinary functions on all children. It does not use the
Lean path formula for evaluation. The plan test compares an evaluator
with full history to one with finite profiles and at most one old
word. The words stand for closed terms at
`(o → o) → (o → o) → o → o`. The two-child operations are sums,
products and projections of Church numerals. These tests give no
claim about other bounded searches.

The first strict evaluator of the whole order-five fold was stopped
because it evaluated both branches repeatedly. That run supplied no
verdict. The final evaluator reads each complete, closed Church suffix
once and reuses its numeral. This is valid because all three candidates
and all row terms are pure. It leaves the type and order checks on the
unaltered syntax. See the [direct conversion argument](controls.md#a-concrete-failure-at-five).

## Lean and fresh replay

* **PASS** for [Closed.lean](Closed.lean), importing only Init, with
  Lean 4.33.1, revision `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
  The [private check](check.py) uses `-j1` and treats warnings as errors.
  It inspected 15 theorem axiom sets. Their union was
  `Classical.choice`, `Quot.sound`, `propext`.
* **PASS** for `leanchecker --fresh -v Replay` importing the new module
  from a private temporary build under this directory. The checker
  removes that build. No new module enters the project's shared checks.
* The main statements are [one_site](Closed.lean#L247) and
  [probe_recovers](Closed.lean#L310). The first quantifies over arbitrary
  record shapes, codes, site assignments and normal bodies. The second
  uses all partial projection assignments, with a depth budget equal
  to the number of arguments. The normal syntax is local to this proof.

## Ordinary proof and unverified scope

[Expansion and the search](proof.md), [successive cuts](cuts.md),
the typed reading of the local syntax and the application of the
controller diagonal are ordinary arguments. They have no end-to-end
Lean theorem or independent review here. The obstruction concerns
only the stated class of closed supplies.

**Not run for the first route.** We did not run the whole repository,
the older direct and bypass builds, a proof export or Nanoda. The work uses the existing
source theorems at the base revision. No shared declarations, scripts,
papers, registers or status files were edited. The base revision has
no `scripts/reproduce.py` or `research/registry.json`.
