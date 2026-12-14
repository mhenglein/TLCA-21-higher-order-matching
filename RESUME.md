# TLCA 21 · Research checkpoint

14 December 2026 · [Current baseline](https://github.com/mhenglein/TLCA-21-higher-order-matching/tree/9bfbcda847c7c73c1ef1414a26e0eefffa1bb7fa) · [Research issue](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/1) · [Previous snapshot](https://github.com/mhenglein/TLCA-21-higher-order-matching/tree/be4574ba9ab80bb2dd72c92cf9066c5a93ee09ad)

Main includes the verified work through `313d220f86e17520ca3c18491c279f04801f7216` and supersedes the earlier draft for those results. This snapshot uses research revision `313d220f86e17520ca3c18491c279f04801f7216`. This snapshot includes selected working files. Cite main for established results. Changes below are provisional.

## Where to resume

Main contains the replayed transfer of Tsukada’s reduction, including ScanJoin inside research/scans for the separate 4.34.1 build. The provisional core placement and Segment modules require the complete 4.33.1 audit. Reconcile the duplicate ScanJoin location and keep the two search paths isolated. Recheck the single-equation receipt after any move. The separate queue argument still has a control premise.

## Verification

Read the latest issue and check ownership before editing. Use the pinned tools from a clean checkout.

```sh
python3 -B scripts/check.py
```

Only file integrity was checked for the unfinished changes. Confirm the imports, proof assumptions, coverage and review records before integration. Rebuild any manuscripts from source. Carry verified changes onto a fresh branch from main and keep RESUME.md off main.

## Differences from the baseline

- `formal/ScanJoin.lean`
- `formal/SegmentActive.lean`
- `formal/SegmentAnd.lean`
- `formal/SegmentGates.lean`
- `formal/SegmentMask.lean`
- `formal/SegmentSites.lean`
- `formal/SegmentStack.lean`
- `formal/SegmentWide.lean`
- `formal/axioms.json`
- `research/loft.md`
- `research/segments.md`
- `scripts/check.py`
