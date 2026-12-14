# TLCA 21 · Research checkpoint

14 December 2026 · [Verified baseline](https://github.com/mhenglein/TLCA-21-higher-order-matching/tree/04d4024627e0fd8b65890f9e920ae1a91498cd34) · [Coordination issue](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/1) · [Previous draft](https://github.com/mhenglein/TLCA-21-higher-order-matching/tree/eb4d7ffc650a8c1a8e18d99b357a507d483e3c9f)

Main is at `04d4024627e0fd8b65890f9e920ae1a91498cd34`. The research checkout was at `8ec26fad7f5070c44d6e45fd98505dc79197b89c` when these files were selected. Use main for citations. Treat any additions below as provisional.

## Where to resume

Start with research/choices.md and the TraceCut files. Check the common first visit at a cut when callbacks can reenter. Verify each added file and its imports before using a decision theorem. No general termination bound follows from a fixed width.

## Verification

Read the issue for current ownership and later checks before resuming. Run the following from a clean checkout with the pinned tools.

```sh
python3 -B scripts/check.py
```

The published baseline has its own checks. This snapshot has been checked for file integrity only. New files may lack imports, registration, tests or review. Confirm the relevant results independently and carry only verified changes to a fresh branch from main. Keep this file off main.

## Differences from main

- `formal/TraceCutBase.lean`
- `formal/TraceCutBound.lean`
- `formal/TraceCutCell.lean`
- `formal/TraceCutChange.lean`
- `formal/TraceCutColours.lean`
- `formal/TraceCutConverse.lean`
- `formal/TraceCutCore.lean`
- `formal/TraceCutDecision.lean`
- `formal/TraceCutFactor.lean`
- `formal/TraceCutFirst.lean`
- `formal/TraceCutGate.lean`
- `formal/TraceCutMix.lean`
- `formal/TraceCutOrder.lean`
- `formal/TraceCutPaste.lean`
- `formal/TraceCutPick.lean`
- `formal/TraceCutProbe.lean`
- `formal/TraceCutReentry.lean`
- `formal/TraceCutSingle.lean`
- `formal/TraceCutSites.lean`
- `formal/TraceCutSuite.lean`
- `formal/TraceCutWidth.lean`
- `formal/TraceCutWord.lean`
