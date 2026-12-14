# TLCA 21 · Research checkpoint

14 December 2026 · [Current baseline](https://github.com/mhenglein/TLCA-21-higher-order-matching/tree/a161ffb1bd866d4a03ce292303bc4c97e50e7945) · [Research issue](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/1) · [Previous snapshot](https://github.com/mhenglein/TLCA-21-higher-order-matching/tree/c0ae991827923da9d593b10e06743f959c876889)

Main includes the verified work through `986412741f02e1431412eaf3a7ea2aa57fa00636` and supersedes the earlier draft for those results. This snapshot uses research revision `986412741f02e1431412eaf3a7ea2aa57fa00636`. This snapshot includes selected working files. Cite main for established results. Changes below are provisional.

## Where to resume

The minimum branching bound leaves uncontrolled restarts. Test how much a sibling using a recent binder forces the selected child to communicate. General decidability remains disputed.

## Verification

Read the latest issue and check ownership before editing. Use the pinned tools from a clean checkout.

```sh
python3 -B scripts/check.py
```

Only file integrity was checked for the unfinished changes. Confirm the imports, proof assumptions, coverage and review records before integration. Rebuild any manuscripts from source. Carry verified changes onto a fresh branch from main and keep RESUME.md off main.

## Differences from the baseline

- `formal/TwinAccess.lean`
- `formal/TwinCapture.lean`
- `formal/TwinClean.lean`
- `formal/TwinEarly.lean`
- `formal/TwinFactor.lean`
- `formal/TwinInstances.lean`
- `formal/TwinLane.lean`
- `formal/TwinLocate.lean`
- `formal/TwinNeed.lean`
- `formal/TwinPair.lean`
- `formal/TwinPost.lean`
- `formal/TwinProbe.lean`
- `formal/TwinRead.lean`
- `formal/TwinThreshold.lean`
- `formal/TwinTrack.lean`
- `formal/TwinTriple.lean`
- `formal/TwinWindow.lean`
