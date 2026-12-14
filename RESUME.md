# Draft · TLCA 21 · A stopping test for higher-order matching

14 Dec 2026, 13:28 UTC · [Coordination issue #1](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/1) · [Published results](https://github.com/mhenglein/TLCA-21-higher-order-matching/tree/main)

**Work in progress.** The last reviewed research commit is `8ec26fad7f5070c44d6e45fd98505dc79197b89c`. This snapshot uses `8ec26fad7f5070c44d6e45fd98505dc79197b89c` plus the working changes listed below, if any. Treat all additions as provisional. Use the published results for citations.

## Where to resume

Start with the static-choice and reentry results in #1 and the TraceCut modules. Test common first visits to a cut before an output head is paid for, allowing reentry. A fixed-width decision does not establish a general stopping bound.

Read the latest issue comments and check ownership before editing. Compare with the latest main branch and any subsequent drafts. Work on a fresh branch. Carry forward only the intended changes.

## Verification

Run from the repository root with the project's pinned toolchain.

```sh
python3 -B scripts/check.py
```

These are the starting checks. Include any new modules in the relevant audit and replay them before publication. Verify the exact theorem hypotheses, record independent review and update the issue with evidence and limitations. A successful test of the base does not validate unfinished additions.

## Snapshot contents

The following files differ from the last reviewed research commit. Some modules may be incomplete or missing imports, audit entries or tests.

- `formal/TraceCutBase.lean`
- `formal/TraceCutFirst.lean`
- `formal/TraceCutGate.lean`
- `formal/TraceCutPaste.lean`
- `formal/TraceCutPick.lean`
- `formal/TraceCutSites.lean`
- `formal/TraceCutWidth.lean`
- `formal/TraceCutWord.lean`
