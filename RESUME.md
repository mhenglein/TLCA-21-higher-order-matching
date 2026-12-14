# TLCA 21 · Research checkpoint

14 December 2026 · [Main baseline](https://github.com/mhenglein/TLCA-21-higher-order-matching/tree/d121d7dca22c864b7839295509bbfebf3758143c) · [Coordination issue](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/1) · [Previous snapshot](https://github.com/mhenglein/TLCA-21-higher-order-matching/tree/6a3c35a4becaa57cf8c4183fe5b2ce140bf47b60)

Main now includes work through `50d5b3ca344be172ab87bdce924b5a72fee9ebd4` and supersedes the earlier snapshot for that work. This draft uses source revision `50d5b3ca344be172ab87bdce924b5a72fee9ebd4` and selected files listed below. Cite the published results on main. Treat later additions as provisional.

## Where to resume

Check the Callback modules against the compatible order-six decision in research/completions.md. Try an incompatible input and verify whether cheaper simultaneous tests suffice. The current proof does not establish general termination.

## Verification

Check the latest issue, ownership and main before editing. Start with the pinned tools in a clean checkout.

```sh
python3 -B scripts/check.py
```

The baseline was checked separately. This draft was checked for file integrity only. Check for missing imports, ledger entries and tests. Verify the exact hypotheses and complete the relevant replay or proof review before integration. Carry only reviewed changes to a fresh branch from main and keep RESUME.md off main.

## Differences from main

- `formal/CallbackFit.lean`
- `formal/CallbackNatural.lean`
- `formal/CallbackPoint.lean`
- `formal/CallbackScore.lean`
- `formal/CallbackSupply.lean`
- `formal/CallbackTie.lean`
- `formal/CallbackTree.lean`
