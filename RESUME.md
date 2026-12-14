# TLCA 21 · Research checkpoint

14 December 2026 · [Current baseline](https://github.com/mhenglein/TLCA-21-higher-order-matching/tree/f61efcc4986a70db92616b05c0e2bbc38b2219b5) · [Research issue](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/1) · [Previous snapshot](https://github.com/mhenglein/TLCA-21-higher-order-matching/tree/4b6fd9eef7e74db8f6c074b846cf4875648c101f)

Main includes the verified work through `2677e74c95761f8393b5d42b7f7897165139762b` and supersedes the earlier draft for those results. This snapshot uses research revision `2677e74c95761f8393b5d42b7f7897165139762b`. This snapshot includes selected working files. Cite main for established results. Changes below are provisional.

## Where to resume

Run the common checker on the independent queue proof and the order-five proof. Compare their bit decoders and solution predicates in one environment and validate the export. Preserve the separate proofs and attribution on main.

## Verification

Read the latest issue and check ownership before editing. Use the pinned tools from a clean checkout.

```sh
python3 -B scripts/check.py
```

Only file integrity was checked for the unfinished changes. Shared inventories and release notes may still need updating. Confirm the imports, proof assumptions, coverage and review records before integration. Rebuild any manuscripts from source. Carry verified changes onto a fresh branch from main and keep RESUME.md off main.

## Differences from the baseline

- `research/scans/check_export.py`
- `research/scans/common/README.md`
- `research/scans/common/SameProblem.lean`
- `research/scans/compare.py`
