# TLCA 21 · Research checkpoint

14 December 2026 · [Current baseline](https://github.com/mhenglein/TLCA-21-higher-order-matching/tree/21481c5ac5ef26bc8a09f1051b6a1d88c2637799) · [Research issue](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/1) · [Previous snapshot](https://github.com/mhenglein/TLCA-21-higher-order-matching/tree/2b2369f371832d4853561ad61ee7121da6a6d232)

Main includes the verified work through `fb21feb6fa436e2133d861a66179005921d61e13` and supersedes prior drafts for those results. This snapshot uses research revision `fb21feb6fa436e2133d861a66179005921d61e13`. Any further sources below are provisional.

## Where to resume

The two routes are complete. Main includes the joint encoding comparison and the separate fixed-target refinement. No automatic continuation. For independent review, reproduce research/scans/compare.py, then review the printer and extraction proof for the fixed-target construction.

## Verification

Check current ownership and read the issue before resuming. The integration check covered file integrity for provisional sources. Recheck any new claims and reconcile the inventories before publication. Keep this note off main.

```sh
python3 -B scripts/check.py
```

## Differences from the baseline

Only this resumption note differs from main. Earlier drafts are retained in the history.
