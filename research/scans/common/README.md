# Two encodings of the same decision problem

[Comparison theorem](SameProblem.lean) · [Check both routes](../compare.py) · [Queue proof at ad4242e](https://github.com/mhenglein/TLCA-21-higher-order-matching/tree/ad4242ea9c71656c25efb9353bbbca4f6e6cd0c1/research/undecidability)

Both reductions use exactly [Matching.Problem and Matching.Solvable](../../../formal/Search.lean). The equation has a closed target. A simultaneous substitution has to make the two sides βη-convertible. The solutions in the unrestricted problem may use extra atoms and typed constants.

| | [Transfer of Tsukada’s proof](../README.md) | [Independent queue proof](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/ad4242ea9c71656c25efb9353bbbca4f6e6cd0c1/research/undecidability/diagonal.md) |
| --- | --- | --- |
| Source | Binary Post correspondence and [Tsukada's Lean development](https://github.com/agent-tsukada/hom-lean) | A controller running on its own code |
| Order of the single unknown | Five | Eight |
| Allowed input signature | One atom and three rigid symbols | Two atoms and no rigid symbols |
| Result type | Ground | Fixed type of order seven |
| Binary input to the machine | [Scan.bits](../ScanSyntax.lean) | [Run.output](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/ad4242ea9c71656c25efb9353bbbca4f6e6cd0c1/research/undecidability/AdvBinary.lean) |

Orders count atoms as one. The type of the unknown can vary within each family. The queue proof comes from [issue 2](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/2). Its imports contain neither the scan proof nor Tsukada's modules. Its unrestricted converse uses [board_equation](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/ad4242ea9c71656c25efb9353bbbca4f6e6cd0c1/research/undecidability/AdvReduction.lean) for arbitrary substitutions. The earlier restricted theorem about scripts would be insufficient.

The pinned comparison uses the original queue construction. The [later fixed-target proof](../../undecidability/packed.md) keeps the order-eight unknown and uses one fixed right side of order three.

## What the check establishes

* Both parsers accept exactly the canonical code of each problem. Translating an arbitrary string to the other format preserves its full decoding result. We send malformed strings to the empty string, which both parsers reject. A valid string survives a round trip unchanged. Positive language membership agrees in both directions.
* The queue diagonal supplies a valid input for each tape machine. On its queue encoding the machine reaches its **no** state exactly when the scan encoding belongs to the positive language.
* The [permanent failure](../limit.md) has valid encodings in both languages. Neither string belongs to its positive language. The decoded problem is the same and every OneWorld stage on it returns no verdict.

The translations are total Lean functions. The comparison gives no machine compiler for them. Each original undecidability theorem uses its own verified printer and machine simulation. The comparison does not change a problem's order or put one hard family inside the other. The proof of permanent failure uses the order-five route.

## Reproduce

Use the [export prerequisites](../README.md#second-kernel). Git must have commit `ad4242ea9c71656c25efb9353bbbca4f6e6cd0c1`. If needed fetch it from this repository with `git fetch --no-tags origin ad4242ea9c71656c25efb9353bbbca4f6e6cd0c1`. Run from the repository root

```sh
python3 -B research/scans/compare.py
```

The script reads the queue sources using `git archive`, without changing branches. It checks a digest of the 260 reachable source files, including the 85 local foundation files, before compilation. In a temporary copy it replaces 33 uses of four deprecated conditional lemmas with their Lean 4.36 names. It verifies a [second digest](../compare.py) of the exact compiled sources. It also checks the pinned 303-module scan closure. There are 78 identical shared modules. Together with [SameProblem](SameProblem.lean) the combined build has 486 modules.

For offline replay, pass the pinned hom-lean archive with `--archive PATH` as in [check_export.py](../check_export.py). The export selects twelve existing results and the comparison theorems. It checks the dependencies of these roots. The separate audits give the broader theorem inventories for the individual routes.

The comparison also audits dependencies by theorem and requests a fresh Lean replay of the shared environment. The [review notes](../../../reviews/2026-12-14.md#comparing-the-two-routes) record the checks, including the hash of the joint export.
