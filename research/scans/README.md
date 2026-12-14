# Undecidability for the matching problem in this repository

14 December 2026 · [Statement of TLCA 21](https://tlca.di.unito.it/opltlca/opltlcasu28.html) · [Repository conventions](../problem.md) · [Audit record](verified.json)

**No algorithm decides all these instances.** Even one ground equation with one order-five unknown suffices. The input uses one base type and just three rigid constants of arity zero, one and two. Solutions range over all typed terms in the [repository signature](../../formal/Search.lean). An algorithm for arbitrarily many atoms would decide this subfamily too.

The reduction from binary Post correspondence and the machine impossibility argument are due to **Takeshi Tsukada**. See [Undecidability of Fifth-Order βη-Matching](https://hexagonmath.org/pdf/2612.02069v1) and the accompanying [Lean development](https://github.com/agent-tsukada/hom-lean). The contribution here is a checked transfer into this repository's existing syntax, witness convention and encoding of individual equations. It depends on Tsukada's formalization. It is separate from the audit of Stirling's size bound and the conditional queue construction in [issue 2](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/2).

## What was checked

1. [Matching.Scan.from_stated](ScanPost.lean) expresses the source problem directly. A nonempty sequence of valid tile indices has equal upper and lower concatenations if and only if the constructed equation has a solution. The same file proves the version with an ambient context of parameters.
2. [ScanJoin](ScanJoin.lean) places the row equations under a rigid binary symbol. Injectivity follows from the long normal codes. Every row uses the same substitution. [ScanRows](ScanRows.lean) proves equivalence in both directions. The reverse direction is essential because a candidate can use more constants and atoms than the input. [ScanCollapse](ScanCollapse.lean) and [ScanValues](ScanValues.lean) recover a typed witness in the source syntax by preserving its ground observations.
3. [ScanSignature](ScanSignature.lean) restricts only the input. Atoms have order one. [ScanBits](ScanBits.lean) proves that the decoder recovers each problem. [ScanEffective](ScanEffective.lean) gives an effective compiler to those bits.
4. [Matching.Scan.fifth_undecidable](ScanMachine.lean) rules out every finite tape program that halts and answers correctly on all inputs meeting the restriction. The proof already works on the image of the compiler. The separate language theorem deals with arbitrary bit strings.

This settles the decision question under these conventions. It leaves the special problem of deciding simple type retraction separate. The source is a recent preprint. Independent kernel replay checks the formal statements and does not substitute for community review of their correspondence with the literature.

## Why extra symbols cannot give a spurious solution

[ScanJoin](ScanJoin.lean) packs each row L = R by putting `p L R` on the left and `p R R` on the right. Join these pairs by right-nested applications of p, ending at a. Equality of two such nodes implies equality of both children by comparing long normal forms. This holds for each fixed substitution, including one using p. The same unknown is shared across rows.

[Embed](ScanEmbed.lean) sends the source atom to atom zero and a and c to their designated constants. It commutes with renaming and substitution and preserves βη conversion. In the other direction, [collapse](ScanCollapse.lean) sends every base type to o. It fixes c and sends every other constant to a function ignoring all arguments and returning a. [A logical relation](ScanValues.lean) compares that syntax to one full interpretation of the original term. At ground type it gives equality of natural numbers. Evaluate **each already separated row** in that interpretation. The recovered term solves every row, by source ground completeness. This gives [equivalence of solvability](ScanRows.lean). A failing candidate can become successful under collapse, which is harmless in this direction.

[Matching.Scan.from_stated](ScanPost.lean) gives the exact mathematical statement with the binary words and tile indices exposed. [ScanSignature](ScanSignature.lean) checks all type and symbol restrictions syntactically.

## Why the translation is effective

[ScanSyntax](ScanSyntax.lean) prints the context, result type and both terms. It includes indices, binder types, atom names and typed constant identifiers. [ScanParse](ScanParse.lean) reconstructs intrinsically typed terms and [ScanBits](ScanBits.lean) proves the decoder is a left inverse on **all** problems.

In the [printer](ScanWrite.lean), a source row is one node followed by two printed terms. Drop that node and prepend the fixed application prefix for p to both terms together. Fold the resulting words into the left tree. [The targets](ScanPrintRows.lean) start with a and all remaining targets are c a. Their number follows from the same list. [Scan.effective](ScanEffective.lean) proves one finite program prints exactly the bits of the resulting equation, for every valid binary PCP table.

If a proposed [tape machine](https://github.com/agent-tsukada/hom-lean/blob/main/MachineDiagonal.lean) halts with the right answer on just these outputs, run that printer followed by its simulator. This decides PCP, a contradiction. [ScanMachine](ScanMachine.lean) proves the image restriction, the order-five restriction and the unrestricted statement. It also rules out deciding the language of bit strings. The image version imposes no behavior on invalid encodings.

## Reproduce

Use Lean 4.34.1 via elan and Python 3.12. Run the following from the repository root.

```sh
python3.12 -B research/scans/check.py
```

The [upstream work by Takeshi Tsukada](https://github.com/agent-tsukada/hom-lean) is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). We use those modules unchanged. The separate translation adapts the representation of terms and equations.

The checker downloads the pinned upstream source from GitHub and verifies the paths and contents of the Lean files. It also accepts `--archive PATH` for an offline source archive. It compiles only the required imports into a clean directory because some module names in the two projects overlap. The core Lean 4.33.1 build remains separate.

At integration we built upstream revision `c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0` from a clean checkout. Its audit covered 8,856 logical declarations in 174 modules. The combined proof imported 103 upstream modules, six existing repository modules and 14 transfer modules. The audit of that dependency closure covered 7,307 logical declarations in 123 modules. It allowed only propext, Classical.choice and Quot.sound. The [receipt](verified.json) records the 72 named transfer theorems and source digest. Fresh kernel replay passed on ScanMachine.
