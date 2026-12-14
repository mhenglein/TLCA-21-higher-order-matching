# Matching a fixed identity

**One equation with no constants anywhere in the input suffices.** There is one base type `o`, a single order-five unknown and a fixed target `λ f. f`, where `f : o → o`. Order starts at one for a base type. We use ordinary simply typed terms modulo βη. The unknown can occur many times on the left. Its type may vary with the instance.

## What this adds

Takeshi Tsukada gives the negative answer to TLCA 21 and the fifth-order reduction in [Undecidability of Fifth-Order βη-Matching, Theorem 1.6](https://hexagonmath.org/pdf/2612.02069v1#page=4). This extension uses his binary Post correspondence problem (PCP) reduction and the repository's [scan transfer](../scans/README.md). Its contribution is to remove the rigid signature and make the entire target constant across instances. The method uses the [multiplication lemma](../undecidability/AdvProduct.lean) from the [independent queue construction](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/2).

* [FixedIdentity](FixedIdentity.lean) proves `Matching.Fixed.stated` directly from the nonempty tile sequence definition. `open_reduction` also permits open solutions in an arbitrary context.
* [FixedPure](FixedPure.lean) verifies all type and symbol restrictions, including the types inside the terms. A solution exists exactly when one exists in the pure one-base language, even if arbitrary additional atoms and constants are permitted.

## How the reduction works

Take Tsukada's list of ground equations with common unknown `X : T`, base constant `a` and successor `c`. Each target is either `a` or `c a`. Replace `X` by a new unknown `Y : (o → o) → o → T`. For each left side L, form

```text
q = λ f x. (λ X. L[c := f, a := x]) (Y f x)
```

The extra arguments let the solution use the same step and base as the row. They leave the maximum order of the unknown at five. [FixedAbstract](FixedAbstract.lean) implements this operation with typed variables under binders. [FixedRow](FixedRow.lean) proves its evaluation rule.

For a target `a`, ask that the Church successor of q be one. For `c a`, ask that q itself be one. Multiply all the resulting factors using `λ s t f. s (t f)`, with Church one as the empty product. Call the result Q. By [FixedFactor](FixedFactor.lean), Q is one exactly when all the requested tests hold. Church one is η-equivalent to the fixed target.

The converse needs care. A solver may supply a term with extra rigid symbols and auxiliary types. The multiplication lemma works on **all** closed terms of numeral type. It uses a counter with an extra failure value to detect surviving rigid heads. Recover a source solution by applying Y to `c` and `a`, then interpreting any extra symbols by the [scan collapse](../scans/ScanCollapse.lean). The row lemma proves all original tests for this same solution.

## Reproduction and scope

From the repository root use Python 3.12 and Lean 4.34.1.

```sh
python3 -B research/fixed_target/check.py
```

An offline copy of the [pinned archive](https://codeload.github.com/agent-tsukada/hom-lean/tar.gz/c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0) can be supplied with `--archive PATH`. The checker verifies the upstream Lean sources, compiles all dependencies in isolation, audits local theorems for dependencies outside Lean's three standard axioms, and runs fresh kernel replay. The [upstream formalization by Takeshi Tsukada](https://github.com/agent-tsukada/hom-lean) is used unchanged under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

This stage verifies an explicit total translation and its correctness. The inference of undecidability uses binary PCP undecidability and the computability of these finite syntax operations. A machine checking the translation on encoded inputs is a separate step. No priority claim is made for the new bounds. See [issue 3](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/3) for updates.
