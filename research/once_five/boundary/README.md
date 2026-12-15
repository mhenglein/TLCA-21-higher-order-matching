# The same single-occurrence problem at orders six and seven

**The exact boundary is 6/7.** The [joint Lean theorem](PrintedOrder.lean#L165)
uses a single predicate at both orders. Atoms have order one.
The target is literally Church one, `λf x. f x`. Neither extra symbols
in the witness nor repeated calls by the witness are excluded.

| Restriction | Decision side | Undecidability side |
| --- | --- | --- |
| Unknown | One of order ≤ 6 | One of order 7 |
| Literal count | Can require 1 | 1 |
| Count after β-normalization and η-long expansion | 1 | 1 |
| Maximum left subterm order | Can require 6, or leave unbounded | 7 in the actual printer, also 7 after normalization |
| Maximum target subterm order | Can require 3, or leave unbounded | 3 |
| Input symbols | Can require one atom and no constants | One atom and no constants |
| Target | Any closed target, including Church one | Church one |

This gives an answer to [issue 6](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/6).
The distinction between five and six is about proof methods. The
[order-five compilation](../proof.md) handles fewer callbacks than the
[order-six minimum argument](../six/argument.md). Both decide their
stated fragments. The first undecidable order for this fixed target is
seven. Some other targets are decidable at all orders. See
[FixedAll](../../fixed_target/FixedAll.lean).

## Exactly what was checked

* [Exact](ExactOrder.lean#L19) requires a single order-n unknown, a
  literal Church-one target, purity of both sides over the distinguished
  atom, and both counts. The equality of the two existing count functions
  is by induction on **all** codes. [Threshold](ExactOrder.lean#L43)
  combines [the Boolean solver](../rigid/RigidSix.lean#L61) with the
  existing [C208 machine theorem](../../fixed_target/FixedOnce.lean).
* [Limited](PrintedOrder.lean#L159) also requires the maximum subterm
  orders to equal n on the left and three on the right. The negative
  result uses the original C208 bit printer unchanged. Each of the 32
  fixed query templates and all five compiled constraint forms have
  exact maxima 2, 4 and 3 in the root, allocation and reader terms.
  [The argument](PrintedOrder.lean#L39) handles every alphabet length
  and all Boolean tests on the current label. Every source row has
  maximum at most five. Abstracting the row unknown introduces an
  order-six redex. The product stays within six and the outer call
  gives exactly seven. This covers all subterms, including erased ones.
* [NormalInput](NormalInput.lean) proves purity, the subformula bound,
  the lower bound from the surviving unknown, and equivalence for the
  typed left normalizer. [Long reduction](ExactOrder.lean#L109) gives
  both implications from binary Post correspondence for the normalized
  family, with both counts and both maxima. Only the original literal
  printer has a separate machine-level bit printing theorem.
* The negative side credits
  [Takeshi Tsukada's reduction](https://hexagonmath.org/pdf/2612.02069v1#page=4)
  via [the product and one-call construction](../../fixed_target/README.md#one-occurrence-in-one-equation).
  The checker consumes a fifth-order candidate and has order six.
  Passing it to the unknown costs one further order. By the positive
  theorem, no effective encoding of an undecidable problem can keep
  this single-occurrence promise through order six. This says nothing
  about the independent repeated-occurrence route in issue 5.

## Checks

The [original checks](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/5669e7a2ccf5edd75b07b131ed772038fc9cc85a/research/once_five/boundary/README.md#checks)
used separate Lean versions. The commands below use Lean 4.36.0 throughout.
The [script](check_boundary.py) uses Python 3.12, one Lean worker and
fresh output directories under `research/once_five/.build/`. The joint check
downloads the pinned hom-lean archive unless you supply `--archive PATH`.
After verifying the original archive it makes [two compatibility edits](../../scans/README.md#lean-436-compatibility)
in the temporary copy. Omit `--checker` to skip export and Nanoda.

```sh
L36="$(lean --print-prefix)"
python3.12 -B research/once_five/boundary/check_boundary.py \
  --compiler "$L36" --checker "$L36"
python3.12 -B research/once_five/boundary/check_boundary.py --joint \
  --compiler "$L36" --checker "$L36"
```

Both builds check the original fifth-order proof and the pure and rigid
sixth-order proofs. The first avoids external proof dependencies.
The joint build adds only the needed C208 imports. It does not build
the whole repository. Sources are indexed by group and relative name
using [the existing digest convention](../../scans/check.py#L40).
Axiom audits cover the original proof's named theorems, every named
theorem in this workstream and, in joint mode, every named theorem in
FixedOnce. Fresh replay includes the full import closure. Export
includes the roots and their dependencies. The two export kernels read
the same proof. A second kernel does not check the interpretation of
the mathematical question.

| Check | Decision only | Both endpoints |
| --- | --- | --- |
| Lean compilation | PASS, 4.36.0, 94 modules | PASS, 4.36.0, 255 modules |
| Named theorem audits | PASS, 462 | PASS, 495 |
| Fresh replay | PASS, `leanchecker --fresh -v NormalInput` | PASS, `leanchecker --fresh -v PrintedOrder` |
| Lean 4.36.0 default kernel on export | PASS, 3,851 declarations | PASS, 8,147 declarations |
| Nanoda on export | PASS, 3,851 declarations | PASS, 8,147 declarations |

Both axiom unions were exactly `propext`, `Quot.sound` and
`Classical.choice`. Both checks treat warnings as errors.

* Decision only. The 70 formal and 24 local Lean files had SHA256
  `fdd4114a61f3895460809334c5b20cfb718468c08b3a68fdd3da831adb1dd058`.
  Export SHA256
  `507641823bb972c177560140df773a8cb2561370159eabc0afe3d9b6bb42601c`.
* Joint. 85 formal, 26 local, 21 fixed-target, 14 scan, six queue and
  103 pinned external modules had SHA256
  `41a0ea6411f533135d98b3c06774f3fd00e955f3e6fbc6c23ff6ad31621ec00b`.
  Export SHA256
  `d038c8fb5176bdbf8062c13bd08e5358a750ee2295ccfd7fdb108d17538bb97e`.
* Lean commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`
  includes the exporter. The script verifies [pinned hom-lean](https://github.com/agent-tsukada/hom-lean/tree/c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0)
  by source hash. On arm64 macOS the 4.36.0 binaries had
  SHA256 `30ef5b70a29002c8835d6a44979876daad8c75380b7a95c05720750f403a0092`
  for leanchecker and
  `85daddc584afe0d8fa28e18d4c566219bc3c8ddd8b0d43b90285a8f5b35faf2c`
  for Nanoda.

### Negative control on the joint export

One additional local check used a copy of the joint export above.
This diagnostic is separate from the two standard runs. Resolve
`Matching.OnceSix.Boundary.printed_threshold` in the export's name
table. In the copy replace the theorem's proof index by its proposition
index, leaving the type untouched. On this exact export the single row
before the edit was

```json
{"thm":{"all":[71115],"levelParams":[],"name":71115,"type":1047419,"value":1047450}}
```

Changing only `"value":1047450` to `"value":1047419` gave SHA256
`5c12273b72e9b971c1fbb989177e3ba890fb36cbf5a753e61966d7b723837c91`.
Run the two export checks from [the export routine](../../scans/check_export.py#L76)
with the same toolchain and permitted axioms, from a fresh directory
without project objects.

* Lean rejected the copy, exit 1. It named the threshold theorem and
  reported a declaration type mismatch. The proposition has type
  `Prop`, where a proof of the conjunction was expected.
* Nanoda stopped with `assertion failed: self.def_eq(u, v)`, exit 101.
  Its diagnostic did not name the declaration.
* Both kernels then accepted the original joint export again from
  another directory without project objects. The original SHA256 was
  unchanged. No proof source or theorem statement was changed.

### Runtime examples

The [runtime file](examples/Runtime.lean) runs separately in both
checks. Its SHA256 is
`d54af046d62a069e714fcb1caa7b90a57a8101080159334b750abb9beaaa41a6`.
It contributes no declarations to the proof exports. The full solver
returns true at its computed height limit of 40 for the atomic equation
`X = c`. These are actual bounded searches on the larger cases.

| Input | Depth 6 | Depth 7 | Depth 8 | Independently proved |
| --- | --- | --- | --- | --- |
| Pure order-five live example | Miss | Hit | Hit | Yes |
| Pure order-five erased function | Miss | Miss | Miss | No |
| Pure order-six live example | Miss | Hit | Hit | Yes |
| Pure order-six erased function | Miss | Miss | Miss | No |
| Order-six occurrence below the order-eight constructor | Miss | Hit | Hit | Yes |
| Order-six live input with order-eight target head | Miss | Miss | Miss | Yes |
| Same with erased function | Miss | Miss | Miss | No |

A miss means **unknown at that depth**. The penultimate row has
a solution by [direct conversion](../rigid/RigidChecks.lean#L24).
The independent negative arguments use two interpretations of a
function, so they quantify over every substitution. The [fifth-order
trials](../README.md#checks-on-the-scoped-branch) and [sixth-order
trials](../six/README.md#evidence) check different finite families.

### Limits

The positive proof gives an executable function on typed terms.
The negative proof quantifies over tape machines working on the
printed bits of promised inputs. The positive algorithm and the
optional postprocessing normalizer have no additional bit-machine
formalization here. The full height bound is enormous. These checks do
not provide external peer review.
See [review scope](../six/review.md) and [prior art](../literature.md).
A remaining question is whether the two-site bound for Church one
can give a practical search through order six.
