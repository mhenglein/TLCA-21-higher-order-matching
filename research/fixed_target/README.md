# Matching a fixed identity

**One equation with no constants anywhere in the input suffices.** There is one base type `o`, a single order-five unknown and a fixed target `λ f. f`, where `f : o → o`. Order starts at one for a base type. We use ordinary simply typed terms modulo βη. The unknown can occur many times on the left. Its type may vary with the instance.

## What this adds

Takeshi Tsukada gives the negative answer to TLCA 21 and the fifth-order reduction in [Undecidability of Fifth-Order βη-Matching, Theorem 1.6](https://hexagonmath.org/pdf/2612.02069v1#page=4). This extension uses his binary Post correspondence problem (PCP) reduction and the repository's [scan transfer](../scans/README.md). Its contribution is to remove the rigid signature and make the entire target constant across instances. The method uses the [multiplication lemma](../undecidability/AdvProduct.lean#L368) from the [independent queue construction](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/2).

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

## Three more fixed targets

Use `I = λ x : o. x`. Write `p` for a binary rigid symbol. Each row of the table is a separate reduction. All three keep one order-five unknown and admit a pure witness whenever they have any solution.

| Rigid input symbols | Left side or sides | Fixed right side or sides |
| --- | --- | --- |
| `c : o → o` | `λ x. Q I (Q c x)` | `c` |
| `a : o`, `c : o → o` | `Q I a`, `Q I (Q c a)` | `a`, `c a` |
| `a : o`, `p : o → o → o` | `p (Q I a) (Q I (Q (p a) a))` | `p a (p a a)` |

The first row uses a λ-bound abbreviation for Q so the rigid symbol occurs just once on each side. The two ground tests in the middle row **share one substitution**. [Tsukada's Proposition 1.8(i)](https://hexagonmath.org/pdf/2612.02069v1#page=46) gives decidability for a single ground equation over that same signature. Together these give a sharp count of two for ordinary ground equations. This statement allows repeated unknowns on the left. It leaves open whether at order five two equations of the special form `X u₁ ... uₙ = v` with closed arguments suffice.

Here is why the tests work even for arbitrary replacements. Interpret a as zero, c as successor, and `p u v` as `v + 1`. Every other rigid head returns zero. Give Q the step adding d and the input n. [FixedView](FixedView.lean) proves its value is always

```text
k + m d + (if live then n else 0)
```

The same k, m and live flag work for every d and n. A second interpretation in the same proof shows that if k is zero and the input survives, the term is βη-convertible to Church m. This implication is essential. Merely knowing a term's value at a few natural numbers would not justify replacing it by a numeral.

* The first ground test forces k to be zero. If the input were discarded, the second test would give zero as well. With the input retained the second test forces m to be one.
* At unary type the required output is `n + 1` for every n. A discarded input would give a constant. A retained input requires `2k + m = 1`, hence k is zero and m is one.
* Injectivity of the rigid head p gives the two ground tests with `p a` as the successor.

[FixedTests](FixedTests.lean) proves the test equivalences. [FixedBounds](FixedBounds.lean) composes the reductions and proves the open and pure versions. [FixedRestrictions](FixedRestrictions.lean) checks the literal targets and allowed syntax.

## All pure targets through order three

[The normal form of the target decides which problem you have](functional.md).
For example, `λf x. x` is decidable, while `λf x. f x` is undecidable.
For every closed pure target of order at most three over one atom,
remove the leading lambdas from its long normal form. A leaf gives
a decision procedure at all orders. An application gives
undecidability at order five, or at order seven with just one
occurrence of the unknown before and after normalization.
[The Lean theorem](FixedWordClass.lean#L115) includes trees with
branching and any number of bound letters.

At any order, [one open argument suffices](functional.md#a-test-that-works-at-every-order).
For example, `λh. h (λx. h (λy. y))` is hard. The same h does two
jobs in the test. The [Lean theorem](FixedWordEdge.lean#L235)
leaves `λh. h (λx. x)` unresolved. For that target, Lean
[combines tests and allows just one occurrence](child.md). A
[reduction from that one target](child.md#from-j-to-any-target-with-closed-arguments)
reaches all remaining cases, regardless of their order. The
[typed PCP reduction to the identity child](branch.md) uses one
order-six unknown. It recovers an exact depth test from two inequalities.

## One occurrence in one equation

[Church one is enough at order seven](FixedOnce.lean#L112) even if
the unknown must occur once, as the head of a single call, before
and after normalization. For the product Q above, put `I = λx.x` and use

```text
λf x. Z (λy. Q[y] I (Q[y] f x)) = λf x. f x.
```

The [printed term](FixedOnce.lean#L76) binds the two uses of Q by one
lambda. The [type and two occurrence counts](FixedOnce.lean#L25) refer
to the input. The witness for Z is free to nest calls. The
[one-call lemma](../undecidability/numeral.md#preserve-the-exact-target)
proves that nesting cannot introduce false positives.
[Pure solutions](FixedOnce.lean#L54) and [open solutions](FixedOnce.lean#L70)
give the same decision problem on this family. This application uses
Tsukada's PCP reduction through Q. The independent queue proof
starts at Church two and uses order nine for one occurrence.

## Two interpolation rows

If each left side must have the form `Z F` for one closed argument F, [two rows still suffice at order seven](interpolation.md). The proof handles all nested uses of the argument inside Z. The order-five results above allow more general left sides.

## Classification of fixed ground targets

[Every fixed list of constructor trees over a, c and p admits a classification](ground.md). For example, matching `c (p a a)` is decidable at every order. Matching `p a (c a)` is undecidable already at order five. The theorem includes both the general subtree algorithm and the hard case for every remaining list.

## Pure contextual equivalence

[Observing one Church numeral](observation.md) gives a second decision boundary. Test whether two closed pure terms agree in every pure context on the single observation “equals n”. For zero the problem is decidable at every order. For every fixed positive n it is undecidable already on terms of order six.

## Machine statements

[FixedMachine](FixedMachine.lean) proves that no tape machine can halt with the correct answer on all inputs in each of the four classes. The results require no behavior on malformed inputs, or even on well-formed inputs outside the promised class. The proof separately treats the languages of bit strings. For the identity target it includes the problem restricted to pure solutions. For each class it also rules out a finite tree program that halts exactly on negative instances. That last argument applies the printer to a program's own description and uses Tsukada's `Diagonal.self_iff`.

The four tape-machine theorems in namespace `Matching.Fixed` are `identity_undecidable`, `unary_undecidable`, `two_undecidable` and `binary_undecidable`. The three single equations use [the same printed syntax as the scan transfer](../scans/ScanSyntax.lean). [FixedPairBits](FixedPairBits.lean) encodes a shared unknown type and two pairs of ordinary terms and proves that parsing recovers the input.

[FixedRender](FixedRender.lean) tracks the two new indices through all source binders. [FixedFormat](FixedFormat.lean) proves the exact output formula for the product. [FixedTemplates](FixedTemplates.lean) and [FixedPrinter](FixedPrinter.lean) adapt the pattern of Tsukada's `Computability.Printing`, `Computability.Templates` and `Computability.PCPPrinter`. Only the input label tests vary inside a closed argument template. Finite tables give the correct code under the new binders for every combination of these tests. [FixedOutput](FixedOutput.lean) proves that the programs print the literal bits of each resulting matching problem. The proof uses Tsukada's machine simulator and diagonal argument without changes.

## Reproduction and scope

From the repository root use Python 3.12 and Lean 4.34.1.

```sh
python3.12 -B research/fixed_target/check.py
```

The default starts from source and runs up to four Lean processes.
Use `--jobs 1` for a serial build. For repeated local checks, add
`--reuse` to cache trusted local objects and still run fresh kernel
replay. Use `--edit` to check changes and audit the theorems while
skipping replay. Both modes verify the archive and the source digest.
Their cache is separate from the independent Lean 4.33.1 proof.

An offline copy of the [pinned archive](https://codeload.github.com/agent-tsukada/hom-lean/tar.gz/c8cca21368a79930f02e1c1b6820177605063cb56a18bb17fe2ae0ccd26d18f0) can be supplied with `--archive PATH`. The checker verifies the upstream Lean sources, compiles all dependencies in isolation, audits local theorems for dependencies outside Lean's three standard axioms, and replays the combined imports once in a fresh kernel. The [upstream formalization by Takeshi Tsukada](https://github.com/agent-tsukada/hom-lean) is used unchanged under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

No priority claim is made for the new bounds. See [issue 3](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/3) for updates.
