# An independent proof of undecidability by queues

**[No deterministic tape machine decides higher-order βη matching](AdvPackMachine.lean),
even for the one fixed target `λf x g. g (f (f x))`.**
The [diagonal argument](diagonal.md) constructs a counterexample for
each proposed machine. Lean checks the simulation, the printer for
the entire matching problem and the contradiction. It uses no external
undecidability theorem.

[One occurrence of the unknown](origin.md) suffices with this same
target if its order is raised to ten. The proof handles nested calls
by recording which observer supplied the answer.

The key [equivalence](AdvReduction.lean) turns acceptance by a finite
binary queue machine into solvability of [one equation](equation.md).
The [one unknown](AdvScope.lean) has order eight. Its register arity
grows with the machine. [Both sides and a complete family of witnesses](AdvBareWitness.lean)
use just two ground atoms and no constants. The converse covers
arbitrary well-typed replacements. Open solutions give the same answer.

Takeshi Tsukada's [earlier preprint](https://hexagonmath.org/pdf/2612.02069v1#page=4)
gives a stronger bound of order five with one atom. The queue reduction
was developed independently. Its proof imports only the repository's
Lean foundations and the files here. The [order-five transfer](https://github.com/mhenglein/TLCA-21-higher-order-matching/tree/main/research/scans)
and [fixed-target extensions](https://github.com/mhenglein/TLCA-21-higher-order-matching/tree/main/research/fixed_target) use Tsukada's work.
The negative answer contradicts [Stirling's decidability claim](https://lmcs.episciences.org/757/pdf#page=3).
[Issue #2](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/2)
tracks this route and its checks.

## Research route

Start with [the original equation](equation.md) and [control extraction](control.md).
The [fixed target proof](packed.md) compresses all the original tests
to one Church numeral observed through a function g.
The remaining links are the [numerical interface](guard.md),
[mode comparisons](gates.md), [typed operations](engine.md),
[proof for reused states](graph.md) and [queue machine](queue.md).
The [initial proposal](candidate.md) gives intuition. Its verified
successors take precedence.

The [machine proof](diagonal.md) uses the queue equivalence directly.
As a separate application, [Source.reduction](AdvThue.lean) translates
[finite directed word reachability](source.md) into matching. That
application also gives a shorter argument if one takes the classical
undecidability of word reachability as given.

## Earlier results

One closed term solves all five tests in the direct βη transfer of
a published β-only reduction. This leaves the original β-only theorem
intact. The fresh first-order guard with arbitrary tests for single
leaves also gives a decidable class. An example shows why that proof
breaks when one argument can pass a value to another.

Earlier steps cover [hidden bits](hidden.md), [sequential tests](sequential.md),
[numerical calibration](calibration.md), [branching](branching.md),
[switches](switches.md), [colour choices](colours.md) and
[conjunctions](conjunction.md). All use the [same checker](#reproduce-the-checks).

## One negative source, one positive equation

Use the two rules `00 → 10` and `01 → 11`. The final letter never changes.
No nonempty word of zeros reaches a word of ones.
[AdvSource.mismatch](AdvSource.lean) checks this invariant and the
positive answer to the translated βη equation.

The source example, symbol types, five tests and packaging come from
Andrej Dudenhefner, [extended version, Example 2.20 and §3](https://arxiv.org/pdf/2602.02091v2#page=6).
[Remark 2.14](https://arxiv.org/pdf/2602.02091v2#page=5) already warns that
η defeats the shape argument on a smaller example. Here is a witness
for the full [Lemma 3.21 and Theorem 3.22](https://arxiv.org/pdf/2602.02091v2#page=12).

Let κ take one ground argument per extended symbol, returning a ground
result. Write πᵢ for the ith projection. For each rule count L and alphabet
size, use the following term. The tuple s contains one ground variable per
symbol. The symbol $ marks the start, • is the separator and ⊤ is the
constructible symbol.

```text
M = λr₁ … r_L z₀ z₁ z⋆ p s⃗. z₁ b₀ … b_last
bⱼ = sⱼ                             if j ≠ 1
b₁ = (p π_⊤) c₀ … c_last
c_• = s_$       c₁ = s₀             cⱼ = s₁ otherwise
```

Each δᵢ sends π_⊤ to πᵢ. This gives the five answers below.

| Test | z₁ | p | Result before η |
| --- | --- | --- | --- |
| F | fresh u | identity | λs⃗. u s⃗ |
| H | π₁ | δ_• | π_$ |
| G at • | π₁ | δ_• | π_$ |
| G at 1 | π₁ | δ₁ | π₀ |
| G at 0 | π₁ | δ₀ | π₁ |

Only F needs η. Its body forwards every argument to u. The other
rows select b₁. The program never uses r₁ through r_L, z₀ or z⋆.

[AdvBypass](AdvBypass.lean) checks the typed term, the δ calculation and
the replies. [Equation.all_systems](AdvEquation.lean) checks one shared
witness at the full type with the five tests under a common binder.
It takes the left side after contracting the leading redex applying the
tester to the unknown. The F, H and G tuples of ignored parameters may
be *any* well-typed closed terms. This quantification covers the source
definitions without reimplementing the rewriting evaluator. The Lean
theorems use the repository's βη theory throughout. The distinction
between the two β-normal forms in F is by inspection.

## Can more tests repair the transfer?

A guard is a test `X A u = u t₁ … tₙ` where the bound variable u has
type oⁿ → o. Here o is any one atom. The other parameters A have arbitrary
simple types, possibly using other atoms. Neither A nor the children tᵢ
contain u. X cannot use it except through the marked argument. Each row
can bind its own names. The position of the marked argument is the same
across rows. We write it last, after permuting the arguments if needed.

Keep any finite number of ordinary tests on X that ask for one ground
variable or constant, called a **leaf**. Their inputs are unrestricted.
For each guard, replace it by these tests, with q fresh and ground.

```text
X A πᵢ    = tᵢ      for each i
X A (K q) = q       where K q ignores all n inputs
```

The two lists have the same solvability status, even with structured
children. In the forward direction, substitute each input for u. For
the converse, fix the other parameters in the notation. Given any
solution S of the new tests use

```text
R(S)(z) = S(K(z (S π₁) … (S πₙ))).
```

On a guard, the inner copies give the requested children. The test at
K q lets the outer S return their application under the fresh head.
We still have to keep every ordinary test.

The repository's [cellular semantics](../../formal/Signals.lean) uses
bits to detect a particular ground leaf. On any realizable input, z
acts on bits as a constant or a projection by
[routing](../../formal/Routing.lean). In the constant case, K passes
that same function back to S. In the projection case write b = S πᵢ.
If b is true then πᵢ ≤ K b. If b is false then K b ≤ πᵢ.
Monotonicity in each case gives S(K b) = b. Thus the rebuilt term
agrees on every bit observation. This includes ordinary tests supplying
a proper constructor to z.

* [AdvRows](AdvRows.lean) closes row-local names and packs the rows
  into one positive matching problem with a closed target.
* [AdvRebuild](AdvRebuild.lean) proves bit agreement and preservation
  of ordinary leaf tests.
* [guards_iff and solve_iff](AdvGuards.lean) give the equivalence and,
  when all tᵢ are leaves, a decision by one call to the existing
  [cellular solver](../../formal/CellDecision.lean). Opening the κ
  arguments in the five tests gives precisely this form.
* [AdvExamples](AdvExamples.lean) checks both answers, why the stop
  test and outer S matter, and how repeated visits escape a simple count.

## Where the simple generalization fails

Let a and b be distinct ground constants. Change the marked type to
`o → (o → o) → o`. Put `D = λx k. k x`. Consider the two demands

```text
X u = u a id       for a fresh u
X D = b
```

The first demand at u = D forces a, so the pair is impossible. Try
testing the first argument, testing the second argument at every y,
and stopping at every q. The following S passes all these tests and
the ordinary demand at D.

```text
S z = z a (λ_. z b id)

S (λx k. x)     = a
S (λx k. k y)   = y
S (λx k. q)     = q
S D             = b
```

D passes a value between the arguments. The separate probes lose that
dependency. [AdvReentry](AdvReentry.lean) proves the false positive for
the packed equations. It refutes this proposed generalization only.
A reduction would still have to force arbitrarily many consistent
dependencies while excluding every unintended witness.

## Reproduce the checks

With the repository's [Lean toolchain](../../formal/lean-toolchain)
and Python 3, run from the repository root

```sh
python3 -B research/undecidability/check.py
```

The [targeted checker](check.py) builds these files and all their Lean
dependencies in a fresh temporary directory. It treats warnings as errors,
checks the axiom dependencies of each new theorem against the repository's
three allowed core axioms, then runs `leanchecker --fresh`. The main
verification script and its inventory are unchanged.

### Independent export check

A second check uses the Lean 4.36.0 distribution with `leanexport`,
`leanchecker` and `nanoda_bin` in the same bin directory. Supply its
absolute path as the only argument.

```sh
python3 -B research/undecidability/check_export.py /path/to/lean-4.36.0/bin
```

[The export checker](check_export.py) rebuilds the same sources in a
fresh directory. It checks that each requested theorem occurs in the
export and that every axiom is permitted. The Lean kernel and Nanoda
then check the same proof data. The newer compiler warns about renamed
conditional lemmas. Use the pinned version above for the separate
warnings-as-errors check. Neither script changes the working tree.
