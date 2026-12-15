# One occurrence is decidable through order six

**The first undecidable order is seven.** This holds already for one atom,
one pure equation and the fixed target `λf x. f x`, where `f : o → o` and
`x : o`. The order counts the type of the unknown, with atoms at one.
[The new positive theorem](OnceSix.lean#L155) and the existing
[order-seven construction](../../fixed_target/FixedOnce.lean) give the two
directions. The latter relies on Takeshi Tsukada's PCP reduction.

This proof applies to **every** closed pure target, varying or
fixed, and to any number of base types. It puts no limit on other input
subterms. The threshold seven concerns the whole class and, separately,
the specific fixed target above. It does not say every target is hard at
seven. See [the other target classes](../../fixed_target/FixedAll.lean).

* [Later extension](../rigid/README.md) for arbitrary input signatures and
  [joint threshold](../boundary/README.md) including the original printer.
* [Ordinary proof](argument.md) and [prior work](../literature.md).
* [Lean, exact promise](OnceSix.lean#L170). Both literal count one and
  count one after β-normalization and η-long expansion can be imposed.
  Only the latter is required. Witnesses are unrestricted.
* [Finite tests and replay](#evidence). The bound proves termination.
  The table sizes rule out treating the enumeration as a practical solver.

## A call that re-enters

Take `R = (o → o) → o`, `K = R → R → o`, `A = K → o` and `T = A → o`.
These types have orders 3, 4, 5 and 6. Let Z have type T. In the left
side below expand the abbreviation a under the two binders.

```text
a = λk. k (λu. f (k (λv. u (v x)) (λv. u x))) (λv. x)

λf x. Z a  =  λf x. f x
```

A solution is `λh. h (λp q. p (λz. h (λr s. q (λw. junk))))`.
The inner k call repeats the callback with new arguments. The second h
call reaches back for the earlier q. Its answer ignores the junk.
Replace f inside a by identity and the left side cannot depend on f for
**any** substitution. This rules out the required answer.

[Lean checks](SixChecks.lean) both verdicts. The unknown has order six.
Both inputs have maximum subterm order six, the target has maximum
three, and the displayed solution with extra symbols reaches seven.
A separate example of the same order and fixed target requires a
constant somewhere in every witness. Another pair shows a let changing
one literal occurrence to two or to zero.

## Evidence

Run from the repository root. The second command includes a fresh build
of the original fifth-order proof, its examples and the order-six extension.
The checker path is the installation prefix of Lean 4.36.0. Put Lean
4.33.1 on PATH for elaboration. Omit `--checker` for Lean only.
For offline replay supply `--exporter PATH` with a local tar.gz of
[lean4export at the pin](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680).
The script validates both exporter sources by hash.

```sh
python3.12 -B research/once_five/six/trials.py
python3.12 -B research/once_five/six/replay.py --checker "$HOME/.local/share/lean/4.36.0"
```

**Finite tests PASS.** [The Python test](trials.py) enumerates 480
bodies through four constructors above a terminal and six arguments.
It checks 2,880 runs including 808 Church-one outputs. Explicit
capture-free β-reduction with site labels and a separate evaluation
by Python closures agree. There were 6,141 simultaneous checks,
3,261 single replacements and 12,105 β-steps in the replacement runs.
Every charged replacement and every β-step lowered the price.
Erasing the whole operation instead changed the answer 2,154 times.
These counts apply only to this finite family.

**Why size fails.** Write `D t = H (λp q. t)` with fresh unused p,q.
Take the fourth supplied H in the test,

```text
λk. k (λu. k (λv. u (v x)) (λv. u x)) (λv. v x).
```

Give Z the value x. The body `H (λp q. D (D (p (λz. Z))))` returns x
through Z. Replace just the outer H by its closed alternative, using a
spare for x. Reducing gives `D (D (D (D Z)))`. The body grows from 16
syntax nodes to 17. The prices before replacement, just after replacement
and after β-reduction are 1,317, 1,316 and 561. The second growth case
replaces Z with a spare. In all, 1,757 individual β-steps increased size.

**Lean PASS.** [Serial fresh build](replay.py) with Lean 4.33.1, commit
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, warnings as errors.
57 modules, 409 named theorem audits including 45 in OnceSix.
Lean source digest `c916ab8a6f8f9a1c8df8953eb6fb67df9a5420a4e7476764587c9e52e6009a76`.
The full union of axioms was `propext`, `Quot.sound`, `Classical.choice`.

**Fresh replay PASS.** `leanchecker --fresh -v SixChecks` on that build.

**Second kernel PASS.** [The export check](../second_kernel.py) found
all 409 named theorems among 3,633 declarations. The Lean 4.36.0 default
kernel and Nanoda from that distribution both accepted the export.
Its SHA256 on this run was
`a9a22fde31911e1f8baaee82cfae58abbcc97104f85d55731d42e6388da7f68f`.
The script prints platform-specific checker hashes. Both checks use
the same exported proof. Neither validates the choice of mathematical
statement or independently establishes the order-seven lower bound.

**Scope.** No Lean encoding of this positive procedure as a machine on
bit strings. No full repository suite, integration or change to the
shared paper. The later
[order check](../boundary/PrintedOrder.lean) bounds every subterm of the
original C208 printer as well as the order of the unknown.
