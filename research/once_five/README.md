# The one-occurrence boundary

**Decidable up to order six. Undecidable at seven.** The negative side
already holds for one equation, one atom, no input constants and the
fixed target Church one, `λf x. f x`. The unknown occurs exactly once
both literally and in the β-normal η-long left side. The positive side
needs only the normalized count and works for every closed target.

* [Exact joint statement and verification](boundary/README.md).
  In the hard family the unknown and maximum left subterm both have
  order seven, before and after normalization. The target has order three.
* [Decision procedure for arbitrary rigid inputs](rigid/README.md).
  There is no bound on other subterm orders. Witnesses may use any
  extra symbols and may re-enter callbacks without restriction.
* [Ordinary proof](six/argument.md), [typeset section](manuscript/section.tex),
  [literature comparison](literature.md) and [review](six/review.md).
  The hardness result uses Takeshi Tsukada's reduction via the local
  fixed-target construction. The decision procedure is independent.
* [Pure order-six proof and finite checks](six/README.md). The original
  argument below reaches five by a different compilation.

## Original result through order five

**Decidable.** [The Boolean algorithm](OnceFive.lean#L35) and
[its correctness theorem](OnceFive.lean#L92) cover any pure equation
whose only unknown has order at most five and occurs once in the
β-normal η-long left side. The theorem allows any number of base types
and any closed pure target. [Both counts](OnceFive.lean#L105) gives
the exact order-five promise in the issue. There is no need to fix
the target across instances.

* The order of an atom is one. The order bound concerns the unknown.
  The maximum order of an input subterm is **unbounded**. A closed
  target can have arbitrarily high type. Even with a fixed target,
  an erased redex can involve an arbitrarily high type.
* Solutions in [Solvable](../../formal/Search.lean#L16) can use other
  constants and atoms without any order bound. The same algorithm
  decides [open solutions](OnceFive.lean#L101). This theorem makes no claim about
  restricting solutions to pure terms.
* The [ordinary proof](proof.md) also treats rigid input constants.
  The first formalization handles pure inputs. The [extension](rigid/README.md)
  covers arbitrary rigid inputs by a different argument. The Lean
  code works directly with the repository's typed syntax. There is
  no separate formalization of a Turing machine on input strings.
* The proof uses the local fourth-order finite model and ground
  support theorem. It has no dependency on either undecidability
  reduction. In particular, this is separate from issue 5.
  [C208](../fixed_target/FixedOnce.lean) is the order-seven upper
  bound on the first possible undecidable order in this pure family.
  [The new proof](six/README.md) settles order six.

## An example

Let o be an atom, U = o → o, K = U → U → o, A = K → o and Z : A → o.
The respective orders are 1, 2, 3, 4 and 5. Consider

```text
λf x. Z (λk. k f (λ_. x))  =  λf x. f x
```

Take Z = λh. h (λp q. p (h (λr s. q junk))). The inner call ignores
both new arguments and uses the outer q, so it yields x. The earlier
p supplies f. Here junk may be a term over other rigid symbols.
The maximum input subterm order is five. In the
[checked example](OnceChecks.lean#L87) the maximum witness subterm
order is seven. Replace the supplied f by identity and no solution
exists. The entire left side is then independent of f. The target
distinguishes constant zero from constant one.

Here is the point of specialization. A call of h whose own f and x
do not reach the answer can still run an essential callback.
For h = λk. k I I, the expression h (λp q. p z) returns z even
though h supplies no visible output name. Deleting the whole call
loses z. We only replace *external names* of h by spare functions.
This leaves the control flow of h available.

## Proof route

**Route, 15 December 2026.** Start from the long equation. Isolate its
one call, label each use of a parameter in a long solution separately,
and normalize with the labels. Keep the uses which account for heads
of the answer. At every other use, specialize the actual argument by
removing its external names. Compile these closed terms by substitution
at order at most two. Keep ground applications as redexes. Finish with
finite saturation on small contexts. Check the two critical steps
separately, preservation under simultaneous erasure and the context
bound after specialization.

This work is for [issue 6](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/6)
on base `2383660b3492d17202fb7bb29f25ed88eeb00b0e`. It leaves the
[problem](../problem.md), shared registers and existing proofs unchanged.

## How to read the Lean proof

1. [Follow the unique occurrence](OncePath.lean#L151) through the
   normalized left side. Outside its spine every head on the path is
   neutral. On the spine accumulate the actual arguments, which may
   mention surrounding binders. The unknown is de Bruijn level zero.
2. [Retain depths](OnceSupport.lean#L161) from the ground run of a
   proposed solution. Argument depth increases when moving into any
   argument and stays fixed on the function side and through lambdas.
   At most H depths suffice, with H the head count of the long target.
   Replacing the external variables of the actual tuple by spares at
   **all other depths simultaneously** preserves the answer.
3. [Compile the resulting term](OnceDepth.lean#L55). Only retained
   depths need extra function variables. [At order two](OnceCompile.lean#L48)
   a term that behaves correctly on represented arguments has a
   representative itself, by opening just ground variables. This is
   why the callback bound is three and the unknown bound is five.
   [Point](OncePoint.lean#L84) uses the finite model of the whole target.
4. [Finite saturation](OnceRaw.lean#L78) gives a height bound for
   terms that can include redexes. [Packing](OnceRaw.lean#L92)
   uses the repository's Ground.fit theorem. The model compares
   actual terms and never treats a bare table as a solution.
5. [Search completion](OnceFive.lean#L58) closes the representative
   and transfers agreement back to the original literal equation.
   This is a termination bound in principle. The full table search is
   far too large to use as a practical solver.

## Failed approaches and limits

A let-bound copy of a query may hide two calls. [Two checks](OnceChecks.lean#L79)
start with count one and finish at two or zero. The syntax test must
look at the long form. The converse issue also matters. One literal
occurrence need not restrict the number of times a solution calls h.

The first proposed row dispatch used a projection as a row index.
Even the two rows with the same available f and x and demands x and
f x become trivial if the candidate can see the index. With
p₀ = λs t. s and p₁ = λs t. t it returns p x (f x). Without the index
the very same arguments cannot give both distinct results. Thus
this dispatch does not preserve simultaneous solvability. More
generally the decision theorem rules out any effective answer-preserving
reduction of an undecidable problem to the promised pure fragment.
The simultaneous system referred to in C208 is due to
[Takeshi Tsukada](https://hexagonmath.org/pdf/2612.02069v1#page=4).

Passing the full order-five query as an argument to a checker costs
one order. Passing that checker to the new unknown costs another.
This explains the increase in C208. No such wrapper is used here.

## Checks on the scoped branch

Run from the repository root with Python 3.12 and Lean 4.33.1.

```sh
python3.12 -B research/once_five/trials.py
python3.12 -B research/once_five/verify.py
```

* **Finite tests PASS.** [Independent word evaluator](trials.py),
  644 bodies through five steps plus a terminal, six supplied
  operations, 3,864 runs, 433 Church-one outputs. All 105,338 masks
  retaining the observed labels preserved the word. Deleting whole
  unretained calls changed the result in 2,168 runs. This is a bounded
  check on a unary family. It proves no search bound.
* **Lean PASS.** Fresh serial elaboration of 50 modules including
  [the examples](OnceChecks.lean), warning errors enabled, Lean commit
  `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. All 364 named theorem
  audits passed, including 61 here. The union was `propext`,
  `Classical.choice`, `Quot.sound`. The example verdicts follow by
  proof, without running the full enumeration.
* **Fresh replay PASS.** `leanchecker --fresh -v OnceChecks` on the
  combined dependency closure. Lean source digest
  `a19b2ae3413f1584e1499f1585b7012326f7008fbc0220c6b5f468354159f1d9`
  using [the scoped verification script](verify.py).
* **Second kernel PASS.** Run
  `python3.12 -B research/once_five/second_kernel.py --checker "$HOME/.local/share/lean/4.36.0"`.
  All 364 roots were present. Lean 4.36.0 and Nanoda accepted 3,480
  declarations. Export SHA256
  `1bc805076a211eb551014376514c0e5519b4e4efec59a655b86736db6146b401`.
* **Not run.** Human review, the full repository suite and integration.
  This branch has no shared register updates. The base tree has no `scripts/reproduce.py` or
  `research/registry.json`. The scoped checks above are the evidence.

This particular compilation stops at five. An order-four callback can
receive an order-three argument whose leading lambda binds a function. The [minimum-price proof](six/argument.md) handles this case.

## Standalone proof section

[Section source](manuscript/section.tex) and [standalone wrapper](manuscript/preview.tex).
From the repository root, run

```sh
mkdir -p research/once_five/.build/typeset
tectonic --untrusted --outdir research/once_five/.build/typeset \
  research/once_five/manuscript/preview.tex
```

The three-page preview was checked with Tectonic 0.17.0 and Poppler
26.06.0. The links use the proof revision `7643de2`. The generated
PDF stays local. No shared paper was changed.

The section also passed a local layout test against the main paper
at `f5fb091`. In a temporary copy, the insertion point was immediately
after the fifth-order section, before the section on pure fixed targets.
Defining `\oncebreak` as `\newpage` in the wrapper put the insert on
pages 5 to 7 of the 11-page test document. All three inserted pages
were rendered and inspected. This tests layout only.
