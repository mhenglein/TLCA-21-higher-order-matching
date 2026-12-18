# Testing a target with closed arguments against J

**Ordinary proof for review.** This gives the direction from such
targets to J, using the [marked path proposal on issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9#issuecomment-7720432236)
and the [project's product at J](../../../research/fixed_target/child.md).
The [C212 test](../../../research/fixed_target/FixedWordTarget.lean#L303)
goes in the other direction. The path reduction here is independent
of the proposed [return bound](two_pass.md). Its application to
decidability at order five depends on that bound.

## Statement

Use a pure closed target R over one atom o. Inspect **every**
argument of every fully applied head in its β-normal η-long form.
Require each such argument to be closed. Equivalently, write each
node as an initial block of lambdas, a head, and all its children.
At each node the head must come from that node's own block.
This includes the terminal case of a head with no children.

Given any term t of the same type, construct a finite family of
pure contexts from R. Applied to t they give tests against

```text
I = λv:o.v               G = (o → o) → o
J = λg:G.g I .
```

For **each** well-typed simultaneous capture-free substitution
for the unknowns in t, the resulting term equals R modulo αβη
if and only if all tests equal J. The substitution can be open,
can use extra types and constants, and cannot use the fresh
parameters of the contexts. The contexts introduce no unknowns.
The same substitution must be used throughout. We can also
combine the tests into one equation, allowing repetition.
The order of every unknown is unchanged. This is no bound on
the types of subterms of the contexts. We use order one for o
and `ord(A → B) = max(1 + ord(A), ord(B))`.

The equivalence of the two target descriptions follows by
induction. The root is closed. In a closed argument the head
must be bound by its own initial block. Apply the condition
again to all its children. Conversely, if every node has this
property then every subtree is closed. In particular there
are no empty blocks on this tree.

## Construction and proof

In a test abstract one fresh g. Put `B = g (λu:o.g I)`. A losing
argument at type `A₁ → ⋯ → Aₙ → o` is the constant function
with those n inputs and body B. This includes n = 0. B is
different from `g I` and cannot be the fresh ground variable
passed under a g.

For each root-to-leaf path of length d > 0 and each internal
node i on this path use one test. Starting with t, apply the
current term at its entire initial block. Use losing arguments
except at the position of the expected local head. Supply there
the following selector, binding the arguments of that head.

* At an internal node, select the argument indicated by the path
  and continue on it with the next block of inputs. At i wrap
  this continuation in `g (λv:o. …)`. Keep v in scope in the
  rest of this test. At the other nodes add no wrapper.
* At the leaf the expected head is ground. Give it v.

If the root is itself a leaf use one outer `g (λv:o. …)`
around the block application and give v to the selected
ground parameter. These are finite, well-typed contexts.
Generate them with fresh internal names. There is no inspection
of t in designing the test. Applying the context to R gives J
on every row by reduction.

Conversely normalize the proposed solution of t before applying
these arguments. Compare its long form to R downwards. At the
first differing head on a path the binder blocks have the same
types, since the preceding heads coincide. The mismatch has
one of the following forms.

1. A different variable of this block, or an unused variable
   of an earlier block. It returns B on full application.
   This loses outside the marker and under it.
2. An extra free or rigid head. It remains rigid and cannot
   supply g or v. The fresh g and v are inaccessible to
   the solution.
3. An expected head of a proper ancestor i. Extend the path
   through the mismatch to any leaf of R and take the test
   marked at i. The earlier use already emitted g. This
   second use, fully applied with any children, emits another
   g inside the first one. It cannot supply v.

Indeed, through the common preceding heads the selectors reduce
to the indicated successive applications with precisely these
earlier assignments. Thus the mismatch fails a test even if
other tests erase it. Identical heads at all positions force
identical long forms up to binder names.

## One equation

For two tests T and U use the product

```text
λg. T (λa. U (λc. g (λv. a (c v)))) .
```

This is the [J product](../../../research/fixed_target/FixedWordChild.lean#L152).
After substitution normalize T and U with their respective
observer arguments still free. A head other than its observer
is rigid in each case, so success requires both heads to be
their observers. Write their arguments as `λx.M` and `λy.N`.
Under the resulting g, an additional observer head in M would
now return g through U. A rigid head there also cannot supply v.
Thus M must be x. The same reasoning forces N to be y.
Two identity arguments conversely compose to the identity.
This proof works for the same open substitution throughout.
A finite product packs the tests. Alternatively take their
conjunction at [preparation](rows.md#3-removing-nesting-from-the-input),
pooling the requests per unknown. Neither route assumes a
single occurrence.

## A necessary marker at each level

At `R = λk.k J`, of order six, the two tests are

```text
λg. t (λa. g (λv. a (λq.q v)))
λg. t (λa. a (λq. g (λv.q v))).
```

| Candidate t | Root marked | Inner node marked |
| --- | --- | --- |
| `λk.k J` | J | J |
| `λk.k (λh.k J)` | `λg.g (λv.g I)` | J |
| `λk.k (λh.h (λx.h I))` | J | `λg.g (λv.g I)` |

More generally let `R₀ = I` and `Rᵣ₊₁ = λh.h Rᵣ` with
the induced types. Then `ord(Rᵣ) = 2r + 2`. At any internal
node `λh.h C`, replace its child `C = λz.E` by
`λz.h C`, with a new z and the same h. Each node has just
one binder. The long term is wrong at this child's body.

Only the test marking the chosen node fails. If h is marked,
the double use emits two g's. For any other mark, h just applies
its argument to the one prescribed input at the next level.
The first application now ignores that input and calls h again
on the original child. This gives exactly the correct continuation,
even if the input carried the marker or the pin. Thus no one
of the r tests can be deleted from this list. This lower bound
concerns this construction only.

## Consequence and checks

If the proposed bound at J holds, this transfer gives a uniform
order-five decision for pure one-atom inputs with this entire
class of targets. This includes the order-four targets
`λH.H P₁ ⋯ Pₖ` with any nonempty list of closed projections,
of possibly different arities. The tests here do not require
R to have order four. Together with the [project's fixed-target
results](../../../research/fixed_target/functional.md) based on
Takeshi Tsukada's reduction this would put the first hard
unknown order at six for the nonterminal closed-argument
targets. The project already proves hardness at five for
an open argument anywhere, and decidability at all orders
for a terminal body. Those statements stand independently.

Run `python3 -B closed_paths.py` in this directory. The
[program](closed_paths.py) constructs the typed contexts
from the long code of the target alone. It compares them
and their product with direct equality to that target.
With Python 3.12.5 the checks covered 15 targets, 55 test
contexts and 1,458 normalizations against J. On the 1,066
pure comparisons the program also checks by head evaluation
and by the three-value observer. Cases include 99 older
head changes, 62 rigid changes, a β-redex as target,
a shorter η-form, and four substitutions into the same
nested order-five unknown, including ignored and used rigid
terms at an extra atom. The tower checks through r = 6 have
21 distinct single failures as predicted.

These checks concern the transfer only. There is no Lean
verification of this direction here.
