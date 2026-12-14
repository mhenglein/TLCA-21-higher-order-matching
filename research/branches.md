# One fixed order-five equation needs exponentially many tests below a prefix

This is a statement about positive tests **after fixing part of an answer**.
It sharpens the linear obstruction in [§§95–97](../paper/paper.pdf#page=95).
The equation itself has a solution that ignores every argument.

## The equation

Use one atom `o`, rigid `F : o → o` and `a : o`, and put

```text
D = o → o             B = o → o → o            K = B → D → o → o
I = λx.x              π₀ = λx y.x              π₁ = λx y.y
Y = λk:K. k π₀ (λz. k π₁ I z) a               : K → o
X : (K → o) → D → o
X Y F = F a.
```

Fix the prefix of the answer to be

```text
λy g₀. y (λq₁ f₁ z₁. ... y (λqₙ fₙ zₙ. U) ...)
```

where each `qᵢ : B`, `fᵢ : D` and `zᵢ : o`. For `n=0` the body is just
`U`. Allow any ground term `U` with free variables among these triples and
`g₀ : D`. We can also allow `y` in the syntax if we replace it by `Y`
before testing. A **row** assigns any closed terms of the right types
to these free variables and asks for either `F a` or `a` modulo βη. A list
forces the prefix if every body passing the list solves the equation with
that prefix. Rows are fixed independently of the body being tested.

**Theorem.** There is a body `Wₙ` such that the least length of a forcing
list passed by it is exactly `2ⁿ`. The minimum stays the same if we may
first replace `Wₙ` by any body passing all its successful rows. In fact
`2ⁿ` rows asking for `F a` are necessary even with unlimited tests for
individual ground leaves.

## A product indexed by paths

Start a binary tree with a unary variable and a ground term
`(g,v) = (g₀,a)`. At level `i`, use the head `qᵢ` with two children.
Their respective pairs are

```text
left  (fᵢ,v)             right  (g,zᵢ).
```

At a leaf with path `s` and pair `(gₛ,vₛ)`, put `gₛ` iterated `eₛ`
times on `vₛ`. The exponents are arbitrary natural numbers. Choose
all of them equal to one for `Wₙ`.

The result in the prefix is `F` iterated **the product of all exponents**
times on `a`. More generally, a subtree with incoming pair `(g,v)`
and its remaining prefix returns `g` iterated its own product times on
`v`. At a leaf this is the definition. If the left and right products
are `L` and `R`, the function passed as `fᵢ` in the left call is
`λz. gᴿ z`, with `z` fresh for the incoming values, by the induction hypothesis for the right call. The left call
iterates this function `L` times on `v`. This proves the formula, including
for an incoming function and ground argument containing rigid free names.
Only projections occur as selectors in this evaluation.

In particular `Wₙ` succeeds. Doubling the exponent at any one leaf
gives `F (F a)` and fails.

## A sufficient list

For every path `s` assign `g₀ = F` and put

```text
qᵢ = πₛᵢ            fᵢ = F if sᵢ = 0, I otherwise            zᵢ = a.
```

Ask for `F a`. The selected leaf of `Wₙ` has precisely this value.

Here is the substitution fact needed for sufficiency. If `P : D → o`
satisfies `P F = F a`, and `H a = F a`, then `P H = F a`.
Normalize `P` to `λu.R`. Substitution of the rigid `F` simply
relabels the heads `u`. Hence `R` is either `F a` or `u a`.

For an arbitrary body satisfying the list, proceed by induction on the
remaining prefix, with the earlier arguments already assigned. At a
split the right half of the list gives `k π₁ I a = F a` by induction,
where `k` includes the remaining prefix. Thus the actual argument
`H = λz.k π₁ I z` satisfies `H a = F a`. The left half gives
`k π₀ F a = F a` by induction. Apply the substitution fact to
`P = λu.k π₀ u a` to get `Y k = F a`. The case of no remaining
calls is the row itself. This proves sufficiency.

## What an improved body must contain

Take a long normal `U` passing every row that `Wₙ` passes. Substitute
the projections of a path for the first `j` selectors. Normalization
just prunes binary nodes. If `j < n`, the root of the result must be
`qⱼ₊₁`. Indeed, assign that selector first the constant binary function
returning `a`, then the one returning `F a`. Hold every other variable fixed, using
constant functions at the remaining function positions. The required outputs are
`a` and `F a`. No other head can produce both, since a rigid root stays
fixed and every other variable now ignores its arguments.

Consequently every full projection path reaches a separate occurrence
in the syntax of `U`. There may be extra calls of earlier selectors.
On the route to the selected occurrence we pass only selector nodes,
and the first call of every selector occurs in order. Two different
paths separate at their first different choice.

On a full path the result of pruning must be exactly `gₛ vₛ`.
Here `gₛ` is always a variable, even on the all-right path, thanks
to the extra parameter `g₀`. Varying it between the constant functions
returning `a` and `F a` forces that head as before. Set `gₛ = I`,
`vₛ = a`, and all other variables to a fresh junk leaf or functions
constantly returning junk. To produce `a`, the pruned body must be a
nonempty word in `gₛ` ending in `a` or the variable `vₛ`. When the
latter is a variable, also test it at `F a` with `gₛ = I` to force
that ending. Finally `gₛ = F` and `vₛ = a` force word length one.

For each path change just its selected head occurrence in the original
tree from `gₛ A` to `gₛ (gₛ A)`. Its argument `A` may still contain
selectors. Every other full path prunes the change away. In the prefix,
only the results on full projection paths matter. Prove this by induction
on the remaining depth. With no selectors left it is immediate. At
a split, agreement on the right paths gives equal functions by the
induction hypothesis with a fresh ground argument. Supply that common
function on the left and use agreement on the left paths. This argument
allows arbitrary open values for the other variables. Thus the original body gives the product
with all exponents one and each changed body gives the product with
just one exponent doubled. All the changes fail the equation.

## How much a row can distinguish

Any single change preserves every success at a ground leaf. At the
changed occurrence, a closed unary function giving a leaf on an input
is either the identity or constant at that leaf. Applying it once more
keeps the leaf. At an enclosing selector node, a closed binary function
giving a leaf is a projection or constant at that leaf. This propagates
the assertion to the top.

Now consider a row giving `F a`. A selector which is a projection
chooses a single child. At the first nonprojection, the long body of the
supplied function has a rigid root. Every used argument is a proper
subtree of `F a` and so equals `a`. All such successes survive the
changes just proved. If there is no such stop before a change, every
selector on the way must project towards its occurrence. Every selector
is encountered, so this specifies the full path uniquely.

Thus each row can exclude at most one failed body and a leaf row can
exclude none. A forcing list must exclude all `2ⁿ` of them. The argument
also works if the list is allowed fresh rigid names, with the body
chosen independently of them.

## What Lean checks

[`Branch.exact_size`](../formal/NeutralUpper.lean) proves the exact
minimum for the original `Wₙ` for **all** depths. It counts the full
tests even if the list also includes tests asking for `a`.
[`Trial`](../formal/NeutralRows.lean) allows arbitrary closed typed
arguments. [The encoding](../formal/NeutralTree.lean) curries the
inner body over `g₀` and the triples in order. It constructs the
actual candidate of type `X` and tests its application to `Y` and
`F` by βη conversion with the target in
[`Star.sample`](../formal/StarTest.lean).

[`Branch.product`](../formal/NeutralProduct.lean) is equality in the
separating model for `F a`, with exponents one or two. This suffices
to prove that the original term succeeds and each single change fails.
[`Branch.apart`](../formal/NeutralRows.lean) uses the
[three-row comparison](../formal/NeutralChoice.lean) to show that
one test cannot distinguish two disjoint changes. The lower bound
for an improved body, the extra option of testing other leaves, and
the syntactic product formula for arbitrary exponents are paper results.

## Consequence for termination

The number of main rows cannot be bounded in terms of this fixed input
alone if the surrounding prefix is held fixed and every successful
row of the original inner body must be preserved. Even a single target
head can be passed successively through two branches. Any use of a
bounded list therefore needs an additional argument, for example one
that can change the surrounding prefix. The answer `λy g₀.F a` works
at once in the unrestricted search. This example gives no lower bound
on the minimum width for this input.
