# A bound for one experiment

**Theorem.** In the simply typed λ-calculus, matching modulo αβη with
one unknown of order at most six is decidable when its β-normal η-long
left side contains exactly one occurrence of that unknown. Atoms have
order one, and the order of A → B is max(ord(A) + 1, ord(B)).
Use the [project convention](../../problem.md) allowing arbitrary
additional rigid symbols in the substitution. The number of base types,
arities, subterm orders and the closed target may vary.

The [Lean proof](OnceSix.lean#L157) here proves this for inputs with
no constants. Section 5 explains the [checked extension](../rigid/README.md)
to arbitrary rigid input constants. The proof is uniform. The search never needs to know the
price of an optimal witness.

## 1. One experiment

Normalize the equation while treating the unknown as free. Outside
its unique ground spine all heads on the path are neutral. Compare
them, the enclosing abstractions and the other branches with the
target, rejecting mismatches. The remaining goal has the form

```text
X A₁ ... Aᵣ = B
```

at an atom. The free variables of these terms other than X are the
corresponding fresh binders on the path. A solution may use none of
these fresh names. Every Aᵢ has order at most five. Let H count the
variable and constant heads of the whole long target. The subtree B
has at most H such heads. This includes heads under binders.

A solution can be written λy₁ ... yᵣ. t. Replace all constants in the
solution that do not belong to the input by constant functions
returning a spare of the appropriate result atom. This preserves the
equation by substitution. Hence consider bodies t over just the yᵢ,
the input signature and ground spares. Open ambient solution parameters
can be closed in the same manner. Write Aᵢ⁰ for Aᵢ with **all free
path variables** replaced by such constant functions. This keeps input
constants, if any, and all locally bound variables. The term Aᵢ⁰ is
closed and legal in the solution.

## 2. A small number of parameter occurrences

**Lemma.** At *every* order, if the experiment succeeds, it succeeds
with a β-normal body containing at most H occurrences of the yᵢ in
total. This is an existence claim about one body. [The stronger lemma](../rigid/RigidSites.lean#L152)
is checked separately. Both solvers use only the weaker conclusion of at
most H distinct argument depths.

Here is a short proof using strong normalization. Count occurrences
in syntax trees. For a prospective body t, replace all yᵢ by the
closed terms

```text
Dᵢ = (λz. Aᵢ⁰) ⋆
```

where z is fresh and ⋆ is a spare of its ground type. Use the maximum
length of a β-reduction from this auxiliary term as the price of t.
It is finite by strong normalization and finite branching, using de
Bruijn syntax or terms modulo α. Choose a successful body of minimum
price. A β-step anywhere in it would give a β-step in the auxiliary
term and another successful body. Thus it is β-normal.

Now label *each* yᵢ occurrence separately. At that occurrence insert
Aᵢ with the path variables renamed to fresh variables carrying that
label. Do not rename bound variables or input constants. Normalize.
Forgetting the labels gives B. Indeed replacing fresh variables by
path variables respects conversion and maps a long normal tree to a
long normal tree. No binder captures a fresh variable.

At most H labels appear in this result. At any site with an absent
label, substitute the closed alternative Aᵢ⁰ in the **body**. This
preserves success. In the labelled conversion restore all other path
variables and send the names of the absent label to the spare functions.
The right side is unchanged. The left is the experiment with precisely
that site replaced. This argument includes all dynamically duplicated
copies of the site. In the auxiliary term the change is one actual
β-step, contracting the corresponding Dᵢ. It strictly lowers the price,
a contradiction. Thus every site has a surviving label.

If one unknown has two different input calls, the same site may need
two different Aᵢ⁰. There need not be one legal replacement in the shared
solution. For example, giving y the first and second binary projections
in two experiments requires different closed replacements at the same
site of y s t. Erasing the entire call instead of just the path names
can lose the answer even with one experiment.

## 3. How Lean checks the minimum

The formalization replaces the maximum reduction length by an explicit
decreasing interpretation. This avoids a dependency on a formal strong
normalization theorem. It is a version of the strictly monotone
functional method discussed in [prior work](../literature.md).
[SixCost](SixCost.lean) uses the full function spaces over natural
numbers. Write x ≥ₙ y for separation by n. At an atom this means
x ≥ n + y. At A → B it means

```text
for all m, u, v with u ≥ₘ v,   x u ≥ₙ₊ₘ y v.
```

For a natural k define make(k) and read(x) mutually by type. Both
are identity at an atom. At A → B use

```text
make(k) u = make_B(k + read_A(u))
read(f)   = read_B(f (make_A(0))).
```

Both preserve separation by induction on type. Write raise(n,x)
for pointwise addition of n down to the result atom. Interpret
variables by the given assignment, constants by make(0), applications
by application and abstractions by

```text
price(λx.t)(u) = raise(1 + read_A(u), price(t)[x := u]).
```

Here the brackets mean evaluation in the extended assignment.
Pointwise separation of environments by zero implies separation of
the prices by zero, by induction on syntax. Application adds the two
gaps. Abstraction preserves a uniform gap of the bodies under related
extensions, since its surcharge supplies the argument gap. These rules
also give a gap of at least one for contracting any β-redex, using
the substitution law for price. [SixBeta](SixBeta.lean) proves this
under all contexts, including an unused argument.

Give yᵢ the value raise(1, price(Aᵢ⁰)). The price of the closed
alternative is independent of the environment. Starting at depth zero,
increment depth only when entering an application argument. Group
the labels above by this depth. The [support theorem](../OnceSupport.lean#L161)
permits simultaneous replacement outside a set K of at most H depths.
[SixBill](SixBill.lean) counts an unretained parameter occurrence as
one and all other variables as zero. It proves a gap at least the
sum of these charges for the simultaneous replacement. Newly bound
variables have levels outside the original parameter block.

[SixMinimum](SixMinimum.lean#L30) minimizes the natural number read
from the price over all successful bodies, including bodies with
redexes. Neither a redex nor a positive bill is possible at the minimum.
This gives β-normality and the required depth bound. No step assumes
that ordinary syntax size decreases or that a solution is linear.

## 4. From a minimum to a search

Assume first that the input has no rigid constants. Put L equal to
the largest arity of any type in the finite subtype palette of the
problem. Arity counts domains along the arrow spine. All types of the
minimum body are subtypes of parameter or result types, apart from
ground spares, which can only occur at required ground types.

Consider a branch in that β-normal body. A head yᵢ can have order five.
Its argument can have order four, so the argument's leading lambdas
bind variables of order at most three. An argument of any of those
locals has order at most two and binds **only ground variables**.
Inductively, every block adding function variables is below a yᵢ.
A branch enters arguments at strictly increasing depths. At most H
depths can charge, each for at most L variables. The initial telescope
costs at most L. Thus N = (H + 1)L bounds the number of function
variables in scope. [SixPack](SixPack.lean#L44) covers partial
applications as well. Ground binders are unbounded.

For completeness, the stopping step uses the repository's
[ground support argument](../../fourth.md). In the finite observation
model for the target there is an effective width W for contexts with
at most N function variables. For a term at a palette judgement in such
a context, [fit](../../../formal/Width.lean) packs the context to
length at most W by substituting variables or ground spares. Renaming
back gives agreement in that model. This agreement composes under
application, abstraction and substitution into a successful equation.

List all full tables at palette judgements of context length at most
W. Let D be the length of this finite list, allowing extra entries.
The subsets realized by raw terms of height at most j grow with j.
At some j ≤ D the subsets at j and j+1 are equal. Given a term of height
at most j+1 at a permitted judgement, pack, choose a height-j realizer
of the same table and rename back. Packing and renaming preserve height.
Induction on the bounded-context syntax now gives an agreeing height-j
representative, compressing after each constructor. This uses no test
of whether an arbitrary table is definable. [Details of the finite
search](../proof.md#5-the-stopping-argument-for-raw-terms).

The [Boolean procedure](../OnceFive.lean#L35) enumerates raw terms
through the effective limit D and checks actual βη equality at every
hit. All application domains come from a finite palette. It can try
some extra terms, each a legal substitution. The width bound and
agreement show that a solution forces a hit. Soundness follows from
the equality check. This proves termination and both directions.

## 5. Rigid symbols of arbitrary order

For this extension keep input constants in Aᵢ⁰ as in section 1.
The site lemma still applies. Expand the minimum β-normal body to
long form. This adds fresh bound variables but neither copies existing
yᵢ occurrences nor changes their argument depths. Close over the yᵢ.

Call a head rigid if it is a constant or one of the following bound
variables. In an argument of a rigid head, classify the variables bound
by its leading lambdas as rigid, recursively. Other locals have order
at most three as before. By the existing
[rigid layer theorem](../../../formal/Layer.lean), one can cut off all
rigid spines at some common rigid depth k ≤ H in the long witness,
replacing their ground results by spares and preserving the solution.
Each cut replaces the entire subtree by a ground spare. This adds no
parameter occurrences. The equality holds at the actual tuple of arguments.
Surviving rigid heads may therefore charge at most H additional
blocks per branch. Taking L over the problem palette, including the
input constant types, gives N = (2H + 1)L. The long witness now meets
[the sufficient expense bound](../../../formal/Expense.lean). Run
the repository's finite long-term search with that bound. This proves
the extension. [RigidSix](../rigid/RigidSix.lean) checks the result in Lean.

## 6. Sharpness

At seven a parameter of order six can pass order-four locals to a
callback. Such a local can itself receive an argument binding a function.
For example with U = o → o, a local c : (U → o) → o permits
`c (λu₁. c (λu₂. ...))` with arbitrarily many function binders. The
charge for parameter sites alone no longer bounds this chain.

[FixedOnce](../../fixed_target/FixedOnce.lean) already gives an effective
reduction from binary PCP for the fixed pure target Church one. It uses
[Takeshi Tsukada's system](https://hexagonmath.org/pdf/2612.02069v1#page=4)
via the [fixed-target product](../../fixed_target/README.md).
An order-five term is the argument of a checker of order six, which
is itself supplied to an unknown of order seven. The two orders are
necessary for the threshold starting from five, regardless of the
particular wrapper used. No claim about the independent queue route
with repeated occurrences follows.

To impose **maximum input subterm order seven**, output the β-normal
η-long C208 left side. This is an effective postprocessing, preserves
solvability and already has one occurrence. Its only free variable has
order seven and its result has order three. Purity and the subformula
property give maximum order at most seven, with equality at the
unknown itself. The fixed target is already long. [The typed normalization](../boundary/ExactOrder.lean)
checks this argument. More strongly, [the order audit](../boundary/PrintedOrder.lean)
shows that the original bit printer already has maximum order seven,
including its redexes. Each source row has maximum order at most five,
the abstraction over its unknown and the product have maximum at most
six, and the final application has maximum seven. On the decidable
side no such maximum is needed.
