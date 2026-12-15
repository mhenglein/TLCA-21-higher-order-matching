# Exact factorial width with two parameters and fixed target J

**Draft ordinary theorem for review.** For each k ≥ 1 there is a pure
one-atom equation with one repeated unknown of order five, two direct
parameters and target `J = λg. g (λx. x)`. The minimum live width of
a long solution is exactly

```text
2 · k! + k.
```

Every solution needs k! distinct **uses of one parameter** on a
single path, with at least two variables from each of those uses
free at the same reader call. This is a lower bound in terms of slot
arity. The input also grows. The displayed construction has 1 + 2k!
rows before packing. It gives no impossibility of a computable bound
and no decision for arbitrary order-five unknowns.

Use the [project conventions](../../../research/problem.md). As in
[the width results](../../../research/width.md), count at each
subterm the number of distinct variables of arrow type free there.
Count partial applications too. Take the largest count over the
β-normal η-long witness, with distinct binder names. This does not
count the size of a short program whose normal form is large.

The construction uses the [J product](../../../research/fixed_target/child.md)
and develops the [two-slot example](unary.md#5-where-the-single-call-fails).
Compare the project's [earlier growing-width family](../../../research/width.md#the-target-can-force-unbounded-width)
with a growing right side, and [Tsukada's reduction and its width
consequences](../../../research/scans/README.md). Here the right side
is fixed, the type of the unknown grows, and the new lower bound
concerns a particular solvable family.

## The equation

Use temporary names b of type o and g of type `S → o`. A row succeeds
if its result converts to g I, where I is identity. Use these types,
reading powers as repeated curried inputs.

```text
S = o → o               P = o → o → o           order 2
R = P → S → o           C = P → Sᵏ → o           order 3
A = C → o                                       order 4
T = A → R → o                                   order 5
X : T                   J : ((o → o) → o) → o   order 4 for J
```

Write L and R₂ for first and second projection of type P and
`D = λx y.b`. A site in a long body is an application of its outer
parameter y of type A. It binds one binary f and k unary operations h
in its callback. The other outer parameter c of type R is the reader.

Here is the first row.

```text
quiet Φ     = Φ D I ... I
shape F H   = g H
X quiet shape = g I
```

Fix a permutation w of the k slot names. The host `a_w` works as
follows. Its argument is Φ of type C. Start at the empty prefix of w.

* At a proper prefix s call Φ with f = L. Give previously seen slots
  I. For each unseen j give `λu. next(s,j)`, ignoring u.
* If j is next in w, `next(s,j)` is the call for the longer prefix sj.
  If j is a different unseen name, it is `Φ L I ... I`.
* At the full prefix call `Φ R₂ I ... I`.

This describes finite pure syntax by downward recursion on the number
of remaining slots. Every use of Φ is the very same formal parameter.
There is no comparison between terms at run time. For each w use two
more rows.

```text
guard F H  = g (λx. F x b)
seek  F H  = F (H b) (g I)

X a_w guard = g I
X a_w seek  = g I
```

Conjoin these rows using C211. To spell out the syntax, in each row
replace b by `g (λu. g I)` and abstract g. In the presence of other
rigid symbols this closed construction still detects exactly the row:
a head b at the root becomes a g with a constant argument and a b
under the first g cannot become its fresh bound variable. A different
rigid head cannot disappear. Combine two such terms t,u of J's type by

```text
λg. t (λf. u (λh. g (λx. f (h x)))).
```

The [product theorem](../../../research/fixed_target/FixedWordChild.lean)
gives equivalence for every simultaneous substitution. Induct on the
number of rows. This yields one pure left term with only X free,
one fixed pure target J and the same witness type T. Witnesses cannot
use either fresh name.

## A pure witness

Let N = k!, and list the permutations in any fixed order. Start with
`λy c.` and make a nested chain of N sites. For word w at site j
put

```text
y (λfⱼ hⱼ₁ ... hⱼₖ. hⱼ,w₁ (hⱼ,w₂ (... (hⱼ,wₖ₋₁ rest) ...)))
```

where the prefix of h uses is empty for k = 1. At the end use one
reader call `c F H`. In F take the left argument if every f takes
the left one. In H compose the remaining unary slots in site order.

```text
F x z = f₁ (f₂ (... (f_N x z) ... ) z) z
H x   = h₁,last₁ (h₂,last₂ (... (h_N,last_N x) ...)).
```

Here `lastⱼ` is the last letter of the permutation at j. The expression
for F means the right fold starting at x, with step `u ↦ fⱼ u z`.

Quiet supplies identities, so H is identity. For `a_w` the first
k−1 distinct uses at a site try its particular prefix. On a repeat
of that callback every already consumed slot is I. A mismatch disables
all remaining slots there. No site has completed on first reaching c,
so every f is L and the guard succeeds.

Exactly one site's prefix matches w, since k−1 distinct letters fix
the last. In seek, H triggers the last slot there, repeating the
callback with R₂ and identities. The remaining sites may start over.
None can complete on its prefix. The reader now takes g I because
that one f is R₂. This proves all rows.

Right after opening the j-th site, at most 2(j−1) earlier functions
are used below it, together with its k+1 functions, c and, only if
j < N, y. This gives at most 2N+k. At the reader the count is
2N+1. At a partial application of y, add y if needed but omit the
new block bound in its argument. The leading abstractions and
the subterms of F and H respect the same bound. Thus this witness
has width at most 2N+k.


## Why every solution needs that width

Take any long solution `λy c. t`. Extra rigid constants, extra atoms
and a finite ambient context are allowed. Treat all external names as
rigid. None can be an alias for the fresh b or g. A rigid head
reached on the required paths would persist and fail the test.
We never need to inspect its arguments. Rename all binders apart.

### Two paths in the original syntax

Under quiet, each y enters its callback, each h passes on its ground
argument, and every f returns b. There is no ground variable initially.
The shape row therefore forces a path P₀ from the root of t through
y and h heads to a literal reader call `c F H`. A y step goes under
the leading lambdas of its sole argument. An h step enters its one
argument. A head f or an external name cannot occur on this path.
Write `H = λx. u`. The test g H forces a second path P₁ through
the same kinds of heads from u to x. No c is allowed on P₁ since
that would return another g. Fresh x has no arguments.

Both paths are in the **unsubstituted** witness. In particular P₀
contains a sequence of syntactic binding sites, possibly with many
uses of the same outer y. P₁ may refer to any earlier binder in
scope. It may also contain new y sites.

### How replay moves along the paths

Fix w and use `a_w`. Along either path a y head opens a new block
with empty prefix. An h head supplied with I advances one step.
Any other h head discards its argument and restarts the body of
its own callback, with the updated block. It keeps the earlier
bindings of that callback and drops the later ones. These are
exactly the β steps of the displayed host. They require no
linearity of the callback.

1. Starting along P₀, the first reader reached is always the same
   syntactic `c F H`. Before that reader a move is forward by one
   step or backward to the body of an enclosing site. There is no
   jump past an intervening head. Infinitely many such restarts
   are impossible by strong normalization.
2. When the reader chooses `H b`, execution follows P₁, possibly
   jumping back into P₀ through a captured h. A restart at a site
   internal to P₁ keeps the argument b of H. Without a restart
   into P₀, following P₁ must end at b. A restart into P₀ must
   reach the same reader again.
3. For a particular P₀ binder j, project the concatenation P₀ P₁
   to the slot names of the h heads belonging to j. Delete repeated
   names after their first appearance. Call this fixed list `vⱼ`,
   and call its P₀ part `uⱼ`. Thus `uⱼ` is a prefix of `vⱼ`.

At the first reader visit the block at j has processed exactly
`uⱼ`. At later visits obtained by following the indicated paths,
its state is the result of processing some prefix of `vⱼ` extending
`uⱼ`. Here a mismatch stays failed, and the completed state stays
complete. These statements concern **current bindings**. To check
them, look from the most recent opening of j by y, discarding any
earlier history erased by a jump to an older binder. Restarting
j itself updates its block and does not open a fresh y. Since all
jumps are backwards, first visits to the instructions of the paths
within this lifetime occur in their written order. Repeating any
already visited slot of j has no effect. Every visit to c requires
traversing the remainder of P₀. This proves the assertion, including
when a later site is created afresh several times.

It follows that every slot at j already equal to I at the first
visit is still I on subsequent visits. Also the binary projection
at j cannot change from its first value unless

```text
vⱼ = w   and   length(uⱼ) < k.                       (*)
```

Indeed R₂ requires all k distinct letters in order. If it was
already R₂ then the prefix alone completes w on every visit.

### The guard and an arbitrary first argument

The argument F may contain more hosts, readers and unrestricted
uses of all locals. We need a property of its **first** evaluation.
At the first reader the environment of the P₀ binders is the same
for guard and seek, apart from the reader parameter captured in
the callbacks. No reader was used getting there.

The guard requires `F x b` to reduce to the fresh x under g. No
additional reader can be reached along this head reduction, since
it would return a g head. Nor can it use an active h from P₀ as
a head. That would discard its argument and restart a P₀ callback.
This callback was bound outside the fresh x and would reach the
same reader, again giving a g head.

For precision, abstract the reader and all active P₀ slots h as
fresh variables of their types. Keep the binary projections and
all inactive identities from the first visit. Keep the outer
parameter y instantiated by the closed `a_w`, including at any
new sites inside F. With the fresh variables left neutral, the
same head reduction gives x. Otherwise at the first use of one
of those fresh heads the original reduction would have encountered
one of the excluded cases. A ground x has no arguments. Replacing
the b argument by another fresh variable also leaves this reduction
to x unchanged, since a head b could not have succeeded.
Thus F reduces to the first projection for **any** replacements
of the abstracted names. This argument allows duplication,
internal restarts and capture of earlier slots by later callbacks.

Suppose no P₀ binder satisfying (*) has its f occurring free in F.
Then on every visit reached by the two paths all binary projections
used by F are unchanged, and every originally inactive h is still I.
By the previous paragraph F still selects its first argument for
the seek reader. Hence that reader takes `H b`. By induction every
later visit again takes `H b`. By the path description and strong
normalization the result is b. This contradicts the seek row.

Consequently some j satisfying (*) has its f free in F. At least
one of its h variables must occur in P₁ since P₀ did not complete
w. That variable is free in H. In fact all k of its h variables
occur among P₀ and P₁.

### Counting the free variables

Apply the argument separately to every w, using the very same two
paths fixed by the one shape row. One j cannot witness two different
permutations because `vⱼ` is fixed. Thus at least N distinct P₀
binders each contribute a binary and a unary variable free in
`c F H`. They are distinct and c is free there too.

Take the last of these N binders on P₀ and look at the ground
body immediately under its leading lambdas. It contains the reader,
hence at least two variables for each of the N−1 earlier binders
and c. It also contains its own f and all k of its h variables.
They are free at this body. This gives at least

```text
2(N−1) + 1 + 1 + k = 2N+k
```

as required. The upper bound is attained. The lower argument used
neither a promise of pure witnesses nor a linearity assumption.
It applies after long normalization, even if the given replacement
was written with redexes.

## Small checks and limits

Run [permutations.py](permutations.py) from the root.

```sh
python3 -B experiments/closed_children_overnight/j_five/permutations.py
```

| k | Required sites | Minimum width | Rows before packing |
|---:|---:|---:|---:|
| 1 | 1 | 3 | 3 |
| 2 | 2 | 6 | 5 |
| 3 | 6 | 15 | 13 |
| 4 | 24 | 52 | 49 |

**PASS**, Python 3.9.6. The script checks types, long syntax and
width of the four pure witnesses and their packed equations. Up to
k = 3 it also delays all h uses to H and tests deleting each
individual site, skipping its f and omitting its last h. Each
deletion loses exactly the corresponding seek row. The delayed
version works at width `N(k+1)+1`.

Five further k = 2 controls test the proof. Without the shape row
`c L (λu. c R₂ I)` passes everything else. Without the guard rows
`c R₂ I` suffices. Invoking an active older h in F fails both guards.
Two positive controls exercise interleaved restarts that discard a
younger block and extra hosts within F and H.

Altogether 39 terms, 389 single rows checked by both the direct
three-colour model and long normalization, 18 products checked by
normalization. The evaluators share the typed syntax. The initial
lazy model ran out of Python stack at k = 4. The script sets a
3,000-frame recursion limit and retains the 200,000-step budget per
evaluation. There is no exhaustive search over possible witnesses.
The universal lower bound is the ordinary argument above. No Lean
verification or independent review of this draft has been run.

**Next question.** The replay here reads the order of first uses
at one site. Can one force a relation between the orders at
different sites without losing the head-path argument? The
[common receiver](crossing.md) gives one such relation and an
example showing why the reverse checks matter.
