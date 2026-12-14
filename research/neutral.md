# A width bound for unary functions passed back to the answer

**Status on 14 December 2026.** This is a mathematical argument for a family
at order five. The general termination problem is open here. The proof uses
ordinary long normal forms and the finite lists in [§§93–94](../paper/paper.pdf#page=93).
The argument below is separate from Stirling's size estimates.

## Statement

For each atom `o` put

```text
Dₒ = o → o
Gₒ = (Dₒ → o) → o.
```

Suppose that **each direct argument of each unknown has order at most two
or is a Gₒ**. The result atom and the atoms in these types may differ.
The target can have binders and constants of arbitrary type. There is a
computable sufficient width for positive simultaneous matching in this
family. In particular the number of Gₒ parameters is unrestricted. Substitutions
are shared as in [the problem statement](problem.md).

We first prove the bound for a finite list of ordinary tests of a single
closed component. The same component must pass all of them. A test supplies
actual long arguments in a context of rigid names and requires a long
ground result there. Test arguments can differ at every position from row to
row. For instance a parameter of type Gₒ can be assigned any long
`λk.V` in that context, with arbitrarily many uses of `k`.
Only actual terms are used in this argument.

Peel the component's leading lambdas. Minimize the number of heads in its
long ground body among the answers to the list. Use the finite alphabet of
the equation and the ground spares. Fresh names used for testing never
belong to that alphabet. The headings below describe sufficient requirements
on the children of any occurrence in this particular tree. All the choices
can depend on this tree. The numerical bound at the end depends only on
the supplied list and the types.

## The rows carried down a path

Count one head per ground application, including a nullary head, with
the leading lambdas of an argument free of charge. Use capture-free
substitution and equality modulo α, renaming bound variables apart.
Every binder opened in a supplied term becomes a fresh rigid variable
in an extended row context. Weaken terms under those binders. Choose
markers outside the equation, all supplied terms, the finite replacement
alphabet, all previous markers and the reserved dummy names. Each body can have

* the original parameters with their supplied values,
* variables introduced in arguments of rigid heads, treated as rigid names,
* unary variables `q : Dₒ` from arguments of a Gₒ parameter.

On a row, each unary variable is assigned identity `I`, a constant function
`K_c = λz.c` with a fresh ground name, or a fresh rigid unary symbol `F`.
Call the extra names markers. Different rows can have different assignments.
An ordinary row, called a main row below, requires one ground normal form
`t`. It may mention markers. Initially these are the given tests, without
markers. An auxiliary row requires a single fresh leaf `b` supplied by
an earlier assignment `q := K_b`. It has its own assignment, inherited
from its parent row except as specified below. Such a leaf never occurs
in the original parameter values or in the component syntax.

We use rows only to certify substitutions in the fixed tree. At each step
the current children satisfy the new rows. If a child is replaced by a body
satisfying its rows, the parent still satisfies its old ones. This implication
may keep other children fixed. It justifies a change at any one position
by proceeding back up to the root.

For a rigid head, compare the ground bodies under its arguments' leading
lambdas with the corresponding proper parts of the target. Add the new
binders as rigid names. An auxiliary leaf cannot have an applied rigid head.
For a first-order parameter, substitute into its supplied long body.
Its arguments are ground, so each occurrence of such a formal parameter is
a leaf. Require the corresponding answer argument to give the subtree
at each copy that is used. If the supplied body is that leaf alone, just
one child inherits the unchanged test. Otherwise each inherited subtree is
proper. Extra local binders in the supplied body are rigid and fresh for
the answer. A unary variable assigned `I` passes the test on, one assigned
`F` consumes a head, and one assigned `K_c` needs no child.
These rules apply to auxiliary rows too. A surviving auxiliary follows a
projection or identity and still asks for its own leaf.

## One call with a unary variable

Consider the occurrence `y (λq.M)` and one main row assigning `λk.V` to
`y : Gₒ`. Normalize `M` on the row leaving only the new `q` unassigned
besides rigid names. Write the result as `W`. The problem on the supplied
side is to retain the normal form of
`V[λq.W/k]`. We process the **original syntax** of `V`, even when it
uses `k` repeatedly. Each recursive visit keeps the very same `W`.
A demand on `W` at `I`, `K_c` or `F` becomes a demand on the one body
`M` with that assignment to `q`. All of them must hold together.

A rigid head in `V` is handled by visiting its arguments under their
leading lambdas with the proper targets just described. A variable bound
in `V` also counts as rigid. In the only other case the ground expression
being visited is

```text
k (λz.V′)                 R = nf(V′[λq.W/k])   with z free
t = nf(W[λz.R/q]).
```

Here `z` is fresh for `W`. In a long ground tree replacing `q` by
`λz.R` replaces a node `q A` by `R` with each free leaf `z`
filled by the transformed `A`. All these fillings have ground type.
No redex between a filling and its surroundings remains. The following
rules cover every case. Testing for head `q` means adding the auxiliary
row `M[K_b/q] = b` with a new name `b`. This test is exact since an
outermost call of `q` returns `b` and no other head can return that name.

1. **No occurrence of q in W.** Require `M[K_c/q] = t` for a fresh
   `c`. The target omits `c`. An outermost occurrence of `q` would
   leave `c` visible, so every replacement also omits `q` and gives `t`.

2. **R is z.** Require `M[I/q] = t`. If `V′` is literally `z`, this
   suffices. Otherwise also test for head `q`. To see why this is valid,
   follow the leading calls of `k` in `V′`, entering their sole lambda
   bodies. When `W` has a rigid head and contains `q`, its root is rigid
   with a child, so a leading call cannot yield the leaf `z`. When `W`
   has head `q`, a chain ending in a variable free at its start returns
   that variable, even after replacing `W` by any other body headed by
   `q`. A chain ending in one of its own bound variables returns
   `W[I/q]`, which cannot contain the external `z`. Every other ending
   retains a rigid head different from `z`. The chain calculation is
   proved below. Thus in this case the test for head `q` keeps `R = z`.

3. **R uses z and differs from z.** Require
   `M[F/q] = W[F/q]` for a fresh rigid unary `F`. This determines
   `W` exactly by renaming `F` back. The child target has at most as
   many heads as `t`. Each replacement for a `q` node uses at least one
   head besides `z` and keeps its child at least once. Every old marker
   in `t` came from `W`, since `V` was marker-free. The new target
   also contains `F`. At equal head count it has strictly more distinct
   markers.

4. **R omits z and W has head q.** Test for head `q`, then recurse on
   `V′` with target `t = R`. If `V′` still gives that target, it is
   still independent of `z`, so its constant function returns the
   required result at the outermost `q`.

5. **R omits z and q occurs below a rigid root.** Require
   `M[K_c/q] = W[K_c/q]` with fresh `c`, and recurse on `V′` with
   target `R`. Substituting `R` for `c` in the first answer reconstructs
   `t`. The target `R` is a proper subtree of `t`. The first target
   replaces one or more copies of `R` in `t` by `c`. At equal size
   `R` must be a leaf. It cannot be an old marker. The head of `V′`
   is either a marker-free rigid symbol or `k`, in which case the
   result has the rigid root of `W` with a child. Thus the first target
   gains a distinct marker at equal size.

The recursion descends the syntax of `V`. In particular the subsidiary
tests in cases 4 and 5 cannot introduce a recursive call on a larger
supplied term. In case 5 all the recursive demands apply to the same
replacement of `M` as the first demand.

## The leading chain and auxiliary rows

Start at the ground root of `V`. While its head is `k`, move from
`k (λz.V′)` to `V′`, recording the fresh binder. Stop at the first
other head. Say that the chain *returns* if this is one of its recorded
variables. These variables are ground and have no arguments.

Here is the calculation used in case 2. Suppose `W` starts with `q`.
Work back up the chain. A leaf `z` bound by a step is turned at that
step into `W[I/q]`. At every lower step on the way back to its binder
it is unchanged because the intervening function is constant.
The value `W[I/q]` contains no chain binder and so is simply passed
on by the remaining steps. A head other than a recorded variable
survives throughout. Substitution into its arguments cannot replace
that head. This proves the calculation, including the case of a chain
started at a subexpression with other variables in scope.

For an auxiliary demand `y (λq.M) = b`, a supplied body starting
rigidly is impossible. Otherwise pass a **single auxiliary demand**
for `b` to `M`. Assign `I` to `q` on a returning chain and
`K_d` on any other chain, with one dummy name `d` per atom,
reserved for this purpose and distinct from every auxiliary leaf.
This works in both directions. If `W` omits `q`, both sides return
`W`. A rigid root in `W` with a child cannot return a leaf.
For a root `q`, a returning chain gives `W[I/q]`, and any other
chain keeps its final rigid head, which cannot be `b`. In the
latter case `W[K_d/q]` also misses `b`.

## Progress and deletion

Let `H` be at least one and at least the maximum initial target head
count. For a main target let

```text
rank(t) = (H + 1) · heads(t) − number of distinct markers in t.
```

It is positive. A proper subtree lowers the rank. So does a new marker at
equal size when no old one is lost. Choose an integer `B ≥ 2` strictly
larger than the head count of each supplied argument body in every initial
test. Passing from a main row to a given syntax child produces fewer than
`B` main rows. For a first-order parameter count the leaves in its body.
For a Gₒ parameter each main output row is charged to its own visit to
a `k` head in the supplied syntax. The visits are disjoint as occurrences,
including the visits made under a rigid head. Rigid heads in the candidate
produce at most one row per child.

Use the sum of `B^rank(t)` over main rows. By the rules each main row
either contributes a strictly smaller sum to a child or passes to it
exactly once with the unchanged target. The latter possibility at a Gₒ
call occurs only in case 1 or 2, possibly after several visits of case 4.
For case 1 the new assignment is `K_c`, with `c` absent from the target.
For case 2 it is `I`, and the original leading chain returns.
Any auxiliary spawned on an unchanged path must come from a main row
assigned `I`. Indeed it requires head `q`, excluding case 1.
A trip through a rigid head of the supplied syntax would already have
reduced the rank.

Call a path segment neutral if the sum never drops along its edges.
The same main rows with the same targets persist, and no row branches.
In particular at each Gₒ step a vector of bits records the choices
`I` or unused `K_c`, one bit per main row. A neutral segment with
requirements cannot descend through a rigid head of the candidate.
With no requirements, a proper application can be replaced by a spare,
contradicting minimality.

Suppose the segment contains two calls of the **same parameter** with
the same bit vector. Call their bound variables `q₁` and `q₂`.
Delete the later `y (λq₂.M₂)`, putting `M₂[q₁/q₂]` in its place.
Both variables have the same type and the earlier one is in scope.
We check all requirements at the deletion point.

* On a main row the two assignments are identities, or the later one is
  an unused constant. In the latter case its fresh name is absent
  from the required target. Leaving `q₂` free during normalization
  shows that it does not occur, so any other value works.
* An auxiliary present before the first call and still present here
  sees the same choice of `I` or `K_d` twice. The parameter and its
  supplied term did not change.
* An auxiliary created at the first call has `q₁ = K_b` and sees
  `q₂ = I` on the same returning chain. A normal form giving `b`
  at identity must be `q₂` iterated zero or more times on `b`.
  It still gives `b` at `K_b`.
* For an auxiliary created in between, follow the main row from which
  it came. If that row uses `I` at the two calls, the auxiliary has
  `q₁ = I` and sees `q₂ = I` too. Otherwise the main row uses
  unused constants at both. On this main row, normalize `M₂`
  leaving open the intervening unary variables from the spawning step
  onwards, including `q₂`. First supply all the identities and leave
  the unused constant positions as variables. None of these variables
  occurs in the result, since replacing them by their distinct fresh
  constants would leave a name at every outermost occurrence. Hence the
  later unused positions other than `q₂` can instead be assigned the
  values required by the auxiliary, still leaving `q₂` absent. Later
  main identities are also identities on the auxiliary. Finally change
  the spawning variable from `I` to `K_b`. In a long tree with that
  unary variable open this only prunes subtrees relative to identity.
  It cannot create an occurrence of `q₂`. Thus any assignment to
  `q₂`, including the value of `q₁`, gives the same auxiliary result.

This accounts for every surviving auxiliary, even if some others ended
at earlier heads. The replacement meets the requirements arriving **at** the later
call. Tests that the later call itself would have created are discarded.
Thus all original tests are still satisfied. It removes at least
the head `y`. This contradicts minimality.

## An explicit bound

Let `P` be the initial sum, `g` the number of Gₒ parameters and
`a` the number of functional leading parameters. There are at most
`P` strict edges and at most `P+1` neutral segments per path. At most
`P` main rows occur at any time. Each segment contains at most
`g · 2^P` Gₒ steps by the deletion just proved. Let `r` bound
the number of function binders in the leading lambdas of any one
argument of a rigid head in the subtype palette, taking at least one.
Each strict descent introduces at most `r` functions and each neutral
Gₒ descent introduces just one. Other neutral steps introduce none.
A sufficient width is therefore

```text
a + P · r + (P + 1) · g · 2^P.
```

This counts all enclosing functions and thus bounds those actually free.
It also covers an empty test list by choosing a spare. To use it for
matching, form the finite lists of [§94](../paper/paper.pdf#page=94)
at every ground site for each component. All supplied argument types
have order at most four. Take the constants `H,B,r` for the **whole**
list and compute `P` with all tests. This dominates the sum for every
subset. First take a solution over the finite alphabet by the
[restriction to input symbols and spares](../formal/Support.lean).
Use the subset passed by each component, replace
one component by a smallest answer to its subset, and use §94 to retain
success in all trials, including shared occurrences. Repeat for the
remaining components. Take the maximum of the displayed bounds and
invoke the [decision at fixed width](../formal/Whole.lean).

The width family [§14](../paper/paper.pdf#page=14) has a supplied body
starting with a rigid constructor. The target pays for those descents,
so there is no uniform width independent of the target. On
[reentry](../formal/Reentry.lean) the argument is
`λk.k (λz.k (λw.w))`. This chain returns. An unchanged main demand
can leave the separate auxiliary leaf in case 4. Counting only a single
ordinary call on an arbitrary semantic table would miss this behaviour.

## What was checked

[NeutralControl](../formal/NeutralControl.lean) proves a substitution
principle at every type. Interpret the main row in the frame of its
target and both auxiliary rows in the frame of their common target.
At an atom, any successful readback at any slot on the main row must
imply equality of the two auxiliary values. At arrows require this of
applications to arguments satisfying the same relation. If all bindings
satisfy the relation, a successful main row and a successful first
auxiliary imply success of the second auxiliary. The contexts after
substitution may differ between the main and auxiliary runs.

[NeutralDelete](../formal/NeutralDelete.lean) applies the principle
in the fourth deletion case. An unused constant in the main row allows
arbitrary changes at that position on the auxiliary. Shared terms and
an auxiliary reset to a common constant function satisfy the required
relation. A separate lemma allows resetting any one position to a
constant at the requested leaf in the third case. Use a fresh serial
absent from the entire main code, including constants of function type.
The lemmas do not formalize the generation of the rows, the full deletion
argument or the width theorem.

Run `python3 -B research/neutral_check.py` for a finite check of the
rules on small ground trees. It covers 19,560 main rows with 313,380
replacement tests, 34,230 auxiliary rows and 6,080 deletion checks.
The script uses a finite grammar and makes no completeness claim.

Allowing several parameters in a callback already permits the
[exponential example](branches.md). A bound on the number of tests
passed to a child at fixed prefix cannot simply be assumed for those types.
