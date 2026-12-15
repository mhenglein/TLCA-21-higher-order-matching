# Two simultaneous order-five tests at the identity child

**Draft ordinary theorem for independent review.** Over one atom o,
given at most **two** tests

```text
X A₁ ... Aₘ = g (λx.x)
```

in the fresh names `b : o` and `g : (o → o) → o`, decide whether
one substitution for X passes both. The arguments may differ
between the tests. They are supplied terms in these names
with no unknowns. X may have any type of order at most five.
We allow a test inside the observer as well, requiring
`X A₁ ... Aₘ = p` with an additional fresh `p : o` available
to the arguments. None of b,g,p is available to the witness.
Use αβη equality, with the order of o equal to one. Test
either unrestricted substitutions or closed pure ones.
The [product at J](../../../research/fixed_target/child.md#many-tests-one-equation)
packages simultaneous tests as a single pure equation with
target `J = λg. g (λx.x)`. An inside test uses
`g (λp.X A₁ ... Aₘ)` first. J has order four.

There is **no restriction on the supplies** besides this input
format. A callback can be invoked repeatedly at different
arguments. In particular neither the [conjunction](segments.md)
nor the [replacement](replacement.md) condition is assumed.
The route is to solve every smaller group when a test splits
the rows. If a large unsplit group can succeed, all its local
returns have one common erased assignment of the globals.
A single replacement variable then represents them all.

This counts initial ground requests, not occurrences in an
arbitrary nested expression. It is a different statement from
the repository's [one-occurrence theorem](https://github.com/mhenglein/TLCA-21-higher-order-matching/blob/5669e7a2ccf5edd75b07b131ed772038fc9cc85a/research/once_five/proof.md).
It also does not decide a pair with arbitrary ground targets
or rigid symbols in the inputs.

## 1. The search used here

Use [the finite tables](rows.md#1-terms-and-levels) and
[single-source moves](tokens.md). Read the supplied arguments
directly rather than guessing smaller values for them.
Here are the features of those proofs needed below.

* Work at ground type in the body of the proposed solution
  `λa₁ ... aₘ.M`. The a are its globals. The old locals x
  at a subproblem are bound below those leading lambdas.
  Every argument supplied to a global has order at most three,
  so every such local has type `oʳ → o`, including r = 0.
* A **color** t names one of the initial tests. Choose one
  source in its tuple of global supplies, keeping it and erasing
  the others. Before, the special name g is erased to `λf.b`.
  Inside, first discard g and erase p to b. The finite choice
  is complete by tagging the surviving name and sound by
  restoring the others. The **dark** globals of color t are
  the tuple with every source erased. Keep the representatives
  fixed throughout.
* An **original row** of color t uses its chosen global tuple
  at its own level, with projections and misses for all old
  locals. A miss is constantly b. It wants `g I` before or p
  inside. There is at most one original row of each color.
* A **return row** of color t wants p inside and uses the
  dark globals of t. Its locals are projections and misses
  except for one hit, constantly p. Write Q for the original
  rows and R for the returns. A common ground term must hit on
  all of them.
* The ordinary steps choose one local or global head shared
  across the rows. A local miss vetoes, a hit succeeds and
  projection j goes to child j. The same applies to globals
  of order at most two. At a higher head each row has a
  finite choice of sufficient tests for the child bodies.
  At most one keeps its old source. Every other test erases
  the source and asks for a fresh local hit in the new block.
  Thus the stated row forms are preserved and original rows
  never multiply. Let K ≥ 1 be the maximum number of tests to
  a single child for one row in the finite menus, increased
  to one if necessary.

Induction on long terms gives completeness of the ordinary
steps, using the [move lemma](tokens.md#3-why-these-moves-suffice)
at higher heads. Constructing terms from the finite successful
trees gives soundness. Up to this point there is no stopping
bound. We allow a ground spare in the search. For pure
solutions also test pure inhabitation of X's type. If it holds,
replace b in the resulting long witness by a pure ground
inhabitant in the leading context. This preserves hits since b
is least. For unrestricted solutions, collapsing extra atoms
to o and external witness names to constant spares preserves
the pure target. In these auxiliary tests one may use b as
the value of the spare. Restoring a fresh spare instead
preserves success, since identifying two ground names preserves
long normal forms and neither occurs in the target. See [the conventions](rows.md#1-terms-and-levels).

## 2. Splits

Keep equal columns of the same arity only once. A solution can
be renamed to use the retained variable and conversely used
by weakening. This can be done after every step.

Use two sorts of split, with no change to the old context.

* At a local without a miss, discharge hits and group the
  other rows by projection. Require progress, so at least
  one row is discharged or at least two groups are nonempty.
* If a binary query on the dark globals selects both branches
  among the colors and has no miss on the list, split by that
  query. Use the [computable query family](cuts.md#1-a-fixed-finite-family-of-global-tests)
  on the erased tuples, provided by the project's decision
  for [projection targets](../../../research/observations.md#projection-targets-at-every-order).
  An expression over b, these globals and two free ground
  holes with the prescribed projections suffices. Its
  selections hold before as well, since they are literal
  normal forms on the erased tuples. Restoring the originals
  can only improve the result.

All groups are strictly smaller. If a common term works, the
**same** term works on each group. Conversely use the local
head or the query to assemble the several answers. Fill unused
branches by b. Thus one may take any available split.

Suppose no split is possible. Each local has a miss somewhere
or the very same projection on every row. We may substitute
these unanimous projections in a supposed solution. This
amounts to selecting their indicated children in the long
syntax. It cannot increase the number of ground heads.

If every represented color has a return row, there is no
solution, by the [covered obstruction](cuts.md#4-a-necessary-condition-at-a-mixed-cut).
For clarity, in a putative successful term after the unanimous
substitutions, specialize the globals to their dark values
at each color but leave the remaining old locals free.
The head of the long normal result must be a local, since
a b head would fail that color's return row. If two colors
have different heads, replace these local variables by
constant functions returning different holes. Assign each
other local to one of the holes. This supplies the excluded
binary query. Otherwise the head is the same local on every
color. It has a miss on some row. Even restoring a global
source cannot change a local head seen under erasure.
The row therefore fails.

In particular, when there are at most two colors, **any
solvable unsplit list with returns has them in just one
color u**. The other represented color v has an original
row but no return. There may also be an original row of u.

## 3. One new variable can stand for all the returns

In the situation at the end of section 2 retain the old
locals for now, including the unanimous ones. Try the following
finite choices of a local x of arity r.

1. The v original has a miss at x. Every return has a
   non-miss there. If the u original exists it has some
   projection j at x.
2. Require a term P of the type of x over **only the old
   locals and b**, with the following entries. On each
   original it gives the same entry as x. On **every**
   return it gives constant p.

The second check may be restricted to P of the form

```text
λz₁ ... zᵣ. x N₁ ... Nᵣ.
```

Here is its decision. On a return where x already gives
constant p there is no requirement. If x projects to k
require Nₖ to hit p with all z set to b. If the u original
exists, require Nⱼ to hit p on its old local projections
and misses, with zⱼ set to p and the other z set to b.
Use no globals. These are [inside lists](cuts.md#2-a-finite-obstruction)
with just first-order variables. The test on all b arguments
forces a constant hit. On the u original the only possible
source is zⱼ, so the test forces that actual projection,
including before. The v original automatically fails to b
as required. The test also covers r = 0. In that case there
can be no u original and P is x.

For each passing choice form this smaller list.

* In the old context, give every original its original
  assignments. Add one new variable s of the type of x with
  the same entries as x on the originals.
* Replace **all** returns by one return of color u. Give s
  constant p and give **every** old local a miss. The globals
  are still the dark tuple of u.

There are at most three rows. Identify equal old columns as
usual. Keeping s separate from all old columns is automatic
because of its hit.

**Soundness.** Use the term for the smaller list with P
substituted for s. On original rows it sees the promised
values. On each return it sees the same hit at s, and each
of the other old entries is at least the miss used in the
smaller problem. Monotonicity gives all the desired hits.
No P contains a free pin.

**Completeness, including a size comparison.** Let M be a
common long answer and first remove the unanimous projections
as in section 2. Supply only the dark globals of u, leaving
the remaining old locals free. Denote its normalized ground
tree by T. This is a first-order tree over those locals and
b. Its root is some local x, since the returns exist and
succeed. No return can give x a miss.

If the u original exists, normalize also with its original
globals but leave the same locals free. Call the result U.
Its head must still be x. Indeed erasing the free source
in U takes a source head to b, preserves b and preserves a
local head with its index. The old locals take only ground
arguments, so erasing elsewhere cannot create a new head
above x. Consequently this original has to project at x.
Since x was not removed as unanimous and no split is
possible, the v original must miss at x. This proves
step 1, including when u has no original.

To establish step 2 when the u original is present, its
projection at x being j, use U. Replace every fully applied
g and its whole argument, or every p in the inside case,
by zⱼ. Keep b and the local tree. Abstract the z block.
This term has the required shape. The u original follows
local projections until its own success head, hence now
returns zⱼ. The v original meets a miss immediately.
A return follows T until a local gives p. Its path could
not have reached an erased source, since that gives b in T.
The new term therefore still returns p. If u has no
original, take T itself, ignoring the z block. The argument
also shows why the proof may use a specialization of M
without giving a solver access to M. Step 2 only needs
the finite first-order tests described above.

Finally, in M with unanimous projections removed, replace
the variable x by the new **variable** s, not by the term P.
All other old locals may stay. The original tests are
unchanged. On the single new return the normalized open
tree T has had its head renamed to s, which returns p
regardless of the other old entries. This is a solution of
the smaller list. Its number of ground heads has not
increased, even after identifying equal columns. In
particular the potentially large expression for P is used
only when reconstructing a solution in the reverse direction.

## 4. The stopping rule

Use least closure of the following finite table of winning
states. Rows retain colors and kinds. Canonically number
the columns after identifying duplicates, and choose one
representative of each repeated row. Keep all states with
at most 3K rows. Only the finitely many local arities
introduced by the original syntax types are used. With m
rows there are at most

```text
sum over these r of (r+2)^m
```

columns after identification. Section 3 adds a variable
of a type already present. This proves finiteness, including
the extra states used just after an ordinary move.

* An empty list wins by the spare.
* On at most three rows try the ordinary moves of section 1.
  Every child has at most 3K rows. A move wins if its
  children win.
* On more than three rows use a split if available, requiring
  all the groups to win. If none is available and every
  represented color has a return, reject this state.
  Otherwise use the reduction of section 3 and require
  one passing choice with a winning smaller list. A list
  this large must have a return because there are at most
  two originals.

A state enters the table only from already entered states
or a rule with no children. Iteration stops in a finite
number of additions. Soundness follows by reconstructing
the terms as described above. For completeness use induction
on the lexicographic pair

```text
(number of ground heads in a common long answer, number of rows).
```

A ground head counts once, with its argument bodies counted
recursively. Ordinary moves using the actual term have
strictly smaller argument bodies. Splits preserve the answer
and strictly reduce the row count. The reduction of section 3
does not increase the head count and reduces the row count
strictly whenever used. Renaming or removing unanimous
projections does not spoil these comparisons. This proves
that every solvable retained state enters **least** closure.
In particular no cyclic justification is being used.

The starting list has at most two rows. Try the finite
choices of sources and apply the pure check if required.
The proof gives termination and both directions on the
stated inputs. A negative result here concerns the actual
two tests, not a search stopped at a guessed depth.

## 5. Consequences and examples

**Two equations.** In particular this decides simultaneous
matching of two pure one-atom left sides against J if the
only unknown is X and it occurs at most once in each
normalized long left side. Open the leading lambda at a
fresh g. At ground type the head is g or X. In the former
case the child must be identity. Under its lambda the head
is the new variable, which succeeds, a further g, which
fails, or X, which gives the inside test. An X head in
either position has fixed arguments by the occurrence
condition. No bound on the number of occurrences before
normalization is needed. The same argument at J without the
occurrence condition would not supply fixed arguments.

More generally the [finite initial list reduction](rows.md#3-removing-nesting-from-the-input)
permits arbitrary nesting if the resulting lists after the
finite choices have at most two distinct requests per unknown.
An unresolved longer list prevents using this as a negative
decision on that disjunct.

**A growing intermediate list.** Let k ≥ 2 and set

```text
S = o → o     G = S → o      C = Sᵏ → o      A = C → o
X : A → S → G → o           order five
I z = z       K w z = w      Z = K b.
```

Write W c for the following expression. Start from `c I ... I`.
For i from k down to 1 wrap the current ground answer w by
another call of c, giving it i−1 copies of I, then K w in
position i, then k−i copies of Z. Use

```text
u    X (λc.W c)            I         g        = g I
v    X (λc.c Z ... Z)      (K (g I)) (λf.b)   = g I.
```

One pure solution is

```text
λa h d. a (λx₁ ... xₖ. h (x₁ (... (xₖ (d I)) ...))).
```

At the first a use a continuation at all identities for u
and all misses for v. The u wraps also ask for k returns.
Return i has identities before i, constant pin at i and
misses after i. These are sufficient moves. The u argument
needs to transmit the saved input at each wrap, as forced
by the one-pin test [in the move proof](occurrences.md#2-one-test-at-each-written-occurrence).
Reversing the x order in the witness fails on u.

There is no split. Each local has a v miss. The dark v
assignment is below the dark u assignment inside, so a
binary query selecting a hole on v selects it on u. For
the first parameter, a hit on all Z implies the callback
already returns p without using a slot, so W hits too.
The other comparisons are immediate. Take x₁ as the root.
The replacement variable can be implemented by

```text
P = λz. x₁ (... (xₖ z) ...).
```

It gives identity on u, miss on v and constant pin on
every return. The new answer needs just `h (s (d I))`.
This illustrates the reduction at a particular cut. Here
`λa h d.h (d I)` even solves the initial pair without
using a. There is no claim that the large cut is forced.

**A negative pair.** With `X : A → G → G → o` and
`a = λc.c I ... I`, supply a in both tests. Supply g and
`λf.b` in that order in one and the opposite order in
the other. Normalize after supplying a alone with the two
remaining parameters free. A ground head at the spare
fails on both, and either remaining parameter at the head
fails on one of them. No solution exists, even allowing
extra names in witnesses.

## 6. Checks and limits

With Python 3.9.6 and no packages, run

```sh
python3 -B experiments/closed_children_overnight/j_five/two.py
```

[The program](two.py) compares section 3 with a separate
ground truth-table closure in 588 mixed states. The old
locals are a binary and two unary variables. The v original
gives them all misses. The u original is either absent or
has one of four specified assignments. Take four or three
returns, respectively, from eight given rows of u. The
only globals are h and d of the example. On u, h is
identity and d is g, erased on returns. On v take either
constant success and constant failure respectively or
identity and g. There is no split in these lists. At d
the application d I simultaneously gives all possible
successes at that head. Since h and local heads are
monotone, the direct closure can use this maximum for d
and otherwise just generate first-order applications.
The two methods agree on 106 positive and 482 negative
states, testing 258 admitted choices of replacement.

For k = 2,3,5,8 the script checks 16 typed rows and
26 evaluations of P in the long normalizer and three-value
evaluator. It checks eight corresponding products by long
normalization. This tests the local reduction and examples.
It is not an implementation of the general finite tables
or a Lean proof.

The point at which **two** matters is the surviving
unsplit state. With three initial colors there may be two
different dark tuples among the returns. Even with one
return color, two other originals might need different
projections of its root. The simultaneous implementation of
P would then need extra conditions. The proof here supplies
no stopping bound for those states.
