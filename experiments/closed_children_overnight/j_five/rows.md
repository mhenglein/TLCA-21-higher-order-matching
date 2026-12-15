# Two levels of ground requirements at order five

**Draft ordinary equivalence for review.** For the fixed target
`J = λg. g (λx.x)` the following search handles *arbitrary* pure
one-atom left sides with unknowns of order at most five, including
repeated and nested occurrences. There is a finite choice of initial
lists of requirements. In searching for a common answer to each
list, only the following data grow.

* Rows are copies of a finite set of input tests, each at one of
  two levels.
* Columns record the values of locally bound variables in the rows.
  Each entry is a failure, a success or the index of a projection.

All moves have finite, effectively computed descriptions. Each step
is either a choice of such a local column or an application of a
fixed parameter. A parameter adds a bounded number of columns and
replaces each row independently by one of finitely many lists of
rows in each subproblem. The same syntax must work for *all* rows
of a subproblem.

A solution exists exactly when the search has a **finite successful
tree**. This is a reduction of the stopping problem. It is not yet
a decision procedure. Section 5 gives a more specific sufficient and
necessary bound to seek. The [sparse version](sparse.md)
bounds the number of before rows by the initial number, even
across a cut of the whole tree. [Tracking each source](tokens.md)
reduces all extra rows to returns to one local variable each.

The main ingredients are the
[J test](../../../research/fixed_target/child.md), the two levels in
[the unary case](unary.md), and the repository's
[ground-variable bound](../../../research/fourth.md). The local
column step is related to the
[fork argument](../../../research/fork.md). The treatment of bit
observations in [C023](../../../research/observations.md#projection-targets-at-every-order)
matters for the inside level.

## 1. Terms and levels

Use the [project conventions](../../../research/problem.md).
Order starts at one, arrows associate to the right and equality
means αβη conversion. There are finitely many unknowns. Use
simultaneous capture-free substitutions. Write o for the single
input atom and S for `o → o`. Normalize the input applied to a
fresh `g : S → o` to a long ground term with the unknowns treated
as variables. We want the result after substitution to equal
`g (λx.x)`. A closed pure witness may use only its own parameters.
For unrestricted witnesses permit also a ground spare b. This
suffices even for witnesses using more atoms or ambient variables.
Send extra atoms to o and extra names to functions ignoring their
arguments and returning b. This preserves conversion and fixes the
pure equation. Conversely b is allowed in that convention.

Use two languages of auxiliary terms. Before (level 0) allows
only b and g as free names. Inside (level 1) adds a fresh
`p : o`. In a closed ground test the hit before is `g (λx.x)`
and the hit inside is p. At ground type both levels also have
misses. Use the three-element full set model with ground values
0,1,2, b = 0, p = 2 and

```text
g(f) = 1   if f(2) = 2
       0   otherwise.
```

A before hit is exactly value 1. An inside hit is exactly value
2. Inspect the long normal form. Only g can supply 1 before,
and only the bound variable can supply 2 in its body. Inside,
g never supplies 2. In particular every closed before ground
term misses when viewed inside.

For each level w and type A take the *denotable* values D(w,A).
A value is represented by a term in that language. Two terms
represent the same value if they have the same ground hits on
all of the following tests.

1. Stay at w or move to a later level v.
2. Supply a full tuple of arguments in the language at v, bringing
   the result to o. At o this is the empty tuple.

Put u ≤ v if every hit of u is a hit of v on these tests. Write
`shift` for viewing a before term inside. This is well defined
because the tests already include that level.

These orders respect application and substitution. Here are details
to avoid relying on definability of arbitrary finite functions.
Temporarily work on terms. At ground type compare by preservation
of the hit at the given level. At an arrow compare on every pair of
related arguments at every later or equal level, using the result
relation at that level. The relations persist at later levels.
For ground terms this uses the fact that before terms always miss
inside. Every term sends related assignments to related outputs,
by induction on terms. For g at level 0, a hit on the left requires
its argument to hit inside on p. Compare at the pair p,p. At level
1 the output of g cannot hit. All other generators are immediate.

Each term therefore relates to itself. The relations are transitive
by type induction, using the same middle input on one side. They
coincide with the tests on identical arguments above. For the
reverse implication at an arrow compare first on the same input,
then use self-relatedness of the right term to change the input.
Consequently representatives can be exchanged under any term in
the language. The raw full function spaces on three elements
bound the size of every D since identical raw values pass the
same tests.

At `oʳ → o`, including r = 0, the values at each level are exactly
miss, hit and the r projections. A normal body returns a parameter
or has head b, g or, inside, p. A before g head either succeeds
independently of all its ground inputs or fails independently.
A ground input from before cannot supply the variable required
under g. Inside, a g head fails. Thus shift retains projections
and sends both constants to miss. Miss is least. Different projections
are incomparable. Inside, hit is greatest. Before, the constant hit
and a projection are **incomparable**. On all b inputs the constant
wins before, but on p inputs only the projection wins inside.

## 2. Computing the finite data

We need to list D(w,A) only for A of order at most four. A finite
semantic carrier alone would not give this list. The following
argument supplies an effective enumeration with representatives.

Write `A = A₁ → ... → Aₙ → o`, with each Aᵢ of order at most
three. Denote the size of the raw full function space of type B
by s(B), starting from s(o) = 3. Put

```text
L = 1 + 2 ∏ᵢ s(Aᵢ).
```

In the ground body of a long representative, besides its n leading
parameters, b,g and possibly p, only **ground** variables can be
introduced under lambdas. Indeed an argument of any head has order
at most two. Let m bound all the numbers of ground variables
introduced by one such argument, including one for g.

Fix a ground subbody with extra ground variables z. Fix one of
the levels from w onwards and a tuple of denotable values for
the n leading parameters at that level. Substitute representatives
for just the parameters and normalize with the z still free.
The hit for any assignment to z depends on at most one of them.
A z head returns that variable. The heads b and p are fixed. A g
head always misses inside. Before, in the body under g only the
new bound variable can give the pin. No before assignment to z
can do so.

Take the union of these needed variables over both levels and all
such tuples, and if possible one default variable from z. This
uses at most L variables. Identify every other z with the default
by a capture-free renaming. When used again in the original
context the new body has the same hits on all assignments and
levels in question. The identity of the representatives of the
leading parameters is immaterial by section 1.

Here is an explicit finite closure for this argument. Work with
the fixed leading parameters, and anywhere from zero to L+m
additional ground variables. At each such context keep ground raw
tables on all assignments to the parameters and variables. Fix the
interpretations of the auxiliary names. Generate with the available
heads in long form, forming each argument by abstraction over its
block of ground variables in an allowed context. Also close under
arbitrary renamings of the additional ground variables between
these contexts. Retain one expression per table. The table for a
new head application is computable from its children's tables.
There are only finitely many, so closure terminates.

This covers every ground body in the listed contexts up to
agreement on denotable inputs. Induct on height. Reduce the
additional free variables to at most L as above, without changing
height. Each argument body now uses a context of size at most
L+m beyond the leading parameters and has smaller height.
Use the induction hypothesis, bind the block, apply the head and
rename back. The comparisons at later levels justify abstraction
and the term property justifies application. Retaining a different
expression with the same full table is harmless.

Abstract the leading parameters. Compute the lists recursively in
type size, at both levels, identifying representatives by their
hits on the already computed argument lists. Thus the orders,
shift and all the required applications are effective. This proof
does not use a test of arbitrary semantic functions for definability.

## 3. Removing nesting from the input

A request at level w on an unknown X consists of a tuple of values
for **all** its parameters from D at w. Its meaning is that the
witness applied to that tuple must hit at w.

We first compute a finite disjunction of finite sets of such
requests. Start at level 0 on the long ground input of section 1.
In a recursive call let all surrounding bound variables already
have values at the current level. At a ground head with arguments
`u₁,...,uₙ`, guess a tuple `d₁,...,dₙ` of values at the current
level and at their respective types.

* At an unknown head, record the corresponding request. At a
  known head check that its value on this tuple hits.
* Require each actual argument uᵢ to be at least dᵢ. Write uᵢ
  as its block of lambdas followed by a ground body. At every
  current or later level and every tuple for that block on which
  dᵢ hits, recursively require the ground body to hit. Shift
  earlier assignments when moving inside. For a ground argument
  the block is empty.

Use conjunction for all the required tests, disjunction over
tuple choices. Recursion is on proper subterms. If an argument
has no positive tests it creates no request. Each head in the
normalized pure input is g, an unknown, or a variable bound in
an argument. The unknowns have order at most five, so every
guessed or bound value has order at most four. Redexes in the
input before normalization impose no further condition.

For any fixed simultaneous substitution the rule is exact.
A successful call permits its actual arguments as guesses.
Conversely the subgoals give the inequalities from section 1,
so a hit on the guessed tuple gives a hit on the actual tuple.
This reasoning works even for an occurrence of X inside its own
argument. The request concerns one and the same witness every
time. Once a disjunct is chosen, each unknown's list can be
solved independently.

## 4. The search for a witness

Fix a list for one unknown `X : A₁ → ... → Aₙ → o`. Seek the
body of `λa₁ ... aₙ. M`. Keep all its leading parameters fixed
by name, called global parameters below. The only additional names
available to M, besides a possible spare, are the local variables
bound in its own argument terms. Each argument has order at most
three. Each newly bound local variable has order at most two.
This last restriction uses the order-five hypothesis.

A row consists of its original request index, its current level
and a value for each local variable. Global values are read from
the original tuple, shifting if necessary. Start with one row per
request, at its own level, and no local variables. Each row asks
for a hit of one common ground term in this context. Equality of
rows below means equality of the level and **all** global and
local values. We can coalesce equal rows.

A node chooses one head available in the syntax, shared by
every row.

* **Local or first-order global.** For a ground or first-order
  head, a miss entry forbids this move. A hit entry is discharged.
  Send a row with projection i to child i with the same assignments.
  All children, including empty lists, require syntactic arguments.
  A ground head has no children. The spare, if permitted, has only
  miss entries.
* **Higher global.** For each row independently choose a tuple on
  which its value of this head hits. All arguments have order at
  most three. For each child form one joint list from **all**
  tests for domination of its chosen value, exactly as in section 3.
  A new row inherits the global and old local assignments,
  shifted if needed. Append the tested tuple for this child's
  block of local variables. At those types the entries have the
  three forms in section 1. A hit before can become a miss upon
  moving inside. A projection keeps its index.

When the whole list at a node is empty, any well-typed ground
term suffices. With a spare use b. Without a spare do the usual
finite inhabitation check. Keep the set of available types,
choose any head of an available type and require inhabitants
for each argument in the context extended by its own leading
binder types. Use least closure on these finite sets of subtypes.
Two variables of the same type are interchangeable for
inhabitation. Induction on long terms in one direction and
construction of terms from finite derivations in the other prove
the check exact. This case applies also to an unknown that never
received any requests.

**Equivalence.** A finite successful tree prints a term by
abstraction on each child block and application of the selected
head. Induction from the leaves proves every hit. For a higher
global the rows at each child say exactly that its argument
dominates the chosen values in all rows. Conversely, given a
long term satisfying the current list, choose its head. For
each higher global use the actual denotable arguments row by
row. Its children satisfy the new lists, so induction on the
term yields a finite successful tree. Ground columns, repeated
calls and branches never selected in any row are all covered.
No choice made in this proof permits a different head for
different rows of the same subproblem.

The menus for each global are finite by section 2. In particular
they do not depend on the current number of columns. This is an
exact search with unbounded states, not a claim that feasibility
of arbitrary finite menus reduces back to matching.

## 5. What bound would suffice

One may delete a repeated column of the same type with identical
entries by renaming to the other variable. One can also replace a
column by a pointwise greater one of the same type, by section 1.
This comparison must include tests inside even if the column
currently occurs only in before rows.

With at most N rows, at most

```text
∑ᵣ (r+2)ᴺ
```

distinct local columns are needed. Sum over the finitely many
available local arities r, including zero if present. Columns
differing in type cannot be identified. For a fixed row bound,
use the moves of section 4 up to row identification and deletion
of identical columns. Omit a move if a reduced child exceeds
the bound. Use least closure of the finite resulting table of
states. This decides existence of a finite tree in the bounded
search. A term using one retained variable works under weakening,
so a yes is sound. A tree using at most N rows at every node is
retained: at a deletion rename the rest of the tree to use the
other column. Old duplicate columns stay equal even on a shift.

Conversely a decision algorithm on the original inputs would give
a computable sufficient row bound. On no instances return zero.
On yes instances increase N from zero until the finite search
succeeds in some disjunct for all unknowns. The finite-tree
equivalence guarantees eventual success. Hence the existence of
a computable sufficient row bound is equivalent to decidability
for these inputs. The procedure does **not** provide that bound.
