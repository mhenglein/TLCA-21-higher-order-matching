# Two closed tests with a literal unary constructor at order five

**Draft ordinary proof for independent review.** In particular this
gives a positive decision argument for the exact input in
[issue 7](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/7).
Take the simply typed calculus with one base type o and constants

```text
a : o       c : o → o.
```

Given closed F and G of the same type A of order four, decide

```text
Z F = a       Z G = c a       Z : A → o.
```

One and the same closed Z may use a and c. Equality is αβη.
The order of o is one, and the order of B → D is the maximum
of one plus the order of B and the order of D. There is no
bound on the number of calls in Z, on their nesting or on
argument duplication. We use no assumption about how a
putative witness treats its inputs.

In fact Z can take any fixed finite tuple of arguments of order at
most four, with one closed tuple supplied for each test.
Each target can be a or c a. We call the two tests **colors**.
No atom or constant besides the ones above is needed. Permitting
extra rigid symbols, types or free variables in the solution does
not change the answer. Identify extra atoms with o and replace
each extra free name, at its resulting type, by a function ignoring
all its arguments and returning a. This substitution preserves
both conversions and fixes the problem.

## Why another two-test theorem?

The [identity child proof](two.md) uses a success signal absent from
the solution language. Here the solution can itself provide a and c.
An occurrence of c on a return path can come from the caller, the
argument, or a call made within that argument. Copying an argument
can even yield c twice. Counting which side makes a positive
Boolean observation would lose this distinction.

Our route is as follows.

1. Replace each call by finitely many sets of sufficient tests on
   its argument bodies. Keep at most one literal a and one literal
   c per color **across** all tests. Use fresh names for the parts
   provided elsewhere. The number of tests can grow.
2. At a cut with more than two tests, fix the globals but leave
   the locals free. There are just two possible open normal trees,
   one per color. At least one must start at a local. Expose a
   common head or reduce to at most two tests using the roots.
3. Use a finite least closure with a row bound computed from the
   supplied tuples. None of these decisions uses a general
   matching oracle.

Compare the repository's [order-seven interpolation reduction](../../../research/fixed_target/interpolation.md)
using Takeshi Tsukada's [order-five undecidability result](https://hexagonmath.org/pdf/2612.02069v1).
The reduction to that pair raises the order. The [order-five
ordinary equations](../../../research/fixed_target/README.md)
can repeat the unknown in the inputs. The bound here uses both
the two fixed tuples and the order of the unknown. It does not
decide an arbitrary set of interpolation rows or a left side
that supplies terms containing Z.

## 1. The smaller questions

Normalize to β-normal η-long forms, with all substitutions
capture-free. Search for the ground body of Z under its leading
lambdas. Their parameters are **globals**. A head of order at
most four takes arguments of order at most three. Such an
argument is a lambda over **locals** of order at most two, so
each local takes only ground inputs. This repeats at every
depth. Write `oʳ → o` for r curried ground inputs, including r = 0.
Only the finitely many arities in the argument types can occur.

Allow a spare b : o in the search language. A final successful
term can replace b by a since the targets omit b. A search
state asks for one common ground term M over the globals,
the current list of free locals, and a,c,b. A **row** gives

* a color t, fixing its **original closed** tuple of globals,
* one value for each local, and
* a required ground answer.

Use fresh private names z : o and h : o → o per row.
The term M and the supplied globals have no access to them.
Here is the whole alphabet. A constant entry ignores its
arguments. A projection with index j requires 1 ≤ j ≤ r.

```text
answers             a     c a     z     c z     h a     h z
entries at arity r  K b   K z     πⱼ    h ∘ πⱼ
```

A row may use z or h in its entries only when its answer
contains that name. In particular an entry that wraps a
projection in h is different from a constant. On each color
separately, the total numbers of occurrences of **literal**
a and c in all its answers may not exceed their counts in
its initial target. We do not count a or c in a supplied term.
This constraint does not bound the number of z or h z rows.

The starting rows have no locals. Use the following simple fact
throughout. If some arguments have values `K b` and a resulting
ground normal answer omits b, those arguments can be changed
arbitrarily. Indeed put separate fresh variables in their
places and normalize first. A full occurrence of one such
variable, outermost among these occurrences, would leave a b
when replaced by `K b`. The other open heads are rigid or free.
So no such occurrence remains. The same argument works with
zero arguments. Conversely a fresh name absent from an answer
may be replaced throughout an instance by a miss, by ordinary
substitution. We use both directions with **all other values
fixed**.

## 2. Ordinary moves

A common long head must work on every row. At a, check a.
At c, require an answer starting with c and pass its suffix to
the child. At a local x, a miss `K b` fails, `K z` must give z,
and `πⱼ` passes the row to child j. An entry `h ∘ πⱼ` requires
an answer beginning with h and passes just its suffix to j.
Whenever a private name no longer occurs in the requested answer,
change old entries mentioning that name to misses. This is
exact in both directions by the fact above. A row sent to no
child creates no requirements. The spare alone cannot pass a
nonempty list.

It remains to compile a **global** head y in one row. Write the
long supply at its color as

```text
λd₁ ... dₙ. E.
```

The proposed arguments to y are `λx⃗ᵢ.Mᵢ`, with a separate block of
new locals for each child i. Write Dᵢ for such an argument after
supplying the globals and the old locals of this row. These Dᵢ
are unknown to the compiler. It emits rows on the bodies Mᵢ.
Rows from all occurrences of dᵢ and all parent rows must be met
by the **same** child body Mᵢ.

### How to compile the supply

Walk down the written tree E. A recursive request has a ground
answer W of length at most one, meaning at most one unary symbol
from c,h followed by one leaf from a,z or the currently open
ground binders w of the supply. At the start W is the row answer
and there are no w. Use distinct fresh variables under lambdas.
Only a and c, a ground binder, or a fully applied formal dᵢ can
be a head. At a or a ground binder check equality, and at c
consume a leading c and recurse. At

```text
dᵢ V₁ ... Vᵣ          Vⱼ = λu⃗. Bⱼ
```

each u in a slot is ground, since dᵢ has order at most three.
A ground slot has an empty binder block. Make these choices.

* For each slot j choose a miss, a projection `πₗ`, a marked
  projection `kⱼ ∘ πₗ`, or a constant `K vⱼ`. The k are fresh
  distinct unary names and the v fresh distinct ground names.
  Only projections on **that slot's own** binders are allowed.
* Guess the symbolic answer L to Dᵢ applied to these slots.
  It has at most one unary symbol from c, the row's h or a
  chosen k, then one leaf from a, the row's z or a chosen v.
  Use an old private name only if available in the parent row.
  Each chosen k or v must occur in L. No supply binder w is
  available directly in Dᵢ.
* For a k in L choose a single unary symbol c or h to restore.
  For a v in L choose a ground word of length at most one over
  c,h and a,z,w to restore. Require that these replacements
  in L give W exactly. Keep h and z private to the parent row.
* Emit one row for Mᵢ. Its old entries are the parent's entries,
  its new block consists of the chosen slots, and its answer
  is L. Turn old entries mentioning a private name absent from
  L into misses. Rename the surviving private unary name to h
  and private leaf to z, simultaneously and without collision.
  Here a new k counts as private, as does a new v. There is
  room for at most one of each kind.
* Recurse once into Bⱼ for each non-miss slot, with its own
  binders open in addition to w. A plain projection must produce
  `uₗ`. A marked projection must produce the chosen unary symbol
  on `uₗ`. A constant must produce the chosen word for vⱼ,
  which may refer to w but not to that slot's own binders.
  Misses impose no tests on their bodies.

All recursive calls keep the **parent** old assignments and
globals, not the new entries emitted for Mᵢ. Recursion visits
strict subtrees. Thus this is a finite enumeration, independent
of the size or behavior of the proposed solution. A formal
of ground type gives one child test with an empty new block.
A supply with no formals is handled by the same walk.

### Why this handles repeated calls

**Soundness.** Induct down E. Undo the private renaming of
a successful child test, and restore any old entries or new
slots tested at a miss. This keeps L. For each used slot,
the recursive tests force its actual long value to be
the specified projection, marked projection with the restored
symbol, or restored constant. The binders are free in the
test, so this statement holds under abstraction as well.
Substituting for the surviving k and v now gives exactly W.
These fresh names were absent from Dᵢ. In particular a used
projection may be applied any number of times.

**Completeness.** For this direction only, fix the actual Dᵢ.
At a call normalize each Vⱼ with those formals supplied,
keeping w and its own u free. The result under its lambdas
is a finite unary word on a,b,z,w or an own binder. This is
where it matters that the globals are closed over just a,c
and old entries are first order and of the stated forms.
If the word ends in an own binder, keep the plain projection
when the prefix is empty. Otherwise replace its **entire
nonempty prefix** by one fresh kⱼ on that projection. If it
does not end in an own binder, represent its whole value by
`K vⱼ`, even for a ground slot.

Normalize the application of Dᵢ on these symbolic slots.
Restoring the actual words by substitution must give W.
The symbolic result is itself a unary word. Each k expands
to a **nonempty** prefix preserving its argument, so no
surviving unary symbol can disappear. A surviving k can
therefore expand only to a single symbol. Two copies of one
k on the answer path are impossible. A surviving v must
expand to an allowed suffix. No b survives. In particular
the symbolic result is one of the permitted L. Unused k
or v can be replaced by misses, and unused old private
names can be erased too, since none occurs in L. Keep
every plain projection, even if it was never forced.
All recursive requests thus chosen are true with the same
Dᵢ, so induction gives the required tests.

This argument uses fresh slot names **before** restoration.
Identifying a k with literal c at the start would lose which
occurrence paid for c. Treating a nonempty prefix as just a
projection would lose even its number of uses.

**Counts.** The literal a,c counts of L plus the counts of the
requested slot answers equal the counts of W. Plain projections
cost nothing and the marked or constant slots contribute exactly
the restored fragments. A written c at the supply head consumes
one c itself. Induction gives the count bounds across *all*
emitted rows. For a fixed child i the number of new rows
per parent is at most the number of written occurrences of dᵢ
in E, even when the solution uses its arguments many times.
Let K be the maximum of one and these numbers over all formal
parameters in the two tuples. Local and rigid moves also cost
at most K rows per child.

## 3. What can happen on a large list?

Let Tₜ be the ground long normal form of a hypothetical common M
with just the globals of color t supplied, leaving all old locals
free. This is a first-order tree over the locals and a,c,b.
Crucially, all its symbols are **legal** in a solution body.
All rows of t are evaluations of this same tree.

For a single color it is decidable whether such a first-order
tree works. Start with the answer vectors of a and b. Close
under c and each local applied pointwise with the given entries.
Use the six possible answers and one overflow value for every
other result. This quotient is exact. A unary prefix cannot
repair an overflow, projections select, and a constant entry
ignores all inputs. The finite closure is exact by induction
on first-order trees in one direction, and by recording the
generating operations in the other. We may also require a
specific root x by applying x once to vectors from this closure.
Necessity follows from Tₜ. Sufficiency follows because the
tree itself is a term, even without using the globals.

For more than two rows and two represented colors, one color u
has at least two rows. In any solution its Tᵤ must have a local
root x. A b root would fail, an a root would need two literal
a answers, and a c root would need two literal c prefixes.
The other color v can have a local root, or a rigid a or c
root. In the latter case v has **only one row**. The algorithm
does not know either tree. It tries the following finite rules.

### Different local roots

Require that each color passes its own first-order decision.
Choose distinct old locals x,y. Use a new two-row question in
the same context. Both answers are z. In color u let x be
constant z and all other locals miss. In v let y be constant
z and all other locals miss. Keep the globals of each color.

If the two open roots were x and y, M itself meets these tests.
Conversely any solution N of the two rows must have the indicated
open roots. With globals fixed, no other head can return z on
those assignments. In N replace x and y simultaneously by
functions ignoring their arguments and returning the respective
first-order trees for u and v. Do not substitute into these
inserted trees. This solves the old rows because the indicated
root discards everything below it. Both trees may mention all
the old locals. There is no capture or recursive definition.

### A local can be used now

Try a local head by the ordinary local rule of section 2.
The following two situations guarantee that one such choice
has **smaller witnesses** for its nonempty children.

* Tᵤ and Tᵥ both start at x.
* Tᵤ starts at x and Tᵥ starts at a or c, with the sole v
  entry at x a plain projection.

At a color whose root is x, a miss is impossible. A constant
z discharges its row. For each j needed at a projection,
use the long form of `M[x := πⱼ]` in child j. On any row
with plain projection j the equality is immediate, including
the possible v row with rigid root.

At an entry `h ∘ πⱼ` under the open root x, the answer must
start with h. Following branch j, the remaining selected path
cannot use x again, or any other h entry, since a second h
would survive in the answer. More explicitly, evaluation in
the first-order open tree selects a child, stops at a constant,
or emits one prefix and continues. No later step removes an
emitted prefix. Replacing every x by projection j therefore
removes just the initial h, and changing the remaining h entries
to misses preserves the suffix. This proves the required
child test. The ground-head count goes down strictly since x
occurred in M and the substitution simply selects a child at
each occurrence. For arity zero there are no such children.

### A local against a rigid root

The remaining case has Tᵤ rooted at x and one v row with
answer starting at a or c. Its entry for x cannot mention h
and is now a **constant**, either a miss or constant z.
The algorithm checks these row conditions and requires a
first-order tree P rooted at x passing all u rows. Introduce
a new local s of the same arity as x. Use just two rows.

* On v keep the old row, giving s the same constant as x.
* On u require z, with s constant z and all old locals misses.

If M worked, the tree Tᵤ certifies the first-order test.
Renaming free x to s in M passes the small question, with
no increase of size. Conversely a solution N of the small
question has open root s on u, the only way to give z there.
Replace s by the function constantly returning P. This gives
P at u. At v the function has exactly the old constant value
of x because P starts at x. Hence v still passes. This works
also for arity zero and for a v answer of c z.

These rules include every possible pair of open roots of a
solution. They require no estimate on the size of the open
trees, which need not be subterms of M.

## 4. Termination and exactness

Identify equal rows and identify columns with the same arity
and entries on all rows. Renaming a solution to use the
representative local preserves the answers and the ground-head
count. A solution after identification also works before it,
ignoring the other locals. Names of private symbols are local
to rows. Order the columns and rows canonically, for instance
by taking the least encoding under finite permutations.

Keep only states satisfying section 1 with at most **2K** rows.
With m rows a local of arity r has at most `(2r + 2)ᵐ` columns.
Only arities from the original types are needed. Thus the
following least closure is finite.

* Accept the empty state by b. For a single color use the
  first-order test.
* At two colors with at most two rows use any ordinary move
  with all children accepted. They have at most 2K rows each.
* At two colors with more than two rows try the three rules
  of section 3. Require the indicated checks and acceptance of
  every resulting state. The local rule never increases the
  row count. The other two rules give two rows and respect
  the literal bounds.

Start with no accepted states. Add states justified by checks
and previously accepted children until there is no change.
This always stops. Soundness follows by the constructions
above, along a finite derivation. For completeness induct on
the lexicographic pair

```text
(number of ground heads in a common long answer, number of rows).
```

Count each head once and then count all argument bodies.
At an ordinary move use the actual answer head and strictly
smaller bodies. On a large list use the cases of section 3.
The common local rule strictly reduces the head count on each
required child. Both two-row reductions preserve or decrease
that count and strictly decrease the row count. Column and
row identification preserve these comparisons. Thus every
solvable state enters the closure. Apply this to the starting
pair, abstract the globals and replace b by a.

This is a stopping rule for a decision procedure, not a
restriction of Z to first-order operations. The analysis
of an open tree takes place **after** supplying all its
globals of a color. Before that substitution the solution
may use them at arbitrary depth.

## 5. Worked cases and checks

For a split of the literal cost let `S = o → o`, `D = S → o`,
`I x = x` and `K u x = u`. Use the supply

```text
Y f g = f (λx. g (K x))       f,g : D.
```

Take `f s = s a` and `g s = c (s a)`. At the outer f, a
successful choice for c a is to pass a marked projection
and ask for h a. That costs one a. Its slot body needs to
give c x with x free. At g pass constant z and ask for c z.
That costs one c. The remaining request x on the body of
K x is immediate. Both costs together give exactly c a.
Replacing f by `λs.s (s a)` actually gives c (c a). The
symbolic f test would also fail, returning h (h a).

For complete two-equation examples use A = D → o, of order
four. For i,j from 0 through 4 let F and G be Eᵢ and Eⱼ.

```text
E₀ d = d I
E₁ d = d (K (d I))
E₂ d = d (λx. d (K x))
E₃ d = d c
E₄ d = c (d I)
```

Exactly seven pairs are positive. For i < 3 and j = 3 use
`λy.y (λs.s a)`. For i < 4 and j = 4 use `λy.y (λs.a)`.
To check **every negative pair** independently, interpret o
as `0 < 1`, a as 0 and c as constantly 1. Use monotone
functions ordered pointwise at arrow types. All terms are
monotone by structural induction. If d I is 0, then K (d I)
and `λx.d (K x)` lie below I, the latter by checking 0. If
d I is 1, both lie above I, the latter by checking 1. Hence

```text
E₀ = E₁ = E₂ ≤ E₃ ≤ E₄
```

in this model. All other pairs have Eⱼ ≤ Eᵢ, impossible
since Z would have to give 1 and 0 respectively.

For one more pair let F = E₂ and `G d = d (λx.d (K (c x)))`.
Two witnesses are

```text
λy.y (λs.s a)
λy.y (λs.s (y (λt.a))).
```

The second uses one call's result as input inside another
call. Both witnesses return a and c a. Doubling the use of s
in the first witness gives a and c (c a).

### Small reference search

[_literal.py](_literal.py) implements the rules over the
[typed term representation](../check.py) with `Term(o, 'a')`
and `Term(S, 'c')` as the two constants. For typed supplies
over this signature, `decide(tuples(((f,), (g,))), START)`
runs the two-row search. It builds reachable clauses, takes
least closure and returns a Boolean. For first-order tests
it searches from the root, consuming a prefix, discharging
or splitting rows, and skipping an unchanged list. A skipped
unanimous plain projection can always be removed from a
first-order answer. It also accepts any list solved by a
single first-order tree and prunes lists failing the necessary
one-color tests. It retains column order after removing
duplicates. Boundedly many columns still give finitely many
orders. The implementation is for small checks. Recursion,
memory or normalization limits give errors, never a negative
answer.

Run [the checks](literal.py) with Python 3.9.6 and no packages.

```sh
python3 -B experiments/closed_children_overnight/j_five/literal.py
```

* The compiler and independent typed normalization agree on
  2,754 calls, 262 positive. Four order-four supplies include
  the split example, repeated use of one formal, a pair of
  unary slots, and a binary slot with a ground slot.
* For 1,080 three-row states, 545 positive, the small search
  agrees with a separate bottom-up vector closure. These
  controls use two unary locals and five pairs of first-order
  global supplies, with no bound on solution size. That
  closure keeps the requested word and its suffixes on each
  row, merging everything else. It knows no rule for reducing
  a large state.
* All 26 closed pairs above give the predicted answers. The
  reachable questions include lists of four rows. The
  positive terms and the duplication control are checked by
  typed long normalization.

These checks exercise the argument. They do not establish
correctness of the general deduction or implementation.
There is no Lean or independent review claim here.

## 6. Boundary

At order six the new locals can take functional inputs. The
ordinary argument for words on a single leaf and the step that
selects one ground child of x no longer apply in this form.
With more than two initial tests a residual color need not be
alone against the local root. Even at two colors, a repeated
literal c in a target removes the one-row conclusion for a
rigid c root. None of these observations decides the remaining
cases. The next check for this result is an independent review
of the two uses of fresh names in section 2 and of the root
reconstruction in section 3.
