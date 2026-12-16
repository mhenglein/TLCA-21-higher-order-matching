# One inside row per input by replacing the first local

**Ordinary decision proof for review at order five.** Work at
`J = λg.g (λx.x)` over one atom. The following sufficient
condition puts no restriction on the number, arities or types
of arguments of an order-four parameter, beyond the order.
It allows arbitrary copying, capture-free substitution and
re-entry. It uses a finite test on the supplied tuples.

### Simple version

Take one before request and any number of inside requests for
the same body. Let d be the before global input with g erased.
Let T₀ be the set of initial inside global inputs **other than
d**. For each nonempty proper subset S of T₀ ask for one ground
expression over the globals, a spare b and two ground holes z,w.

* At d it must return z.
* On every input of S it must return w or the inside pin p.
* There is **no** requirement on T₀ outside S.

If all these expressions exist, there is a computable bound
on simultaneous local returns. It suffices to test subsets
obtained by omitting one input. There need be **no** expression
for the whole set T₀. The result also holds for several before
requests whose erasures coincide as in section 1. Section 4
allows distinct erasures under a more general finite test.

The principal reduction takes any solvable mixed cut that can
no longer split, and gives it **at most one inside row per
represented input**. A variable can be live on many different
calls with differing assignments. The new row only asks for
a hit at the head seen when the locals are left free. Other
rows may see this very variable replaced by a miss. We check
below why this suffices both in the written body and on its
repeated applications. Section 5 gives bounds for both the
augmented and the original rules.

### Relation to other methods

If all of T₀ can be separated at once, one can first solve
the inside requests alone and put their answer in the second
hole. Here the proper-subset condition can hold even in the
absence of such a split. The [two-input proof](one.md) needs
no query assumption for its two inputs. Simply counting maximal
words instead of inputs [can fail](zigzag.md). The
[transmission proof](transmission.md) handles many inputs
under a different condition, when no individual erased inside
input can be separated from d. Here every proper group may be
separated even if several inputs have different orders of
reading. We use the [inside tests](cuts.md), based on the
project's [projection-target decision](../../../research/observations.md#projection-targets-at-every-order)
using Padovani's cellularization, and the idea of filling
cut-off leaves from [the three-request proof](triple.md).

## 1. Inputs, queries and moves

Use the [two levels](rows.md#1-terms-and-levels).
The atom o has order one. The order of an arrow is the maximum
of one plus the domain order and the range order. Use αβη
equality and long normal forms, with fresh names. Put
`I = λx.x`. A common ground body over the globals, its old
locals and b has to give

* `g I` on before assignments over b,g, and
* p on inside assignments over b,p.

The body itself cannot use g or p. Globals have order at
most four. Each old local has type `oʳ → o`, possibly r=0.
Before it receives a projection or the constant miss b.
Inside it may also receive the constant hit p. A global
input means just the tuple assigned to all globals. Many
rows of an inside input can differ on old locals. Keep all
initial parameters global if desired.

Erase g to `λv.b` and normalize. Group before requests
having componentwise α-identical erased global inputs
and the same initial local entries. We use common local
entries within each such class throughout. For the general
test assume that classes have distinct erased global inputs,
as is automatic with initially all parameters global.
Use fixed representatives, recognizing equality by long
forms. An inside tuple exactly equal to an erasure uses
that same input label. Extra coincidences of positive
tables need not be detected.

**Ground queries.** With ground holes free and a specified
input supplied, a query returns a hole or b or p. The
last possibility is absent on an erased before input.
A promise of a hole allows either that hole or p. A
promise of a hit requires p. These finite demands are
effective. Give the desired hole p and the rest b, or
all b for a hit. Use the [inside decision](cuts.md#1-a-fixed-finite-family-of-global-tests)
with the holes as extra formal arguments. This gives a
single implementing term when the demands can be met.
In particular at an erasure d a promised hole must actually
be selected. The same hole is selected with the original
before supplies. Indeed erasure in a long open form
can replace a g head by b but cannot expose a new hole.

**Ordinary steps.** Use the [sparse moves](sparse.md)
before, with one common continuation profile within a
before class. At a higher head, on that class either
stop all its before requests, or continue all of them
into the same child with the same entries for its new
locals. Extra tests from that class have its erased input
and the old local entries shifted. On inside rows use
ordinary positive tests, leaving the old locals and global
inputs fixed.

Here is why simultaneous steps suffice. In any successful
body, within one class the [common-site and common-move
argument](probes.md#1-erasure-and-common-before-tests)
locates the same surviving written site and, above it,
the same applied occurrence of a callback on all the
class's before requests. Tag each cut g of a supplied
term at its written use. After the cut-offs, the same
chosen ground leaf must have been a g on every request.
At the selected head itself the sparse proof needs only
inside tests of its child arguments with g erased. Above
it use the dark head on that class. The one surviving
argument occurrence receives identical erased supplies
with its surrounding ground binders set to b, hence
the same projections and misses. Combine the common
continuation test with the inside tests in the sparse
proof. Restoring the actual head and supplies only helps
by the substitution order. One can choose this evidence
afresh at the current head for each class. A first-order
head either projects in the same way on a class or has
no projection on it. In the latter case all requests
using it must hit there. This proves the stated rule
without asking classes to choose the same path as one
another.

## 2. Preparing a cut

Let Q denote the set of remaining before classes and
`D = {d(a) | a in Q}`. Write T for the inside inputs
now represented. If there is no before request, use
the inside decision. Otherwise first check the inside
sublist. Reject on failure and retain an answer A on
success. Use b if the sublist is empty.

Remove unanimous local projections by substitution.
Use any available [split](one.md#2-permitted-splits-and-the-erased-tuple)
by a local column or a binary global query. A split
has no misses and discharges some rows by hits or
uses more than one branch. Use the promises on D for
the before rows. Every branch has fewer rows. If there
is no split call the cut unsplit. In reasoning about
this case assume T nonempty.

Suppose a body M works. Supply the actual globals on
each t in T but leave all old locals free. The open
normal form at ground type is either p or has an old
local x at the head. A b head would fail every row
there. Define Sₓ to be the set of inputs with head x.
On any row with input in Sₓ the entry of x cannot be
a miss. If `d(a) ∈ Sₓ`, the head is x also before
on class a, since erasure cannot expose it. Thus x
must project there.

If `D ⊆ T`, a solution would give a split or a
unanimous projection. In fact, on each d in D the
open head is a local, since there is no p. Two different
heads give a split by replacing the locals by constants
at two holes. The same construction discharges pin
heads. If all have the same local head, including the
inputs outside D, nobody can miss on this column.
This proves [the covered obstruction](cuts.md#4-a-necessary-condition-at-a-mixed-cut)
here. Reject this unsplit case.

## 3. One erased before input

Suppose D is the singleton {d}. In an unsplit solvable
cut, `d ∉ T`. Hence T is a subset of T₀. If a local
x is the open head on **all** of T, then x has no
projection before. Otherwise it would have one on
the whole class and no row could miss on this column.
It would already have split or been removed.

For every x let its required before value be the old
projection or miss. The following operations can
implement a new variable of x's type with that value
or better before and with a **constant hit** on Sₓ
inside. We make no demand inside elsewhere.

1. If Sₓ is empty, use x itself.
2. If x misses before, take the constant at A.
3. Otherwise use the query for Sₓ in the introduction.
   It is available since Sₓ is a nonempty proper
   subset of T, hence of T₀. Apply the query with
   `x z₁ ... zᵣ` and A in its two holes and abstract
   over the fresh z's.

All are common terms, including when the assignments
to x differ across the old rows with one input.
In case 3 the query selects its first argument before,
and on Sₓ it selects A or already returns p. In case 2
the miss is least before, also after shifting.

**New list.** Use one new variable per old local x
and give it x's old before entries. Keep the same
before globals. Give each t in T just **one** row,
with a constant hit at the new x if `t ∈ Sₓ`, and a
miss everywhere else. For an open p head this means
misses on every new variable. Identify identical
columns.

**Forward.** Rename the locals in M accordingly. It
works on the new list. On a before request the entries
are unchanged. Inside, the conversion with old locals
left free gave an x head or p. On substitution the
former gives p independently of every argument.
The latter stays p. The argument is unaffected by
old local heads occurring again below a lambda or by
copies of the same written use. Renaming and identifying
columns does not increase ground head count.

**Backward.** In any solution of this new list
substitute the above implementations simultaneously,
using one representative of each identified column.
On every old row the implemented values dominate the
promised ones on the new row. The substitution order
therefore gives the desired answer. In particular a
variable missed on the new row may now have a positive
value, without disrupting the test. This implication
is required for *arbitrary* solutions of the new list.
The chosen M is needed only to show there exists a
successful reduction.

## 4. Finite test for several erasures

Use every nonempty subset Q of initial before classes,
and every nonempty subset T of the pool of initial inside
inputs and all initial erasures. Use only `D ⊈ T`. Skip
a choice if a binary query on D and T already discharges
some row or splits them with no misses. This is detected
by enumerating binary promises with the indicated effect.

Try all nonempty `S ⊆ T` and all `P ⊆ D`. S stands for
the group with a particular local head x. P stands for
the erasures of the before classes projecting at x.
Use only choices with these three properties.

1. `D ∩ S ⊆ P`.
2. If S=T, then P is a proper subset of D.
3. A binary query on just T can promise one hole on S
   and the other on its complement in T.

The first two follow at an unsplit solvable cut as in
section 2. For the last one, use the successful M with
x replaced by the constant at the first hole and all
other old locals by constants at the second. A p head
already fulfils a promise.

**Test.** For each such choice ask for a query with
ground holes `w,z` and separate holes `z_d` for
`d ∈ P ∩ S`. Require

| Input | Promise |
|---|---|
| `d ∈ P ∩ S` | its own `z_d` |
| `d ∈ P` outside S | z |
| `t ∈ S` outside P | w |

Require no result on any other input. If one of these
finite questions fails, this test gives no conclusion.
There are only finitely many choices of classes and
inputs. Section 1 applies to any finite number of holes.

### Why it works

Fix one real open head x and write `v = x z₁ ... zᵣ`
for fresh variables zᵢ. For each `d ∈ P ∩ S` supply
M with d, still leaving the old locals free. Its long
ground normal form is a first-order tree in these
locals ending at b or a ground local. Replace every
b by the ground expression v. Call the result L_d(v).

* At the before class with erasure d all old locals
  are projections or misses. The old tree with the
  given local assignments returns b. **Where it stops
  matters.** To ensure it stops at a replaced b leaf,
  follow the path on the original before expression.
  That path above the first g uses projections only.
  A miss there would contradict success. Erasing g
  gives precisely the b leaf at the first g. Thus
  L_d(v) returns v on this class.
* On an old inside row with input d the original tree
  returned p. It cannot have reached b. The same
  projection path and constant hit still give p
  irrespective of v.

In particular this step does not assume that any
term returning b on projections and misses reaches
a literal b in its syntax. It uses the successful
**before** calculation. It needs no term giving a
new binder to an older argument.

Use the query of the test with w filled by A, z by v
and each `z_d` by L_d(v), and abstract over the fresh
variables. At a projecting before class this gives v,
including under the shift, by the open-hole property
and the selected branch. Other before classes require
only a miss. On every row of S it gives a constant hit
by the calculation above or by A. This is exactly the
implementation needed for section 3. For a head with
S empty use the original x.

This proof allows disagreement between projections,
and also misses at other classes. No before projection
is strengthened to a before constant hit.

### Another way to check the step at a particular cut

The global test is convenient for a decision theorem.
For any individual proposed group and local x there
is also a direct finite test. Ask for an implementation
using the globals, old locals, spare and r fresh ground
holes. On each d in P with its old before local entries
require the prescribed projection. Set just its chosen
hole to p there. On each old inside row of S set all
holes to b and ask for p. This is an inside-only question.
At d with holes open the result is the required hole,
so the projection really holds before. On S monotonicity
gives the constant hit. This can succeed even when a
selector in the table was unavailable. Failure to pass
the global test does not justify returning no.

### Optional restriction to possible projection sets

One can omit P from this test if the following finite
calculation excludes it. At a surviving set of classes
form the collection of projection sets of the initial
old columns restricted to those classes. Add the possible
sets introduced at ordinary steps, as follows.

For each higher global, fix a child into which all
the surviving classes continue. Among these classes
use their respective **dark** head values. At each
value take one sufficient sparse move continuing to
the child, met by some tuple of denotable arguments.
When a head is literally
`λc₁ ... cₖ.cⱼ δ₁ ... δₛ` with fixed projections or
misses δ, use just that continuation. This direct
choice on the dark head suffices. If any class has
no choice, this combination is impossible. Otherwise
record at every new slot which classes receive an
actual projection, trying all combinations. Include
all resulting sets. This is a finite overestimate
using [the tables](rows.md#2-computing-the-finite-data).

The calculation includes the choices of section 1.
If the selected site is further down, the dark head
with the supplied arguments still succeeds. A direct
choice then gives the required hit in that child.
A before class stopping at the head or taking a
different child cannot be present in this descendant.
Recomputing the combinations on just the surviving
classes therefore covers every restriction needed.
The compression itself copies before vectors, and
no other rule adds a local column. In the search use
only introductions respecting these sets. The same
argument applied to every smaller group shows that
this invariant is hereditary. No test of which
solutions actually exist enters the calculation.

## 5. Search and the bound

For each prepared list to which section 3 or 4 applies,
write

* m for the initial number of rows, including all
  initial before requests,
* q for the initial number of before requests,
* l for the size of the pool of inside inputs, and
* K ≥ 1 for a bound on the number of tests sent to
  a single child by one parent row in the finite
  ordinary menus of section 1.

In section 3 one may take l equal to `|T₀|` since the
remaining before classes are either the entire common
class or absent, and an unsplit list with d is rejected.
Use a table with capacity

```text
max(m, (q+l) K)
```

for rows, counting any list on entry to the inside
decision. Its internal decision is separate. Identify
equal columns of the same arity and duplicate inside
rows. The arities come from the initial types and
their subtypes. There are at most `(r+2)^L` possible
columns of arity r at L rows. All data in the table
are finite.

Use the inside decision on all-inside lists. At a
mixed or before-only list of at most q+l rows, allow
the ordinary steps of section 1. On a larger list
do the preparation of section 2, taking any available
split and removing unanimous projections. If still
unsplit and large, reject the covered case. Otherwise
guess for each represented inside input its open head
among the locals or p. Make the new list as in
section 3. Require the implementations by the direct
check of section 4. Use b for empty demands.

Compute the least closure. All rules reconstruct
terms. For completeness, reason at a solvable list
with a minimum ground head count of a long answer.
Use also the number of rows and then the number of
columns to break ties. Ordinary calls go to proper
children of smaller head count, by the common-move
proof. A split keeps that answer on each smaller list.
Removing a unanimous projection never increases the
count and removes a column. The new list of section
3 does not increase head count and reduces row count
strictly when the rule is needed. Its implementations
exist by section 3 or 4. Thus the chosen derivation
tasks descend in this lexicographic order. In particular
there is no assumption that expanding a query or the
inside answer A gives a small term.

**Original simultaneous local returns.** Return zero
when the decision is negative. Otherwise reconstruct
a witness, expand its implementations and take long
normal form. Let H be its ground head depth and K′ ≥ 1
the corresponding maximum menu size per parent row
and child in the [original single-source rules](tokens.md).
Those rules have a derivation on this term. Thus
`m (K′)^H` simultaneous rows at a cut suffice, in
particular for all local returns there. This is a
computable bound from the input. The displayed table
capacity itself only applies to the augmented search.

For unrestricted witnesses use the spare convention
of [the input reduction](rows.md#1-terms-and-levels).
For closed pure witnesses first check pure inhabitation
of the unknown types. Fill the spare in the final body
by a closed-in-context pure ground inhabitant under the
leading abstractions, normalizing before the last count.
For nested occurrences use [the finite disjunction](rows.md#3-removing-nesting-from-the-input)
and take a maximum over prepared lists for the original
bound. A negative conclusion for the entire input requires
excluding all alternatives.

## 6. Examples

### No total split

Take a ≥ 1 before classes and n ≥ 3 inside inputs.
Give n selector globals sᵢ of type `oᵃ⁺ⁿ → o`. At a
before class j every sᵢ projects to j. At inside input
tₖ, sₖ is a constant miss and all other sᵢ project to
a+k. These globals suffice to distinguish each proper
subset of the t's from every d. In fact, if tᵢ is
absent then sᵢ can realize any desired choice of
holes indexed by the remaining inputs and the d's.

For a concrete higher global write `Bₙ = oⁿ → o`,
πᵢ for its projections, `S = o → o` and

```text
y : (Bₙ → S → S → o → o) → o .
```

Use the following supplies.

```text
before   y c = g (λz.c π₁ I I (c π₂ I I z))
tᵢ       y c = c πᵢ I I (c π₁ I I b) .
```

There is **no** total splitting ground query on all
the t's and even one d. A long ground expression over
these globals, b and holes must start with a hole for
the result to be a hole everywhere. A y head fails
on d and an sᵢ head fails on tᵢ. All these input tuples
are dark.

For a=1 the simple condition holds. For any a take
initial old unary locals having identity on every
before class, and no other old locals. This example
passes section 4 with its projection-set restriction.
Indeed no continuing move can use y at a dark before
supply, so every possible local projects on all
surviving classes. When any tᵢ is absent, sᵢ suffices.
When all are present and T includes an erasure, a
proper S is impossible by property 3 and the no-split
argument. When all are present and T contains no
erasure, a proper S omits some tᵢ. In both cases
S=T cannot arise with a full projection set. Thus
the test handles different erasures even with no
total split.

Here is a body for this example. Use old unary
letters uᵢ,wᵢ. At each input tᵢ take two rows. Give
uᵢ a hit on the first. On the second give uᵢ identity
and wᵢ a hit. Miss all other old entries. Take

```text
M = y (λf v w z. f (u₁ (v (w₁ (w z)))) ... (uₙ (v (wₙ (w z))))) .
```

Use the successful M as the inside answer A. On
each tᵢ the open head is uᵢ. A replacement for uᵢ
on argument z uses sⱼ for any j different from i,
with `uᵢ z` on all before branches and A on all
inside branches. In the new list tᵢ requires just
a hit on the new uᵢ. The remaining variables are
missed there. Thus in this example even the arguments
of the first local can be simplified. The written
callback is used twice on the before path.

### Different projections and a miss

For a local illustration of the covered-input step
use a three-way global selector s, a ground global
t, a binary local x and a unary local w. Take

```text
M = s (x (w t) b) (x b (w t)) t .
```

At before rows 1,2,3 choose the respective projections
of s and supply `g I` at t. Give x the first projection,
the second projection and the miss respectively, and
w identity. On each of the first two erasures take two
inside rows, one with x a hit, the other with x projecting
as before and w a hit. All unspecified locals miss.
The two trees of section 4 are

```text
L₁(v) = x (w v) v
L₂(v) = x v (w v) .
```

Fill the first two holes of s with these expressions
at `v=x z₁ z₂`, and the third with b. This preserves
the required before projections and hits on all four
inside rows. Swapping the first two trees loses a
hit on each input even though the before projections
still work. This example checks the local construction.
Its own global selector already splits the list.

## 7. Checks and limits

Run from the root with Python 3.9.6 and the standard library.

```sh
python3 -B experiments/closed_children_overnight/j_five/heads.py
```

[The script](heads.py) evaluates the first example at
`(a,n) = (1,3),(2,3),(3,4),(3,6)`. Using the selector
description in section 6 it tests 4,574 choices of
before and inside subsets and checks 556 selector
requirements left after filtering. It compares typed
long normalization and the separate finite evaluator
on 107 body trials and 109 selector trials, and checks
12 products by normalization. For the second example
the originals, implementations and swapped controls
give 43 hits and 20 misses.

The criteria are sufficient. An unseparable group can
force a first variable to transmit on several rows
and actually return the pin on others. The open-head
step does not prove that a single constant hit can
always be provided on such a group. The unrestricted
return bound is still open here. There is no Lean
verification of this argument.
