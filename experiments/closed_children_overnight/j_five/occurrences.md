# Counting written calls, even with re-entry

**Draft ordinary result.** In the [single-source search](tokens.md),
one input row need send to a child no more tests than the number
of written occurrences of its formal argument in the long
representative of the applied parameter. This holds for before
and inside rows, regardless of the number of dynamic invocations.
The bound is attained even by a parameter using just a spare
and lambdas.

It gives a sufficient row bound for a class of repeated-call
problems at J. In particular it suffices that the **erased**
supplies use each formal argument at most once in long form.
Unrestricted use of the variables bound inside the arguments
of a solution is allowed. Section 4 gives a stronger criterion.
This is a condition on supplies in the tests. It is not a claim
that the condition holds for arbitrary order-five inputs.

## 1. Setting and statement

Use [the two-level value model](rows.md#1-terms-and-levels).
Terms at the before level can have b and g, at the inside level
we may use b and p alone. The hit is `g I` or p respectively.
Call a supply dark when written over b alone. Take a parameter
y of order at most four. Write its value as

```text
λc₁ ... cₙ. E
```

in long normal form. The cᵢ have order at most three. Let mᵢ
count their respective occurrences in E. Count syntax, not
distinct subexpressions in a graph representation.

For any successful application to arguments Mᵢ at this level,
one can choose a [sufficient move](tokens.md#2-a-smaller-kind-of-move)
met by these arguments, including the erasure required for the
return tests. It uses at most mᵢ rows at child i. It uses at
most one continuation altogether and exactly one if y is dark.
If no c occurs then a dark y cannot hit.

## 2. One test at each written occurrence

Substitute the Mᵢ, keeping track of the original syntax of E.
Within E the only additional variables z bound on a path are
ground. This holds because each argument of cᵢ has order at
most two and the argument of g introduces one ground variable.
Record the value of each ground subexpression with z left open.
By [section 1 of the search](rows.md#1-terms-and-levels) its
abstraction over z is a miss, a constant hit or a projection
to some z. These three forms distinguish a fixed answer from
one supplied by the enclosing environment.

We generate tests for a subexpression with a non-miss answer.
Their guarantee for any other arguments Nᵢ meeting the tests
is an answer **at least** the old one after abstraction over
the same ground variables. A requested projection uses only
return tests. For a constant hit, at most one continuation is
needed. If the requested subexpression has no source name of
its own in E, a constant hit needs one continuation. Each
recursive call below descends to a different immediate argument
body. No position of E is visited twice.

* A variable z and a literal p, when available, need no tests.
  The spare cannot supply a non-miss answer. At a g head before,
  success means that its argument returns its own binder. Require
  that projection of its body. This uses only return tests.
* Consider a written call `cᵢ V₁ ... Vₐ`. In each V, the value
  of the body after abstraction over the old z and its own new
  binders is known. If the body returns one of its own binders,
  keep that projection and ask recursively for it. A miss can
  be replaced by constant b. Every other V returns either an
  older z or a constant hit. Replace each of those by a distinct
  temporary variable u at ground type, ignoring the new binders
  of V.

Apply Mᵢ to this list, leaving the temporary variables free.
Its result as a function of them is again a miss, a constant
hit or one selected u. Substituting the old z or constant hits
back gives the value of the original call, since the replaced
argument bodies had exactly those values. A miss is therefore
impossible. There are two cases.

**Constant hit.** The call contributes one continuation. Set
all the temporary variables to b. All the inputs to Mᵢ are now
projections or misses and the application hits. Require that
one hit of Nᵢ. Together with the required own-binder projections
this suffices by monotonicity. No other argument body needs a
test. In particular the old result cannot be a projection in
this case.

**Selected u.** Say u came from Vⱼ. Ask recursively for the
actual value of the body of Vⱼ, an old z or a constant hit.
In the test on Mᵢ put a constant pin at argument j. Keep the
own-binder projections and put misses everywhere else. This
is one inside return test. It succeeds **with the old source
erased**. Indeed selection of u as a projection means that the
normal form over the fresh variables actually returns u. At
either level a fixed head could not implement that projection.
Erasing the free source name in Mᵢ preserves the conversion
to u. Set u to p and the other temporary variables to b.

For sufficiency, an Nᵢ passing this inside test transmits at least
the selected input. Inside, the expression as a function of just
the one temporary variable hits at p, so it is identity or
constant hit. Before, Nᵢ has no free p. Passing the test at the
inside level forces identity, since no closed before result
could give p. Restore the actual argument bodies. The recursive
guarantees on Vⱼ and the own-binder projections suffice by
monotonicity. Thus the old requested answer is preserved.

This proves the stated invariant by induction. In particular,
if a hit in a dark expression is supplied through a selected u,
the recursion follows the hit until a continuation supplies it.
The conclusion at E is the required finite implication. The
proof bounds the number of tests by the occurrences in E, even
when a callback copies the argument body many times.

## 3. Separating the source of a hit

A useful choice at any higher head is to try its dark version
first, **without** changing the old assignments in its arguments.
If that application hits, use the preceding proof on the dark
supply. Its sufficient move works on the actual supply as well,
by monotonicity.

If it misses and the actual application hits, the head itself
must own the global source. In the tagging proof of
[the move lemma](tokens.md#3-why-these-moves-suffice), a tag
from an argument would survive erasing the head alone. Thus
the surviving tag is in the head. We may send only fresh
returns and no continuation. This costs one global-source
row on every branch. Use the finite menu bound for this move,
without needing any restriction on the number of occurrences
in the unerased supply.

At every later call the dark global tuple of a row is fixed by
its initial request. A continued row keeps its old tuple. A
fresh return uses the old tuple erased, at the inside level.
In particular switching to local returns never introduces a
new kind of dark global supply.

## 4. A decidable class of repeated calls

Consider one initial list for a given unknown. Make the finite
choice of sources in [section 1 of the refinement](tokens.md#1-marking-a-source).
We describe a sufficient condition for deciding this list after
that choice. We may keep duplicate rows separate, with their
original request indices. Let n be the initial number of rows.

For each higher global head a choose a subset Jₐ of its child
indices. Call these the protected children. Impose the following
condition on each of the dark supplies of a.

* At the before level, whenever a dark application hits, there
  is a sufficient single-source move met by the arguments with
  its continuation in Jₐ. It must send at most one row to
  **each** child in Jₐ, counting continuation and returns
  together.
* Inside, whenever a dark application hits, there is such a
  move sending at most one row to each child in Jₐ. Its
  continuation may go to any child.

Use the first condition for the original before requests, and
the second for **all** original requests with their erased
tuples viewed inside. A move for a dark application has exactly
one continuation. Require that all its chosen return tests hold
with the old source erased. Sufficiency still uses the ordinary
finite implication of the move rule.

This condition is decidable. Try the finite choices of Jₐ.
The two-level lists enumerate all argument values. For before
arguments, the return tests on erasure are just the inside
tests on their shifts. For inside arguments use the
[one-hit difference test](tokens.md#4-what-must-be-remembered)
to read those erased observations from their tables. Thus one
can check the required existence of a move for each successful
tuple. There is no enumeration of later contexts here.

**Simple syntactic test.** Take Jₐ to be the union of the
supports of the dark before bodies for a. Include a child if
its formal occurs in any such body. If in every dark supply
each protected formal has at most one occurrence, sections 1–2
give the condition. In particular, all dark supplies may be
affine in the formal arguments. Other children of an inside
supply need not satisfy any occurrence bound.

**Stopping rule.** Let K ≥ 1 bound the number of rows per
single parent in any one child of any move. It suffices to take
one plus the maximum number of distinct fresh return tuples of
any child type in the finite menus, using zero for an empty
maximum. A fresh tuple has one hit slot and each other slot is
a projection or a miss.

Use the original finite search with these two changes.

1. At any state with **no before rows**, apply the decision for
   [inside lists](sparse.md#4-exact-shape-of-the-outstanding-problem).
   No further unfolding of such a state is needed. For this
   use one shared unknown with all current variables as inputs.
   Supply the inside tuples with g erased. Expose the separate
   leaf targets using a common rigid head as described there.
   The common witness need not mention the rigid head.
2. On paths still having before rows use the bound
   `n · Kⁿ`, also allowing the first child where before rows
   disappear. Use column identification as in the
   [bounded search](rows.md#5-what-bound-would-suffice).

For completeness take a successful witness. At each higher
head choose the moves of the condition when the dark call hits,
and use section 3 otherwise. Let q count **all** surviving
global-source rows, including inside ones. It starts at n and
cannot increase on a branch. If any row had to use the second
case of section 3, q decreases in every child. If q stays the
same on a branch with a before row at the parent, all such
before rows continue in that child. Thus the child is protected
and every parent sends at most one row to it. At a first-order
or local head row count never increases. Hence row count can
multiply by more than one only at steps that decrease q.
There are at most n such steps before the inside decision
takes over. This proves the bound. The search may keep all
sound moves up to that bound. It only needs one successful
bounded tree. For soundness use the [finite-tree argument](rows.md#4-the-search-for-a-witness)
and the all-inside decision at the leaves.

Apply this separately to all initial choices. A positive tree
always suffices for yes. For no, every possible disjunct and
choice of sources must be excluded, for example by satisfying
this condition and failing the resulting complete search for
at least one required list. An unchecked disjunct is no reason
to answer no. For a supplied list of ground interpolation
tests with fixed arguments one may start directly with the
actual row values. Redundant smaller guesses for the arguments
are unnecessary. For general nested inputs use [section 3 of
the search](rows.md#3-removing-nesting-from-the-input).

## 5. Examples and exactness

**One written call may run repeatedly.** Write S = o → o,
`B = S → o`, `K z = λu.z` and Z = K b. Consider

```text
y c d = c (λz. d (K z))
c v   = v (v (g I))
d w   = w b.
```

The single written occurrence of d runs twice. The continuation
asks c for a before hit on I. The one return test asks d for
an inside hit on `K p` after erasure. This suffices for any
number of iterations in place of the two.

**Two occurrences do not always cost two.** Take these dark
supplies of type `B → o`.

```text
U c = c (K (c Z))
V c = c (λz. c (K z)).
```

For U, at either level it suffices and is necessary that c Z
hits. If c Z misses it is equal to b at ground type. If c Z
hits, monotonicity from Z to the constant returning c Z
suffices. Thus one continuation works.

Before, V on `c = λv. v (g I)` hits. The only possible
continuation met by c is at I. Yet `λv. g v` also meets it
and fails V. One additional return test on `K p` suffices
since it forces `λz.c (K z)` to be identity. Inside, a single
continuation on I suffices for V whenever it hits. To check
this, every inside c has the form `λv.vⁿ a` for a = b or p.
V hits just when a = p, as does c I. These examples concern
the number of tests of the indicated form.

**Sharp dark example.** Fix k ≥ 1. Put

```text
C = Sᵏ → S → o               Y = C → o
X : Y → (S → o) → o          order 5
M f₁ ... fₖ h = f₁ (... (fₖ (h (g I))) ...).
```

Starting with `c I ... I` (all k+1 entries identity), wrap
in calls to c for i = k down to 1. Each wrap puts K of the
previous result in position i, identity in the other numbered
positions, and Z in the final position. The resulting `y c` is
dark, with k+1 written occurrences of c. The witness
`λy g. y M` hits on the indicated before arguments.

A sufficient move met by M must include a continuation
because y is dark. M passes just one possible continuation,
at the all-identity tuple. For each i a test must also mark
fᵢ. If no test marks it, delete fᵢ from M. The continuation
still passes. Every prescribed return test still passes since
a projection is identity at S and a miss can be replaced by
identity. But the i wrap now reaches Z and fails, and the
other wraps simply pass their argument. This proves necessity
of at least k+1 tests on one child. Conversely, in addition
to the all-identity continuation, require one return test per
wrap at precisely its fields, except replace K of the previous
result by `K p`. These tests hold with g erased. For any before
c meeting them every wrap transmits its ground input, by the
same fresh-variable argument. Thus k+1 is exact.

This last family gives arbitrarily large **one-step** demand
counts as the type varies. It also shows why charging every
extra row to the use of a non-dark head would fail. It does
not establish unbounded minimum search for a fixed input.

## 6. Checks and limitations

From the root run

```sh
python3 -B experiments/closed_children_overnight/j_five/occurrences.py
```

[The script](occurrences.py) checks the four one-child bounds
for U and V on the tables of B. These are all five before and
four inside values. For the before list, a long body has an
optional string of v applications ending in b or a g head.
Under g only identity, a positive power of v on the fresh
variable, or failure need be considered. Positive powers agree
at the supplied unary projections and constants. Looking also
inside, where each g head fails, gives the listed finite closure.
The inside-only case was described above.

The script checks 6 cases of the copied invocation (one, two
or four calls with passing and failing d), and 29 cases of
the sharp family with k = 1,2,3,5,8. The latter include each
individual omission and a control erasing the base hit. It
uses two evaluators of the typed examples. Python 3.9.6, no
additional libraries. This is neither a full implementation
of the decision procedure nor a Lean verification.

The ordinary proof is pending review. In particular the
one-call-per-formal criterion does not cover unrestricted
order five. The case to understand next is repeated expansion
of one protected child by a dark supply, with an old source
and a fresh local return on that same child.
