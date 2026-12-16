# Two probes for a return to one new variable

**Ordinary proof for review.** At `J = λg.g (λx.x)`, take a
prepared list with one before request and r inside requests
at order five. There is a computable sufficient bound on
simultaneous local returns in the following class.

* Each order-four parameter takes just one callback, with
  **at most two functional parameters** in that callback.
  These two parameters may have arbitrary ground arities.
  Arbitrarily many ground parameters of the callback are
  allowed. Order-three and lower globals are unrestricted.
* There is **no test on the inside inputs**. They may
  distinguish the erased before input, one another, or
  neither. Local entries can vary from row to row.
* One may take **any positive number of before requests**
  if their erased supplies have the same long forms.
  Section 1 states the exact convention.

The more general finite test of sections 2 and 6 also
allows multiple callbacks and larger arities. In the
augmented search `r+1` ordinary higher heads suffice along
the before path. The proof uses unary tests on the variables
in scope as first-order operations. Their implementations
can themselves be large. Section 5 gives a separate computable
bound for the original rules.

This extends [transmission](transmission.md) in one direction.
It handles a separating probe that misses at some third input.
It uses two ideas. To resolve a return from the before request
in the continuing callback one must already have inspected
some newly supplied variable. With one usable new variable
left, even a context that calls the rest of the solution
repeatedly can be replaced by two unary tests. The
straightforward extension of this replacement to two
**remaining** variables fails.

## 1. Erasure and common before tests

Use the [two-level conventions](rows.md#1-terms-and-levels),
one atom o of order 1, arrow order `max(1 + domain order,
range order)`, αβη equality, long forms and simultaneous
capture-free substitution. Write `S = o → o`, I for identity,
`K x = λu.x` and b for a ground spare. The body sought may
use b, globals of order at most four and locals of types
`oᵐ → o` with m ≥ 0. It cannot name g or p.

The q ≥ 1 before requests have supplies over b,g and want
`g I`. Assume their global supplies, after `g := λf.b`
and normalization, are componentwise **identical up to α**.
Call this common tuple d. Initial locals have the same entries
on these requests, projections or misses (constant b). One
can instead keep all leading parameters among the globals.
Each inside request uses globals over b,p after removing g,
with local entries projections, misses or hits (constant p).
It wants p. Write t for such a global input and `t°` for
its erasure `p := b`.

**Shared site.** In a common successful long term all q
before hits come from the same written application of a
global. Normalize each supply with its own formal parameters
free. Replacing an application of g by b simply cuts off
that subtree. The remaining trees are the common d. In each
copy of a supplied tree at a written application, give its
surviving b leaves distinct fresh ground names. At this point
a leaf may stand for b or for a cut g application. Normalize
the whole dark ground expression with these names still free.
The selected leaf is determined independently of the before
request.

For precision, tag also any ground b in the solution and in
the assigned locals. On any request one may replace each cut
g head by a constant function returning the name of its cut.
This is substitution for separately named g occurrences
in the original conversion. If the original result is `g I`,
the result after replacement must be the name of the surviving
g. That g cannot lie strictly inside a cut g in a supplied
long form. A surrounding g there stays rigid and cannot expose
its argument. Thus the selected leaf is a cut g on **each**
request. Keeping actual supplies only at its written global
site and erasing them at all others preserves all q successes.
Inside retain actual t at every site. Restoring erased g's
in the end is sound by [the substitution order](rows.md#1-terms-and-levels).

**Shared continuation.** At a higher head y strictly above
the chosen site, use its common dark value from d. The actual
arguments Mᵢ on different before rows can differ. After erasure
their open long forms coincide because all supplies coincide
there. In the long body of dark y insert the Mᵢ at their
fully applied occurrences. Again label the erased leaves of
each inserted copy separately. The same argument picks **one
applied occurrence** `cⱼ U₁ ... Uₘ` of an argument, common
to the q rows. No part of dark y supplies g on its own.

Use [the sparse proof](sparse.md#3-one-test-for-a-surviving-application)
on this occurrence. In the U's all argument copies are erased.
Set surrounding ground binders to b. The resulting tuple δ
of projections and misses is the same for every before row.
On each row the argument Mⱼ passes this before test. Combine it
with all positive inside tests of the erased arguments, common
across rows. This is a sufficient move by that proof. We can
drop redundant tests to reach a common inclusion-minimal move.
A dark y cannot lose its before test altogether in a move met
by the actual arguments. Their erasures would still meet all
the inside tests and could not supply g.

This proves that up to the chosen source one can use the
**same moves**. At the chosen global use the original supplies
and stop all before paths. The argument copies there have no
g left, so the [sparse lemma](sparse.md#2-the-finite-menu)
allows inside tests alone, potentially different for each
request. At first-order heads use the ordinary projection or
hit rule. In particular the nonseparation theorem of
[transmission](transmission.md) also works for q such before
requests, using the very same d and inside inputs.

## 2. How many new variables are left?

Here is a finite sufficient test on the before inputs alone.
For every higher global y, use the sparse menus of its dark
value on d. Quantify over inclusion-minimal sufficient moves
with a before continuation that can be met by a tuple of
denotable before arguments. These menus and the joint test
of all entries of a move are effective by the
[denotable tables](rows.md#2-computing-the-finite-data).

If the before continuation is the **only** test anywhere
in the move, allow the move. Otherwise let j be its argument.
Let D be the slots projecting in δ. For every extra inside
test τ of this move on that same argument j form

```text
L(τ) = { i in D | τ hits at i or selects a different
                   projection there from δ }.
```

A miss is not in L(τ). Ignore moves with an empty L(τ)
for some such τ, as justified below. Let m be the least
size of a subset of D meeting every L(τ). With no extra
test on j take m = 0. Require

```text
|D| − m ≤ 1.                                             (1)
```

Section 6 gives an alternative if (1) fails. Do not ignore
a move merely because its extra tests are on **other**
arguments. Those tests can make older variables relevant.

To justify the count, follow the
[clear cuts](transmission.md#3-preparing-one-before-path).
Introduce a ground h implemented by a common inside answer,
rejecting if the inside requests alone have none. Give h
a hit on their descendants and a miss before and on inside
tests born from the before requests. Convert available locals
at a clear cut to unary older variables w, identity before,
using h in the unselected slots. A before miss can be replaced
by h. The common before entries make this possible, and
the [unary conversion](one.md#3-replace-old-locals-by-unary-tests)
preserves or improves every remaining inside answer.

Start at a clear cut, meaning that no extra tests from before
are present. Take one ordinary move. If extra tests on j
are present, split on a local or a binary global query while
they remain, removing unanimous projections. The
[covered obstruction](one.md#2-permitted-splits-and-the-erased-tuple)
applies since d is the common erasure. On d every query
chooses exactly its before branch. Every older local has
the same entry on these tests as before. So to send a
particular τ off the before path or discharge it, one must
use a new local from L(τ). This also proves that a move with
an empty L(τ) could not have been used on a solvable child.

On the continuing branch a queried projecting local is
now unanimous. Substitute its projection there at once.
Consequently at least m projecting slots have been removed.
There are at most `|D| − m` new unary variables left to be
introduced at the next clear cut. Section 1 ensures the
before rows stay together. The continuing branch keeps the
given solution, with the indicated substitutions. As in the
[descent proof](transmission.md#5-retain-at-most-r-parts),
each ordinary step goes to a proper child. First-order
splits do not enlarge the continuing solution.

If y takes just one callback with at most two functional
slots, either it has no extra test or one is on j and m ≥ 1.
Ground slots cannot project. At heads of order at most three
there are no fresh projecting slots. This proves the type
condition in the introduction. One can more generally allow
any number of arguments with at most one functional slot each.

## 3. The two probes

Write E for a part from one clear cut to the next. It
includes the ordinary step, any intervening splits with
their side terms, and the implementations of the new unary
variables. At the exit insert `C v₁ ... vₖ` with C a fresh
variable of type `Sᵏ → o` and vᵢ the implementations. The
future solution is abstracted over just the k new unary
variables. It may still use the older w and h. Take C
independent when analyzing E. At k = 0 it is ground.

Define the following **unary expressions** with fresh z.

```text
P₀(z) = E[C := λv₁ ... vₖ.z]
Pᵢ(z) = E[C := λv₁ ... vₖ.vᵢ z]      1 ≤ i ≤ k
```

Each uses only the entry context and z. In particular each
can use the older variables w. In evaluating a before request
supply d, `w = I` and `h = b` in the part.

**Before.** Each P is identity. By
[transmission, section 4](transmission.md#4-each-intervening-context-has-form-1-on-d)
the part sends **any** c passing `c I ... I = g I` to a
before hit. Indeed the extra tests on j have all been met
without reaching the exit, and the other arguments are fixed.
The common move suffices. Taking z to be `g I` in each probe
therefore succeeds. With z free over dark supplies only z or
b is possible. Thus z is returned. This reasoning about
probes does not require all the open normal form of E.

**Inside.** At an arbitrary fixed inside assignment to the
entry context, consider the replacement

```text
E[C := c]    ↦    P₀ (c P₁ ... Pₖ).                       (2)
```

If k ≤ 1, this preserves every hit. There is **no requirement**
on the inside behavior of E. This includes re-entry, older
variables given hits, and a mix of constant and projecting
branches.

At k = 0 this is substitution itself. At k = 1, normalize
the supplied c over b,p. It is `λv.vⁿ a` where a is b or p.
If n = 0 the two sides are `P₀ a`. Otherwise a unary
denotable value is identity or a constant, hence idempotent.
So c agrees inside with `λv.v a` on every denotable input.
The left side then gives `P₁ a`, also the value of `c P₁`.
If the left side hits, `P₀ p` must hit by monotonicity,
since `λv.p` dominates c. This proves (2). The proof
also works after erasing the part's own sources of p.

The comparison is against the **same** supplied c. For
example, the continuation might itself use a value
captured from earlier in the term. It need not be independent
of w on a row. We first fix those assignments and then compare.
Nothing in this step requires a projection to be below a
constant hit before.

## 4. Parts with no extra tests

Here k may be large. On a move with the before test alone,
use **constant h bodies** at all other arguments and pass
straight to the new variables in j. At j use exactly the
implementations from section 2. This meets the before test
and needs no other before work. On inside descendants h=p,
so replacing those other arguments by top preserves success.
The projected-slot replacements in j improve the old values
on every such row. Thus we can choose the factorization in
this form. The part itself now has no reference to any older
unary w. The future body can of course still refer to them.

On an inside input t erase all p in the part's supplies,
including h, but leave c alone. Call the resulting operation
F. For any inside argument c,

```text
F c hits    implies    c I ... I hits.                    (3)
```

Indeed F is a term over b. A value at ground type is safe
if it cannot hit. At arrows require a safe result on every
safe denotable input. Every term over b preserves safety
by induction on the term. At unary type the safe inputs
are I and the miss, both below I. If `c I ... I` missed,
c would be safe by monotonicity, proving (3). This is the
[deletion argument](spine.md#2-one-argument-instead-of-all-the-arguments).
It does not apply to a general part with w free.

Use the [marking construction](transmission.md#5-retain-at-most-r-parts)
on the resulting factorization. At each initial inside row
tag p's supplied by the parts and their h's by part, leaving
a use of an older variable untagged. Normalize before restoring
the tags. At most one part supplies the surviving tag on that
row. Mark all such parts, at most r in total. Erase the
sources in all unmarked parts. All hits survive. At each
unmarked part with no extra tests use (3), substituting
identity for its new unary variables. At the other unmarked
parts use (2). The first-order case k = 0 can always be
handled by a unary probe. A marked part can be left intact.

For the inside comparison go back up the path on **arbitrary
denotable** older unary assignments. At a contraction first
apply (2) or (3) to the old continuation, then use induction
at the new inputs. Use monotonicity at retained parts. This
covers copies of later calls made in an earlier operation.
In the implementations of the probes we can restore the
actual inside tuple t and h=p, again by monotonicity.
Before, every probe is identity on d and each deleted slot
is now identity. Every retained part still transmits a hit.
Thus all q before paths pass.

Only the marked parts and the common source need ordinary
higher heads on this path. If **every** part has k ≤ 1,
even with no extra tests, (2) works directly on live inputs
at all parts. Then just the source needs an ordinary head.

## 5. Implementing a probe without assuming a size bound

It is important that (2) need not give a short expression.
With each probe counted as a unary operation, substituting it
for a new unary letter adds no ordinary higher head. It takes
one ground argument and cannot bind a variable in it. The
probe can itself refer to earlier implementations. Expanding
these dependencies terminates because each probe uses only
the variables already in scope at its part's entry. Its
definition never contains the continuation c. Thus even if
a probe is used many times, its definition never contains the
designated source with its live before supplies.

In the search use [ordinary sparse steps](sparse.md) with a
budget of r+1 ordinary heads of order at least three while
before requests remain. Let the before requests continue
together using d at the global site, or stop together there
using their actual supplies and inside tests only. Retain the
actual t in ordinary inside moves, using the older assignments
unchanged. A move inside from a before row uses d and the
shifted locals. First-order binary global queries from
[the clear-cut argument](transmission.md#6-finite-algorithm-and-the-requested-bound)
are allowed. With no before request use the inside-only decision.

Here is the additional rule at a ground cut. The current
context includes all older and intervening binders. Guess a
subset of the current inside rows to discharge. With a new
ground parameter z, ask for **one** expression over that
context and b meeting these inside tests.

* On the shift of every before row, give z the pin p.
* On every inside row to discharge, give z the miss b.
* On every remaining inside row, give z the pin p.

All the tests ask for p. Use the
[projection-target decision](../../../research/observations.md#projection-targets-at-every-order)
based on Padovani's cellularization, on this fixed list.
A positive answer supplies an expression. Equivalently one
can enumerate typed expressions for a witness after the
positive decision. No new order-five before problem was used.

Apply this expression as a unary head and continue with
the undischarged rows and all before rows. It transmits
before, since on the dark shifts with z free its normal
form is b or z and b fails the test. On a row to discharge
the expression is constant p there, and on any remaining
inside row the pin suffices. The rule is sound by substitution.
Conversely at any use of a printed probe, its expanded expression
is a witness for exactly such a rule. Specialize it with z
free. Discharge its constant hits and pass its projections.
A miss is impossible on a required inside row. This works
also on inside tests later born from a before row. If a probe
is used inside the argument of a retained head, the sparse
steps for that head can first be chosen on its expanded
arguments. The rule for the probe must serve **all** tests
sent to the same written occurrence, as required.

Skip first-order steps with a unanimous projection by
descending to the selected child. Every other first-order
step reduces row count in each child. Higher steps reduce
the budget. This gives a finite search. For K′ ≥ 1 bounding
the number of tests per parent row on any one child of
the ordinary moves, at most

```text
(q+r) (K′)^(r+1)
```

rows are needed while the before requests remain or on
entry to the inside-only decision. This estimate excludes
the internal work of a projection query.

After a yes, print and expand the witness, restore actual
supplies, implement h and the initial unary variables, and
normalize. Use [the spare convention](rows.md#1-terms-and-levels)
for arbitrary open substitutions. For closed pure solutions
also check pure inhabitation and use a pure ground inhabitant
in place of the spare. For ground head depth H of the result
and K′′ ≥ 1 bounding the [original menus](tokens.md) per row
and child, return `(q+r) (K′′)^H`. The original completeness
proof supplies a derivation with this bound on rows, hence
on simultaneous local returns. Use zero on a no. As usual
with [nested input occurrences](rows.md#3-removing-nesting-from-the-input),
apply a negative decision only when all prepared alternatives
have been excluded.

## 6. A finite test with more remaining slots

Instead of (1), when there is an extra test, try every subset
of D that meets all L(τ). For each such subset take the
remaining k indices in D in their original order. If k ≤ 1
there is nothing to check. Otherwise apply the following
test on each initial erased inside input `t°`. This is
sufficient because the indices actually removed meet the
required sets. Use the **erased** part in section 4.

Fix y, its continuing argument j and these indices. Enumerate
the following inside operations F on c of type `Sᵏ → o`.

1. Supply y from `t°`. For arguments other than j try every
   denotable inside value at the indicated type.
2. Write the jth argument as a body with its own leading
   slots f free. Use arbitrary ground trees on these slots
   with leaves b,p (including ground slots among the
   possible heads). Allow also at most one special leaf
   `c v₁ ... vₖ`. For each remaining index, vᵢ calls the
   corresponding f with its input in the prescribed position
   and b elsewhere.
3. Compute the resulting F as a table on the finite denotable
   c. Require the following implication for **every** such c,
   using `P₀(z) = F (λv₁ ... vₖ.z)` and
   `Pᵢ(z) = F (λv₁ ... vₖ.vᵢ z)`.

```text
F c hits    implies    P₀ (c P₁ ... Pₖ) hits.             (4)
```

Step 2 is finite by closure. Keep the bit table on all
slot assignments and c, and a count zero or one of special
leaves. At a slot head add the children's counts and discard
counts above one. The finite truth tables give exactly
the values needed to apply y by [the inside substitution
property](rows.md#1-terms-and-levels). Thus this check
uses no estimate of expression size.

To see coverage, specialize an unmarked part at `t°`,
`h=b` and any older unary entries. Every intervening split
is on a first-order local or a binary query from the globals.
A query with its ground holes free reduces to a hole or b.
The older locals are identities or constants at b,p.
Normalize the side arguments and branches with their fresh
f still free. All remaining heads there are these f or b,p.
The one continuing hole survives at most once **in this
argument** before applying y. The implementations of the
new variables at the exit give precisely the special leaf
above. Other arguments have denotable inside values. This
proves the erased part is among the operations tested.
Condition (4) is exactly the comparison needed in section 4.

### Why the test on two remaining slots is real

Take `C = S → S → o`, `Y = S → C → o` and
`X : Y → C → S → o` of orders 3, 4 and 5 respectively.
For a part `E c = y w c` use an older variable w given I
before. On d and one dark inside input take

```text
y_d w c = c w I
y_t w c = c (λx. c I (K (w b))) (K b).
```

This d needs an extra test on the **other** argument w
when the before continuation is tested on both identities.
For example `c = λu v.g (λx.u (v x))` passes there,
but `y_d (K b) c` fails. No local split on that other
argument is forced to remove either new slot.

Inside give w the constant p and take `c = λu v.u (v b)`.
Then `E c` returns p through the second slot of the inner
call. The probes are `P₀ = P₁ = I` and `P₂ = K b`, so
(2) returns b. The example refutes (4) as an automatic
property. It gives **no** impossibility result for a
different replacement or for a computable bound.

## 7. Checks

Run `python3 -B probes.py` here. The [program](probes.py)
uses two distinct checks.

* With 0, 1 and 2 slots there are 2, 4 and 10 inside
  callbacks up to the positive observations. Their words can
  drop repeated letters after the first. The program checks
  **every monotone Boolean table** on these callbacks, even
  without demanding a defining term. All 3 and 5 tables for
  k = 0 and 1 pass (4). Of 27 tables for k = 2, 18 pass.
* At `(P → S → o) → o` with `P = o → o → o` the two dark
  applications from [the sparse examples](rows.py) each have
  20 passing before callback tables in seven groups by shift.
  A common sufficient move is checked for each group against
  the 25 failing tables. This calculation uses all positive
  shifted tests when needed. The proof above only needs
  **identical erased syntax** across rows, a stronger premise
  than agreement on a shift table.

The typed examples compare normalization and the three-value
interpretation. There are 300 inside cases at k = 1 including
a strict need for P₀, 12 before cases with common erasure
and a product at J. For the two-slot example there are 60
inside and four before cases. Both choices of endpoint in
the word 12 lose a hit at `w = K p` under (2).

These checks are bounded. They neither implement the whole
search nor verify the general proof in Lean. Two main
questions remain. Can a finite set of more flexible probes
cover a failure of (4)? Can one clear the cut when different
before requests have different erasures and only some of
these erasures are represented inside?
