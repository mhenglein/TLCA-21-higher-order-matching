# One empty output and one arbitrary power at order five

**Draft ordinary decision theorem for review.** Take one atom o and two
constants `a : o` and `c : o → o`. For two closed tuples F,G of the same
types, each entry of order at most four, and **any input integer n ≥ 0**,
decide whether one and the same term Z satisfies

```text
Z F = a           Z G = cⁿ a.
```

Use αβη equality, with o of order one and arrows of order
`ord(A → B) = max(1 + ord(A), ord(B))`. Fully apply Z on both sides,
so its order is at most five. In particular F,G can be single arguments
of order four. Terms can duplicate arguments, pass the output of a
previous call to another call, and use both constants. Any additional
atoms in a substitution can be sent to o and additional names closed
by constant functions returning a. This fixes the problem and
preserves both conversions. There is no restriction on the long
witness's shape.

This goes beyond the [one-constructor proof](literal.md) for
[issue 7](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/7).
That proof uses the fact that a literal c at the open root of a
solution can serve at most one row of a color. That fact is false
as soon as n is two. We keep the two fixed tuples and the zero on
the first side. We use **only the total number** of c's in the
second output. This is an exact test because there is one unary
letter and one leaf.

## 1. The idea

A ground term P with one extra ground input s is useful if after
supplying the globals it behaves as follows.

```text
F       s
G       cᵐ s
```

Here and below the input s is a fresh variable. Call m an available
increment if such a P exists. Increments add by composition. A
candidate that produces too few c's on G is enough if the deficit
is an available increment. Apply P to its entire output. On F this
changes nothing.

Two features make this useful.

1. An initial request can give many tests of one subterm, including
   tests of different arguments to copies of that subterm. If the
   shortfall on each test is available, so is their sum **with all
   the actual multiplicities**.
2. With just two tuples the same subterm has only two open normal
   trees when we supply the globals and leave its local variables
   free. Follow both trees together. When they reach the same local
   after m literal c's on G, stopping there at a fresh variable
   exhibits the increment m. It is safe to postpone that charge.

In the actual algorithm the only tests used to certify increments
are smaller questions in a **least** closure. In particular we do
not assume a procedure for deciding which increments exist.

## 2. States and answers

Use β-normal η-long terms and rename apart before all substitutions.
We seek the ground body M under the leading lambdas of Z. Call those
parameters globals. The applications of a global have argument
types of order at most three. Their argument bodies bind only locals
of types `oʳ → o`, including ground locals at r = 0. This statement
continues to hold in all descendants. Use a spare b of type o during
search. After exact success it can be replaced by a.

The rows in a state use a common context of old locals. Each row
specifies a color, F or G, giving the corresponding **original**
tuple of globals. It gives one entry at each old local and asks for
an output. Besides a,c,b use the following private symbols per row,
never available to M or to the globals.

* A ground leaf z.
* At most n unary symbols h₁,...,hₙ. Rename these consistently
  within a row, including both entries and output.

An output is a multiset of unary letters from c and the h's,
and one leaf a or z. Its length counts just the unary letters.
On F require length zero. On G allow length up to n. An entry is
one of these operations of arity r.

```text
K b       K z        πⱼ        hᵢ ∘ πⱼ
```

Here K ignores all inputs, and `1 ≤ j ≤ r`. An entry may mention
a private name only if that name occurs in its output. Private
symbols can repeat. We may use the finite bounds of one literal
a per color and n literal c's on G across the rows. Only actual
literals are counted in these bounds. For example two rows may
each ask for `h₁ h₁ z` at n = 2. The occurrences of h in one
row are unrelated to those in another.

Normalize a test with its own symbols kept rigid. The result is
a word ending at one leaf since all these symbols are unary or
ground. A row holds **exactly in counts** if its leaf and every
multiplicity agree. For a set D of certified increments closed under
addition up to n and containing zero, allow a **relaxed** answer
as follows.

* F must hold exactly in counts.
* G must have the same leaf and the exact private multiplicities.
  Its literal c count may be smaller by an element of D.

We never allow b as the resulting leaf in either case. The initial
two rows have no locals, no private names and the two displayed
targets. Therefore a relaxed solution to them gives an exact
solution by the operation in section 1. At n = 0 the input also
has the immediate solution constantly a.

Replacing a set of entries tested at `K b` by arbitrary entries
preserves a b-free answer. To see this, normalize with fresh
variables at these entries before supplying `K b`. An outermost
surviving use would yield b at the end of the word. No such use
can remain. Conversely a private name absent from an output can
be erased to a miss at every entry mentioning it. For a unary
name, replace it by `λ_.b`. Both arguments also apply under the
fresh binders below.

## 3. Ordinary rules on at most two rows

Use the actual head of a proposed long answer for completeness.
All rows must admit that head. At a require a. At c consume one c
and require the remainder in its argument. At a local a miss fails
and `K z` requires z. A projection sends the row to its argument j,
consuming one occurrence of its unary mark first if present.
Erase entries mentioning absent private names after consumption.
A spare cannot pass a nonempty list. A child with no obligations
can use b. These rules are complete for exact counts and sound
on relaxed subgoals. In particular they need not recognize every
pre-existing relaxed solution.

To compile a global head y normalize the supply for this row to
`λd₁ ... dₗ.E`. The proposed arguments, after the row's substitutions,
will be denoted by Dᵢ. Each is a lambda over first-order or ground
slots. The compiler never needs the actual Dᵢ.

Walk the **written** ground syntax of E. A recursive request W has
a multiset as above and a leaf from a,z or an enclosing ground
binder w. These binders are all ground by the order bound. At
a leaf check the request directly, and at c subtract one c.
The remaining case is a formal call

```text
dᵢ V₁ ... Vᵣ            Vⱼ = λu⃗. Bⱼ .
```

Allow an empty argument list and empty binder blocks. Make the
following finite choices.

1. At each slot choose a miss, a projection on the slot's own
   binders, a projection wrapped in a **new** unary kⱼ, or a
   constant returning a **new** ground vⱼ. These new names are
   distinct and fresh.
2. Ask for the result L of Dᵢ on these symbolic inputs. Its
   unary letters may be c, the parent's private unary names
   and the new k's. Its leaf may be a, the parent's z if present,
   or a new v. Every new name chosen must occur in L. In
   particular at most one v is chosen.
3. For each k in L choose a **nonempty multiset** of the
   parent's unary letters to restore in its place. For the v
   if present choose a word in counts over the parent's
   letters, with leaf a,z or an enclosing w. Restoration of
   L must give W in counts, using the **same** restoration at
   every copy of k. Thus L is no longer than W, and there are
   at most n distinct surviving unary private names.
4. Emit a row for the body of argument i. Keep the old entries,
   append the symbolic slots, request L, erase entries with
   absent private names and perform the private renaming. The
   color stays fixed.
5. Walk the Bⱼ once each except at a miss. Require the projected
   binder, with the chosen multiset in front for a wrapped
   projection. At a constant use the restoration of v, which
   cannot mention that slot's own binders. These recursive
   requests use the original parent assignments. Open the
   slot's own binders fresh in each walk.

Use the union of emitted rows for each child across all calls
and all parents. A child is one shared expression.

### Proof of the compiler

For **completeness on exact counts**, fix the actual Dᵢ.
Normalize Vⱼ under its lambdas after inserting the D's, keeping
all enclosing binders free. A word ending at an own binder is
a projection with a prefix. For a nonempty prefix use kⱼ to
represent the entire prefix. Otherwise use the plain projection.
A word ending elsewhere is a constant represented by vⱼ.
Temporarily include words ending at b.

Now normalize Dᵢ on the symbolic slots. All surviving k's
contribute a nonempty prefix per use, with no erasure of what
follows. A surviving v supplies the final suffix. Restoring the
actual words by capture-free substitution gives the requested
counts. Thus no b survives, all lengths are bounded as required
and unused new names can be erased. The extra erased old entries
are also harmless since their private names were absent from L.
Plain projections may be kept even if unused. The chosen slot
requests are true with the same D's. Induction on written
subtrees finishes the argument.

For **soundness on relaxed answers**, use the reverse induction.
Undo the fresh renamings and restore missed entries and slots.
The child gives L with the correct leaf and private multiplicities,
possibly with fewer literal c's. In a used slot the recursive
walk forces its word on free ground variables, so it forces that
same value under abstraction, up to order of letters and the
allowed c deficit. Substituting in the symbolic equation gives
the requested leaf and private counts. The deficit is

```text
deficit on L
 + sum over k of (number of k's in L) · (deficit on its slot)
 + deficit on the v slot if present.
```

A plain projection has no deficit. A restored prefix can even
become empty after paying less. It still transmits the same
argument. The displayed sum lies between zero and the literal
budget of W and is in D by addition. This proves soundness,
also when an argument of Dᵢ is used repeatedly. There is no
comparison of words containing different rigid unary letters
in the input signature. Private letters serve only to count
subsequent substitutions by the same unary c.

The total literal count in L and the slot requests does not
exceed that in W, because every requested restoration is used
at least once. A written c also consumes one unit. Thus the
bounds on the literal counts persist across all rows. Let K
be the maximum of one and the number of occurrences of any
one formal in any of the long global supplies in either tuple.
A parent gives at most K rows to any one child, since a slot
body is walked only once. This bound is independent of how
often the argument uses a slot.

## 4. What to do on a larger state

Use five kinds of auxiliary two-row questions, called probes here,
at each m between zero and n. Use the same globals and zero, one
or two fresh **ground inputs** s,t. This is the entire list of
desired open answers.

| Kind | F | G |
|---|---|---|
| Increment | s | `cᵐ s` |
| Two choices | s | `cᵐ t` |
| Right input only | a | `cᵐ t` |
| Left input only | s | `cᵐ a` |
| Neither input | a | `cᵐ a` |

These are ordinary states. In a row with one desired ground
input, give it z and require that leaf. Give every other input
a miss. An a leaf needs no input. A successful term must give
the indicated open answers with just the permitted deficit on G.
Indeed the only possible endpoints with the inputs free are the
inputs themselves, a or b. A miss on any unused input prevents
that input being selected. In particular the probe can actually
be applied to arbitrary new ground terms, even ones using locals.

When a probe wins with a deficit d in D, compose the corresponding
increment d around its answer. This gives the **exact** probe.
Add m to D if the probe is of the first kind, taking additive
closure up to n. This step uses only previously certified increments.

On a larger state try the first-order language over a,c,b, the
locals and the currently obtained exact probes as ground operations.
Accept if a tree gives the relaxed counts of all rows. We can
also use this rule at smaller states. This is a finite test:
saturate answer vectors under the operations. For each row keep
the leaf and unary multiset through length n, merging b and all
overflows into failure. The quotient is exact since a prefix
does not repair a failure, a projection selects one child and
a constant ignores its children. The probe operations have
precisely the actions in the table. Substitution prints actual
terms. If just one color occurs, its specialized open normal
tree already uses only a,c,b and locals, so this calculation
with no probes is complete for such a state.

The next lemma is why this first-order test suffices on
**every state with more than two rows**. Availability throughout
the lemma means that a probe can be asked as a new two-row
question with a witness no larger than the one we started from.
Section 6 explains how to avoid any circular use.

## 5. Comparing two open trees

Suppose M meets all rows exactly in counts. Supply just the
globals to M, leaving the locals free. Let U and V be the
respective long normal trees on F and G. They are first-order
trees over the actual locals and a,c,b. They may be much larger
than M. They need never be computed in the decision.

Build a joint tree for the rows by descending these two trees.
At a branch keep the rows still following it and a record σ of
earlier local choices. A choice at x records its projection
index j, ignoring any unary wrapper. Rows still present at this
branch agree on j at every such x. We will print the wrappers
needed by the G rows by using the **actual old locals** at the
correct branches. F rows never have wrappers.

While both colors remain, also carry m, the total number of
**literal** c's passed in V from its root to this point, initially
zero. Do not yet print any of them. On U there can be none,
since at least one remaining F row succeeds with length zero.

### Reach a new head on each side

* In U pass straight through any head x already in σ, taking
  its recorded child. There is nothing to print for it.
* In V pass through literal c's, increasing m. At a head x
  already in σ, print x with continuation at the recorded
  child and fillers b elsewhere. Descend to that child in V.
  This emits exactly the required wrapper, if any, on each
  remaining G row. On F it just selects the continuation.
* Repeat until the two current heads are a or locals not in σ.
  A b head is impossible since the remaining rows succeed.

This procedure allows different numbers and orders of repeated
uses of the same locals in U and V. It accounts separately
for every wrapper in V. Moving a delayed c past such a wrapper
preserves all the counts, which is precisely what section 3 needs.
Also m ≤ n since there is a G row here.

### Obtain a probe

At this point the two heads give a probe from section 4. For
two distinct locals use two choices. For the same local use
an increment. A head a on either side requires no input there.

To exhibit its witness, take the **original M**, replace every
local in σ by its plain projection, the current local heads by
constant functions returning the corresponding fresh ground
inputs, and all other locals by misses. A shared head uses one
input. This gives exactly the indicated probe, since supplying
the globals commutes with these replacements. In particular
V starts with all m literal c's along this projection path and
stops at the current head. No unary wrapper is inserted in the
probe itself. Each replacement in the original long M merely
selects an existing argument body or replaces a ground spine by
a ground leaf. The number of ground heads does not increase.
This is the reason for passing over repeated occurrences before
asking the probe.

### Finish or continue

If the probe is **not** an increment, use the exact probe at
this point. At each input insert the entire corresponding
current residual tree, starting at its local head. A side
ending at a needs no insertion. No local in these residual
trees has been permanently changed. Thus on the respective
colors all remaining outputs are obtained, including the
delayed prefix on G. Stop this branch.

Otherwise the heads are the same new local x. The probe
certifies that m is an available increment. Print x.

* A row with a constant z here stops. It was supposed to stop
  at just this point in its own tree. A G row now lacks the
  m delayed literal c's, an allowed deficit. A miss at x is
  impossible.
* Group projection rows by their indices, charging each actual
  unary wrapper once via this x. In child j add `x ↦ j` to σ
  and continue from the two j-th subtrees. Keep m **unchanged**.
* If only one color remains in that child, insert its own
  residual tree, with all its old locals as written. If it
  is G the shortfall is exactly the current m, just certified.
  If it is F there is no shortfall. At an unused child insert b.

These steps descend finite trees. At a joint step the two
residual trees for a branch remain exactly those reached by
its recorded projections. No cost was charged twice: a
surviving G row carries its entire delayed prefix until it
either receives it once at a non-increment probe or leaves
with that whole amount certified. This proves the first-order
test complete with the indicated two-row premises.

A simple attempt to test a local first would fail on
`U = x a`, `V = c (x a)` with x constantly z on G. It
would produce z where `c z` is needed. Here the increment
probe pays the missing c at the final output instead.

## 6. Termination and correctness

Keep states on at most **2K rows** including the probes. Identify
equal rows and columns of equal arity with identical entries on
all rows. For the latter, renaming an answer to use the retained
variable preserves every row and does not increase its size.
The converse just ignores the lost names. Fix a canonical order
or keep all orders up to renaming. There are at most
`(2 + r(n+1))ᵐ` different columns at arity r with m rows.
Include arity zero for probes and the finitely many local arities
from the types. Thus this space is finite.

Start with no wins or exact probes and D containing only zero.
Repeat all the following additions until nothing changes.

1. Add any state passing the first-order test with the current
   probes and D. The empty state always passes.
2. On at most two rows add any state with an ordinary move
   whose children all won. Each child has at most 2K rows.
3. Use newly won questions in the probe table to obtain the
   exact operations and enlarge D as in section 4.

There are finitely many facts and each operation is effective.
For soundness record an actual term when a fact is first added.
The ordinary compiler is sound for relaxed premises. The vector
test prints a first-order derivation using already obtained
operations. Correcting a probe's deficit uses older increments.
Composition realizes the finite additive closure. Hence every
winning state really has a relaxed answer with certified deficits.

For completeness with **exact-count** premises induct
lexicographically on

```text
(number of ground heads of a common long answer, number of rows).
```

Count one head for each fully applied occurrence in the ground
body and its argument bodies. At an
ordinary move on at most two rows use the actual answer head.
All required bodies are smaller and admit the exact tests of
section 3. An empty list is automatic. A one-color state uses
the first-order test directly. On more than two rows of both
colors use section 5. Each needed probe has an exact answer of
no greater size on just two rows. By induction the probe wins.
The deficit correction makes it available exactly, so the
first-order test eventually succeeds. This proves membership in
the least closure without assuming any bound on the size of M
or on the sizes of its two specialized trees.

At the starting pair, add the certified deficit around the
answer, abstract the globals, and replace b by a. This is a
single well-typed substitution meeting the two stated targets
modulo αβη. Conversely every such substitution leads to an
exact-count solution and hence acceptance. For **intermediate**
lists the theorem is an implication in each direction with
different premises: exact solvability implies a win, and a win
implies solvability up to certified deficits. No equality of
these two notions on arbitrary lists is used.

## 7. A cut where exact probes alone are too weak

This shows a real use of the relaxed rule. Put `S = o → o` and
`D = S → o`. Supply the following two globals y and t, of orders
four and three. Hence `λy t.M` at ground body M has order five.

| Global | F | G |
|---|---|---|
| `y : D → o` | `λd.d I` | `λd.d (K (d I))` |
| `t : S → o` | `λf.f a` | `λf.c² (f (c a))` |

I is identity. Use `M = y (λx.t (λu.x u))`. On F it returns a.
On G the inner invocation on I gives `c³ a` and the outer
invocation adds two. A menu for the one argument of y in this
example contains just the following three rows for its body.

| Color | x | Request |
|---|---|---|
| F | I | a |
| G | K z | `c² z` |
| G | I | `c³ a` |

The open trees for that body are `x a` and `c² (x (c a))`.
At x the increment 2 is available by `t (λ_.s)`. The neither-input
probe of cost 3 is `t I`. The first-order term `x (t I)`, using t I
as this nullary operation, leaves a deficit of 2 on just the middle
row. Thus the new body gives `c³ a` on the whole G application of y.
Wrapping the whole answer by the increment 2 restores `c⁵ a`.

**No exact answer to this cut exists using just the locals,
constants and exact operations from the probe table**, even
if all realizable probes are offered. Here is a proof covering
arbitrary solutions of the probes themselves.

Work over a,c,b and arbitrarily many additional ground names.
Relate two ground words if they have the same leaf and, whenever
the F word has length zero, the G length is not one and must be
even for a leaf other than a. At arrows require related results
on every related pair of arguments given by terms closed over
this signature. Application and abstraction preserve the relation
under related assignments by induction on terms. Identical ground
names and the pair c,c preserve it.

* For the t pair take related f,f′. The arguments a,a are related.
  Changing the input of f′ from a to c a preserves the leaf and
  preserves the **whole** result if that leaf is different from a.
  Indeed with the input open the output is a prefix on that input
  or on a fixed leaf. The outer two c's then give all the required
  conditions.
* For the y pair take related d,d′. The outputs on I,I are related.
  Normalize d′ on a free unary variable s. Its result is a word in
  c,s on a leaf. If s is absent, the G call changes nothing.
  Otherwise let j be the length of the c prefix before the first s.
  The G call gives `cʲ (d′ I)`. Test d,d′ at the related constants
  returning a fresh ground name q different from a. Since the G
  output ends in q, the F output does too. Thus the open word for
  d also reaches s. If `d I` has length zero, this open word has
  no c. Its test on `K q` then has length zero, so j is even.
  Adding j to the previously related G length preserves all the
  conditions.

Consequently no probe can switch its endpoint, no increment can
be odd, and no neither-input probe can cost one. Any candidate
first-order tree for the cut must reach x on G to return the
private z. Before that first x it can only use increments, since
a literal c would fail F, and a constant would preclude z. On
the middle row these increments must total two. With x identity
the remainder must therefore give a on F and c a on G. Further
x's are identities there, and that pair violates the relation.
This proves the stated failure. It concerns exact synthesis at
this cut by the specified first-order operations. The original
higher-order expression passes, and the smaller relaxed
first-order problem also passes.

For a different use of multiplicity, take a slot at a formal
call with value `λu.c² u`. Suppose the callback uses the slot
twice around a. Its symbolic answer is `h₁ h₁ a`. In the slot
body the request is `c² u`. If a reconstruction supplies just u
there using an available deficit of 2, the whole shortfall is
**four**, since the same slot is used twice. The addition in
section 3 counts both uses.

## 8. Small implementation and scope

Run [powers.py](powers.py) with Python 3.9.6 and no packages.

```sh
python3 -B experiments/closed_children_overnight/j_five/powers.py
```

[The reference search](_powers.py) uses the typed term constructors
and [long normalizer](../check.py) from the earlier examples.
`solve(F,G,n)` takes two tuples of closed terms over a,c. It builds
ordinary clauses reachable from the five probe families through n,
takes least closure and prints an actual term on success. It
specializes that term to both original tuples and checks the two
normal forms after replacing the spare by a. It keeps column order,
removing duplicates. The finitely many orders still give a finite
calculation.

The first-order subroutine searches from the output, subtracting
the selected prefixes in counts and branching on the remaining
demands. It allows a certified shortfall at a leaf. Requiring a
smaller list or fewer remaining letters in each nonempty child
is exact here. A child with the identical list could only have
received all rows without emitting anything and could itself
replace the whole head. A one-color state uses this subroutine
directly. A safety cap on the ordinary search (12,000 by default),
recursion errors and normalization limits give errors, never
negative decisions. These implementation limits are absent from
the mathematical stopping proof.

* **11,126 typed menu comparisons.** Use the four
  [earlier families](literal.py), two more calls with copied or
  longer prefixes and a check with two distinct old unary marks.
  There were 306 exact positives, 15 using a repeated private mark
  on an emitted test. In the first six families also check the
  implication from subgoals with deficits 0,2,4 to the same
  allowance at the parent. The expected outputs come from
  direct normalization.
* **195 mixed cuts.** Form pairs from four left and five right
  first-order trees with one binary and two unary locals. Obtain
  probes separately by actual applications to projections and
  constant holes. The test uses 19 specified index choices per
  pair before filtering duplicates within a list, short lists and
  excess literal counts. Check every resulting first-order answer
  by normalization, including 185 nonzero deficits and 96 rows
  with repeated marks. All five probe kinds occur.
* **47 complete starting tests, 19 positive.** For section 7 use
  n = 0,...,5. All except one are positive: zero is immediate,
  2 and 3 are shown above, and 4 and 5 follow by adding 2.
  One is impossible by the relation in section 7. The n = 5
  calculation has 7,299 states and 8,503 ordinary moves. It
  certifies exactly 0,2,4 as increments through five. Also
  test the failure on the three-row cut with the larger set
  of operations allowed by that relation and no deferral.
  For another seven tests take `F d = d I` and `G d = c² (d I)`.
  Only even n work, by iterating the increment 2 and by
  interpreting c as the swap on two elements, where F = G.
  Use the [25 one-letter pairs](literal.md#5-worked-cases-and-checks)
  and nine tests at n = 2,3,4 from those same examples.
  In the latter tests `E₂` against its charged version gives
  increment 1 by replacing the final a in the stated direct
  witness with a hole. `E₂` against `E₀` and `E₁` against
  `E₂` fail by the same monotone two-point model for every
  positive n. Across the runs lists reach four rows.

These are bounded checks of an ordinary argument. No Lean proof
or independent review is claimed. The earlier [literal](literal.md)
proof for n = 1 remains separate. Compare the
[order-seven two-row reduction](../../../research/fixed_target/interpolation.md)
and [Takeshi Tsukada's multi-row result](https://hexagonmath.org/pdf/2612.02069v1).
The proof here relies on having two fixed tuples, one unary
letter and no unary cost on F. Multiple occurrences of Z
in the input expressions can produce more than two tuples.
The [identity-child problem](argument.md) has a binder under
its observer, so paying for an extra copy at the outside does
not have the meaning used here.

[A separate argument](positive.md) handles minimal pairs of
**two positive** powers, including the exact pair `c a, c² a`.
General prescribed pairs need further work. A common prefix
may then cost something on both colors.
An enclosing argument can copy the two contributions different
numbers of times. Closure under adding pairs does not account
for that operation.
