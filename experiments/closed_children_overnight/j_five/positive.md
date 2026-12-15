# Two positive powers at order five

**Draft ordinary theorem for review.** Work over one atom o,
`a : o` and `c : o → o` modulo αβη. Given closed tuples F and G
over this signature with matching entry types of order at most
four, and two positive integers P,Q, consider the following set.

```text
1 ≤ i ≤ P,   1 ≤ j ≤ Q,   i ≠ j
Z F = cⁱ a,   Z G = cʲ a    for the same Z.
```

Compute **all minimal pairs** (i,j) in this set, with witnesses.
[A further argument](unbounded.md) computes sufficient limits
P,Q to find all minimal positive unequal pairs without an
external bound.
Here (u,v) ≤ (i,j) means both u ≤ i and v ≤ j. A minimal
pair has no other attainable *positive unequal* pair below it.
The computation also decides emptiness. Some consequences are

* With P = 1 and Q = 2 it decides the **exact** pair `c a, c² a`.
* With P = 1 it finds the least j from 2 through Q that works,
  if there is one.
* For a prescribed positive unequal pair it gives a negative
  answer if there is no attainable positive unequal pair below
  or equal to it. If the pair itself is minimal it gives a
  witness. A strictly smaller pair alone leaves the question
  about the prescribed pair open. A separate
  [guard argument](three.md) decides the fixed pair (1,3)
  under a restriction on pure input types.

As in the [one empty output theorem](powers.md), o has order
one and `ord(A → B) = max(1 + ord(A), ord(B))`. Z has order
at most five and may take just one argument of order four.
There is no shape restriction on substitutions. We can collapse
additional atoms to o and replace extra names in a solution by
constant functions returning a. We allow repeated calls in Z,
including calls inside arguments to the same parameter.

The question for [issue 7](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/7)
has an empty first output and is covered separately. Here the
two positive outputs create a problem that does not occur
there. After we fix one local to select argument h, we can
meet the same local again. A printed copy might add a letter
on **both** sides, although the two evaluations may require
different numbers of copies. The idea is to use this disagreement
to build a smaller distinguishing term for the **original**
inputs. A local list can fail the search even when it has an
exact solution.

## 1. Rules

Fix a candidate (i,j) and write `B_F = i, B_G = j`. Use the
rows and menu compiler of [sections 2–3](powers.md#2-states-and-answers),
with these bounds on the corresponding colors. We recall the
parts used in the proof.

* A ground answer M is under the leading parameters of Z
  (globals). Its old locals have types `oʳ → o`. The arity r
  may be zero. A global takes arguments of order at most
  three. Only such locals are bound in their bodies.
* A row has color t in {F,G} and supplies those globals. For
  each local it supplies a miss `K b`, a constant hit `K z`,
  a projection `πₕ` or a wrapped projection `u ∘ πₕ`. The
  private unary names u and ground name z belong to this row
  only. The spare b may be used in M, but a surviving b fails.
* The request is a multiset of c and private unary names
  followed by a leaf a or z. Its length, counting just the
  unary names with multiplicity, is at most `B_t`. An entry
  mentioning a private name absent from the request is replaced
  by a miss. Normalize separately on each row with the private
  names kept rigid. A word passes exactly if all counts and
  the leaf agree.
* At a global y, walk the long syntax of the supplied term.
  At each written call of its formal argument d, emit a row
  for the corresponding argument body of y. Represent a used
  nonempty prefix on a projection by a fresh unary name k
  and a used constant slot by a fresh ground name v. The row
  asks for a symbolic output L. Guess one nonempty restoration
  for each k and one suffix for v if present. Restoring L,
  counting **every** occurrence of k, must give the request W
  of this walk. Check each chosen slot body once recursively,
  keeping its own ground binders free. Plain projections have
  empty prefix. Unused slots can be missed. This is exactly
  the finite menu rule in the linked proof, applied separately
  with the two positive limits. All subrequests have at most
  the length of W. Their total literal c count is at most its
  literal count. In particular the rule is complete on exact
  requests, using the actual long argument bodies.

Use the [one-sided computation](powers.md#4-what-to-do-on-a-larger-state)
in **both** orientations first. It supplies all exact operations
on zero, one or two fresh ground inputs with the following two
open answers, through limits i,j.

```text
F       cᵐ s
G       cⁿ t
```

Here m or n must be zero. Each of s,t can be a or an input,
and they may be the same. Renaming the inputs gives all cases
from that computation. In particular we obtain two sets D_F,
D_G of unilateral increments. An increment of d on t acts as
`cᵈ` on a ground hole there and as identity on the other color.
These sets contain zero and are closed under addition through
their limits.

A **relaxed** solution must realize the private counts exactly.
It can fall short of the literal c count by an element of D_t.
It must give the requested leaf, with one exception.

> For a row of color t asking for `c^(B_t) z`, a is also allowed
> as the final leaf. The superscript means the entire limit
> `B_t`, counted as literal c's. There is no private unary
> name in this request.

At the two original rows the required leaves are both a.
Apply a unilateral increment on each color to restore its
actual shortfall. They do not affect each other. Replace b
by a and abstract the globals. This gives an exact answer.

Use the least collection of winning lists closed under these rules.

1. Use first-order heads a,c, old locals and the exact
   operations above on any list. Subtract their emitted counts
   and send each row to the selected argument. Check a stopping
   leaf with the allowed literal deficit. Erase entries mentioning
   absent private names. Empty branches can use b.
2. At any eligible row we may change the leaf from z to a by
   the exception above, erasing its z entries. A solution for
   the changed list suffices for the old one.
3. On at most two rows also allow any global head via the menu
   compiler. In the initial pair there are no locals.

Single-color lists can instead be checked for an exact first-order
answer over a,c,b and the locals. When a solution exists exactly,
normalizing after supplying its globals gives such a tree. We
explain its use on subbranches below.

## 2. Why the leaf exception is sound

First-order steps and erasing unused names are sound just as for
[one empty output](powers.md#3-ordinary-rules-on-at-most-two-rows).
In particular a solution that uses a instead of z need never
read a hit returning z. It remains successful when that missing
entry is restored. If a child has the full literal demand, adding
a positive cost above it would exceed the limit.

Check the global rule by induction on its written syntax. At
every recursive request also allow a in place of a ground
binder or other requested leaf when its literal demand alone
is `B_t`. If all leaves are as prescribed, the shortfall is
the shortfall on L plus each restored prefix's shortfall times
its number of occurrences, plus the shortfall on the final
suffix if present. This sum lies in D_t, with no change to
any private multiplicity.

Suppose a leaf was changed to a. At an enclosing call the
part with the change is one of the following.

* **L itself.** All `B_t` letters are literal there. No new
  unary name can also occur. A suffix for v, if prescribed,
  has length zero. Losing it leaves exactly the allowed answer.
* **A suffix.** It already uses the whole limit. L ends in v
  and has no other cost. The change propagates to W.
* **A wrapped projection.** Its restoration asked for all
  `B_t` literals and a bound argument. Since `B_t > 0`, that
  wrapper occurs exactly once in L. All other costs are zero.
  The restored slot can ignore its argument and end at a.
  This drops a suffix of length zero and gives the allowed
  answer to W.

Plain projections have zero demand and cannot take the exception.
In each case W has the full literal demand, no private unary
names, and just the permitted shortfall. This proves soundness
under abstraction and substitution, even if the leaf being
dropped would have led into a further call. A relaxation based
only on the *local* length of a shorter row would lack this
argument.

## 3. Termination and the minimality argument

Let K be the maximum of one and the number of written occurrences
of any single formal in any global supply. One parent sends at
most K requests to any one child. A written slot is walked once,
even when its prefix is copied. Only lists of at most 2K rows
are needed. After a global move identify columns of equal arity
with identical entries. Replacing one local by the retained local
preserves the rows and does not increase the number of global
occurrences or ground heads. Up to renaming of the private
symbols, there are finitely many columns and finitely many
possible rows. First-order moves add no columns. Thus least
closure is effective and terminates.

For completeness fix an **attainable minimal** pair (i,j).
Among its solutions choose a long one with fewest occurrences
of globals. Let that number be N. Work with all candidate
pairs for the same F,G in the specified rectangle. We have
the following exclusion.

> No body with fewer than N occurrences of globals, and
> no free old locals, can have two different positive outputs
> bounded by i and j respectively.

Indeed a different such pair would contradict minimality,
and the same pair would contradict the choice of N. We can
replace any b in such a body by a. The exclusion counts global
occurrences only. In particular replacing a ground local by
`c a` is allowed even though it may add ground heads.

Use the actual head on the initial pair and on subsequent
exact lists of at most two rows. At a global head all the
argument bodies have strictly fewer global occurrences than
their parent. The first-order ordinary heads have smaller
argument bodies in ground heads. Consequently **each** larger
list has an exact answer M with fewer than N global occurrences
when it is first generated in this argument. The next two
sections show how to solve it in the closure. No recursion on
a larger list through another global head is needed. This
is an induction on the ground heads of the ordinary answers
until a list is treated by the first-order construction.


## 4. Counting repeated locals in two open trees

Supply the globals of M only. Normalize to get two first-order
trees U and V on the old locals, with a,c,b. Compare them
along a common branch, keeping the rows that have followed it.
While both colors remain, keep a record σ of all previously
queried locals and their chosen projection indices. A row
still present gives the recorded projection at every such x,
possibly with a wrapper. In this argument always inspect the
**original** entries of this list, including a wrapper already
charged.

From the current positions pass all literal c's and uses of
locals in σ, following their recorded indices, until each
next head is a or a local outside σ. No b can be reached
since there is a successful row on each side. Denote the
cumulative literal counts from the roots by m,n. For x in σ
let r,s be the total visits to x on the two paths so far,
including its first visit. Both are at least one.

The following tests are on the **original M**. Replacing
the variables in σ by the recorded plain projections and
all remaining locals by functions constantly a gives
`cᵐ a,cⁿ a`. Indeed the substitutions commute with supplying
the globals and cut the open trees at the next new heads.
They are made in long form without capture. Replacing any
such function by a function constantly `c a` or a recorded
projection by `c ∘ πₕ` still introduces no global. Normalizing
these replacements merely chooses an argument body, inserts c,
or ends the branch. They cannot duplicate a global occurrence.
Thus the exclusion in section 3 applies.

Call a side active for x here if at least one of its remaining
rows had a wrapped projection at x. If **both** are active,
then

```text
m + r ≤ i,     n + s ≤ j.
```

In particular `m + 1, n + 1` are within the limits. Enclosing
the plain-projection test in c shows that m = n. Now charge
one c in the recorded projection at x, leaving the others
plain. The result has counts `m + r, n + s`, so r = s.

Print the extra visits to each recorded x since the last
comparison. Use its chosen arm with b in the other arms.

* With both sides active the extra counts agree. Both were
  already active earlier on this path, so the previous totals
  agreed too. The initial shared visit was printed once.
* With only one side active use its number of extra visits.
  On the other side all remaining rows select the arm for free.
* If neither side is active the visits can be omitted.

Use any order for these extra visits. Each surviving row pays
exactly its wrappers. A previously erased wrapper cannot need
a further charge on a surviving exact row. Literal c's are
handled separately. Only counts are relevant, since the actual
signature has just one unary letter.

## 5. Passing a new head

There are two phases on a mixed branch. Start with no printed
literal c's. During the first phase at least one of m,n is
zero. Once both are positive we stay in the second phase.
The counts never decrease.

### One side has no literal yet

Take the test with the projections σ. At the new local heads
use functions returning ground holes in place of a. Give
different heads different holes. A shared head gets one hole
and a head a stays a. Other unused locals can miss. This
exhibits one of the exact one-sided operations from section 1.

For distinct heads use this operation now. In each hole put
the entire corresponding residual tree starting at the new
head. Thus the operation pays the pending literal counts once.
A side ending at a needs no hole. With two heads a the nullary
operation itself suffices.

At the same new local x the test gives a unilateral increment
(or the identity). Print x once **without** the pending literal
counts. No remaining row misses at x. Each row giving a constant
hit stops there. It is short just the pending literal count for
its side, which is certified. Charge projections with their
actual wrappers and send them to their arms. In each surviving
mixed arm add the chosen index at x to σ. Keep the cumulative
counts, without resetting them. If only one color survives,
the exact residual tree there with that side's delayed literal
prefix gives an exact first-order solution. Empty arms use b.

### Both sides have a positive literal count

Now `m = n = k`, since otherwise the plain-projection test
would contradict the exclusion. At the first such comparison
print k copies of c. Thereafter print just the increase in k.
This pays the entire pending literal cost, including anything
delayed from the first phase.

At the same new local print it once, as before. A stopping hit
now has no deficit. Continue by arms with the updated σ or use
a single-color residual as appropriate. At two heads a print a.

Consider **different** new heads. If a side has a local x here
and its bound exceeds k, give just x the constant result `c a`
in the plain-projection test. This gives counts k+1 there and
k on the other side, a contradiction. Hence any side with
a local has used its full bound k. In particular two distinct
locals are impossible since i and j are unequal. The other
head is a.

End this branch at a. On the side with a local, every row
here needed k literal c's and had no room for a private unary
name, past or future. Its original leaf was a or z. For each
such row with z use **the full-demand leaf change at the start
of this large list**, before any first-order charges. It
cannot have followed a constant hit earlier since it reached
this branch. Thus erasing its z entries affects none of the
earlier steps. There is no need to realize the remaining tree
under the new local. The opposite side already ends in a.

These leaf choices can be made in advance from the construction.
Rows that have the same entries and request on the same color
follow the same path. Identifying duplicates loses no obligation.
After the changes, all the indicated operations are permitted
first-order moves. The construction descends finite open
trees, adding a new local to σ at each continuing comparison.
It therefore supplies a finite derivation.

In particular we did **not** assert that after fixing σ the
term `M[σ]` solves the remaining requests. It would erase
future as well as past uses of those locals. Even a prefix
positive on both sides need not be the last place where a
wrapper is charged.

This proves completeness for every minimal pair separately.
Run the finite search for each candidate in increasing product
order, skipping pairs above a win. Soundness gives actual pairs.
Each attainable pair has a minimal attainable pair below
or equal to it in the finite box. Thus a missed nonminimal win cannot hide any
required answer. The procedure computes exactly the minimal
set.

## 6. A cut that must not be assumed complete

Put `S = o → o`, `D = S → o`. Supply two globals y,w of type
`D → o`, of order four. Write `K v = λ_.v` and I for identity.

| Global | F | G |
|---|---|---|
| y | `λd.d I` | `λd.d (K (d I))` |
| w | `λd.d (K (d c))` | `λd.d (K (d c))` |

The order-five solution body `w (λx.y (λs.x (s a)))` gives
`c a,c² a`. The argument body of w has open trees `x a` and
`x (x a)`. The menu for w can ask for these four rows.

| Color | x | Request |
|---|---|---|
| F | K z | z |
| G | K z | z |
| F | u | u a |
| G | u | u u a |

No first-order step can start a winning derivation of this
list, even if all the one-sided probes are given. To see
this, use the ordered set `0 < 1` with monotone functions
at every arrow. The two values of y coincide. If `d I = 0`
then `K 0 ≤ I` and `d (K 0) = 0`. If `d I = 1` use
`I ≤ K 1` instead. All terms preserve equality under the
same assignment, and w is identical on the two sides.

With c identity the endpoint choices of any probe must
agree, since distinct holes and a can be separated by their
assignments. With c constantly 1 and every endpoint 0, a
strictly unilateral positive charge is impossible. Thus the
only relevant probes are identity and constant a. A literal
c or a cannot serve the list. No full literal demand occurs.
Printing x leaves `a` on F and `u a` on G. On F the erased
entry for x may be restored to u. Even an unrestricted term
cannot give this remaining pair, by the same model with
`a = 0` and u constantly 1. Identity steps cannot help in
least closure.

The conflict is genuine. In the original body under w
substitute `x = c`. This gives the smaller body `y (λs.c (s a))`
with the two requested outputs, which is exactly the escape
in section 4.

## 7. Why a smaller pair alone does not settle larger ones

Consider a single argument of order four
`Hₖ = λ(d : D) (f : S) (x : o). fᵏ x` for k positive.
For every closed solution term the output length at Hₖ is
a polynomial in k with nonnegative integer coefficients.
Indeed for a long body over the global H and free ground
variables the final leaf is independent of k. At H ignore
the first argument. The second has form `λu.B`. If B ends at
u, the resulting length is k times its prefix length plus
the length of the third argument. Otherwise its result is
unchanged by further iterations and the third argument is
ignored. The other constructors just select a leaf or add
one. This is an induction on syntax. Conversely sums of
monomials can be put in sequence by iterating an endomorphism
with H, starting at c for a constant monomial and giving
any unused first argument, for example `λf.a`.

At H₁,H₂ the condition that the first length is one forces
a single monomial with coefficient one. The second length
must be a power of two. The minimal pair (1,2) is attainable,
(1,3) is impossible, and (1,4) is attainable. The minimal
set records the same point in both larger rectangles.


## 8. Checks and limits

Run [positive.py](positive.py) with Python 3.9.6 and no packages.

```sh
python3 -B experiments/closed_children_overnight/j_five/positive.py
```

[The small search](_positive.py) exports `frontier(F,G,P,Q)`.
It takes tuples of terms from [check.py](../check.py). It
uses the [existing one-sided solver](_powers.py) to obtain
the two tables. It tries candidate pairs in lexicographic
order and skips points above a win. Every printed witness is
specialized to both inputs and checked by normalization.

After global moves it also removes a column consisting of
misses and a single fixed plain projection, or only misses.
Such a variable can be replaced by the projection or a
constant miss. It removes x if another column of the same
arity agrees wherever x does not miss, breaking ties by
position. Replacing x by the other variable is safe since
filling a miss preserves a b-free word. Use maximal columns
for these replacements. None of the changes increases either
size used in the argument. Column order is kept through
first-order moves. Immediate self-premises cannot add a
win to least closure. The implementation raises on search
caps (12,000 states or moves by default), recursion limits
or normalization limits. No interrupted run gives a negative
answer.

* The four-row cut of section 6 passes direct normalization
  and is admitted by the actual menus. The search fails on
  that cut and succeeds on the closed pair, with 90 states
  and 210 moves in the two-sided search.
* A cut with `F d = c (d I)` and `G d = c a` tests the
  full-demand leaf change with two different limits. Another
  40 checks use `y d e = d (λx.e (K x))`, including a changed
  leaf under a wrapped projection. Five shorter demands
  show why one cannot drop a suffix at will.
* In 144 path tests a common wrapped local occurs before a
  binary selector and can recur after it. Specializing to
  actual projections and charging a chosen local or the
  entire result gives positive unequal outputs within the
  two bounds in every test.
* 91 rectangular searches print 47 witnesses. The controls
  include the polynomials of section 7 and `λd.cᵐ (d I)`.
  In the latter family every global use on the output path
  adds its fixed pair of prefixes. All local arguments passed
  to d are I on both sides. If a single prefix pair has a
  zero entry, one common unit is necessary for positivity.
  Two prefix pairs (1,3) and (4,2) give two incomparable
  minimal points. The y example in section 6 can only
  increase lengths from F to G. To see this use the
  logical relation of ≤ on closed ground lengths, lifted
  at arrows on definable arguments. For related d,d′,
  `d I ≤ d′ I` in lengths. With a free unary variable the
  normal form of d′ is a word on that variable and c,
  ending in a. Substituting `K (d′ I)` either changes
  nothing or places a prefix before `d′ I`. Thus the
  y pair is related. Application and abstraction preserve
  relatedness by induction on terms.

These are bounded controls of an ordinary proof. No Lean
verification or independent review is claimed. The example
in section 7 leaves a concrete next question. Can one
decide `c a,c³ a` in general even when a solution for
`c a,c² a` already exists? The argument using a smaller
distinguishing term does not suffice for that demand.
