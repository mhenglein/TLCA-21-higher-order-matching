# One remaining before test and two inside tuples

**Draft ordinary decision theorem at order five.** Use the two
levels for [the identity target](rows.md). At a cut keep just
one before request. Allow any number of inside requests with at
most two different assignments to the global parameters, beyond
the erased assignment of the before request. All other variables
are local and have at most ground inputs. There is **no** restriction
on their number or on the inside assignments to them.

On a successful list we can split it or reduce all the inside
requests to **at most three** while still satisfying the before
request. In the reduction the new locals consist of at most
two unary variables and one ground variable. No increase in ground
head count is needed in this direction. A finite table therefore
decides this case even with arbitrary duplication and re-entry.
Section 5 gives the bounds, including the relation to a bound
in the original uncompressed search.

In particular this decides one before and two inside applications
of the same unknown on fixed tuples. More inside applications
are allowed if the differences between their supplies are confined
to parameters treated as locals below. The [earlier two-test
argument](two.md) covers a pair of before requests as well.

This result does **not** settle arbitrary order-five inputs at J.
There can be many before requests. Even with one before request,
the other inside assignments need not reduce to two global tuples.

## 1. The cut

Use one atom o of order one, arrows of order
`max(1+domain order, range order)`, αβη equality and capture-free
substitution. At the outer level the goal is `g (λx.x)`.
Inside it is a fresh ground name p. The spare b always misses.
The solution has access to the supplied parameters and b but
neither g nor p. Use the
[finite tables and substitution order](rows.md#1-terms-and-levels).
A local of type `oʳ → o`, including r = 0, receives a projection
or a constant. Inside, a constant p dominates every projection.
Before, we will only use a constant b or an actual projection for
these locals.

* The before row q has one fixed tuple of global assignments of
  orders at most four. It gives every local a projection or a
  miss. Write d for the tuple with g erased to `λf.b`.
* An inside row has a tuple of global assignments over b,p,
  and each local has a projection, a miss or a constant hit.
  There may be several hits or none. The allowed global tuples
  are d and at most two others, t and s. All of them are fixed
  throughout the search. Remove any g inside since it never
  supplies p there.

An initial before supply of order at most two that gives a
constant hit can stay global. Keep **any** leading parameter
global if necessary. A leading parameter of order at most two
whose entry on q is a projection or miss can instead be treated
as a local from the start. Hence differences on these latter
parameters do not count towards the two-tuple restriction.

Keep one representative per identical row and per identical
column of the same type. An old local projecting the same way
on **every** row can be substituted by that projection. In long
syntax this selects a child and deletes the head wherever used.
None of these operations increases the number of ground heads.

## 2. Permitted splits and the erased tuple

Use local heads and binary queries from [the inside cut
argument](cuts.md#1-a-fixed-finite-family-of-global-tests).
Compute the queries on d,t,s. For q use their promises on d.
At d a successful hole test forces that very projection, as
the tuple is written over b alone. This is valid before too.
Indeed, after supplying d the query on free ground holes normalizes
to the chosen hole. Restoring g to the erased supplies only
improves this behavior. At t,s an unconditional p can satisfy
either hole test.

If such a column has no misses and either discharges a row or
selects two or more different children, split. A given answer
still works for each strictly smaller group. Conversely fill each
branch by the corresponding answer, using the spare on an empty
group. We can insist on any such split. The inside-only decision
of [the cut argument](cuts.md#2-a-finite-obstruction) also tells
us whether there exists a ground term A fitting **all** the inside
rows alone. Reject if it does not exist. The term A may use the
same locals, globals and spare as the solution.

**Claim.** In a solvable unsplit list with q there is no inside
row using d.

Suppose otherwise. Normalize a common answer on each represented
inside tuple with the remaining old locals free. The open root
is a local or p. A b root would fail that tuple's inside rows.
On d only a local root is possible. If the roots differ, use the
answer itself as a query, replacing each local by a constant
function returning one of two holes, separating two different
local roots if needed. Prescribe hits on p roots. This supplies
a split including q since q uses d in the query. If all roots
are the same local x, no inside row can miss at x. Nor can q.
Normalize with its actual globals and the locals left free.
Erasing g preserves a local head and takes a g head to b, so
the original root at q must also have been x. This leaves a
split or a unanimous projection, both excluded. This is the
[covered obstruction](cuts.md#4-a-necessary-condition-at-a-mixed-cut)
with actual inside assignments allowed on the other tuples.

## 3. Replace old locals by unary tests

Assume there is a common long answer M. Introduce a ground
variable h. For each local x projecting to j on q introduce
a unary variable uₓ. Apply the following transformation recursively
at all ground heads of M, with fresh names for all binders.

* If q misses at x, replace the entire application of x by h.
* If q projects to j at x, replace `x N₁ ... Nᵣ` by
  `uₓ N′ⱼ`, where the prime denotes this transformation.
* Keep all other heads, transforming their arguments. Only
  the **old** locals are changed, never variables bound within M.

Write M′ for the result. At q give h the miss and all the unary
variables identity. The result is unchanged at both levels of q.
Inside give h constant success. Give uₓ the following values.

| Old entry of x | New value of uₓ |
|---|---|
| Miss | Constant b |
| Projection j as at q | Identity |
| Constant hit or a different projection | Constant p |

M′ still works. At an inside row the replaced local now gives
at least its former result on all its inputs. For example the
new answer on a different projection is p, the greatest inside
result. Substitution and monotonicity justify the changes even
below lambdas and inside repeated arguments. M′ has no more
ground heads than M.

The new columns have simultaneous implementations at the old cut.
Implement h by A from section 2. For uₓ use

```text
λz. x A ... A z A ... A             z in slot j.
```

The copies of A cannot contain z. These terms have the stated
values inside. On q the unary expression is the actual identity.
A has no obligation on q as the miss is least. In particular
there is no use of a test which would replace a projection by
a constant hit **before**.

For each inside tuple i, normalize M′ with those globals supplied
but **all uₓ and h free**. It is one word Wᵢ of unary variables
ending in b, p or h. At ground type these are all possible heads
after erasing g. There is just one word per global tuple, regardless
of how many rows have it. A repeated letter retains its first
occurrence for the following calculation. Indeed a letter is
identity or a constant. A constant stops at its first occurrence,
and any further identity applications have no effect. This is a
calculation on the normal word, not a change to the sharing of M′.

A word acts on one row as a unary map Wᵢ(z), applied to its
endpoint. Read it from outside in. The first nonidentity is a
constant p or b. If all letters pass it is identity. On every
row of tuple i the map is

* constant p if the endpoint is b,
* identity or constant p if the endpoint is p or h.

Call b a bad endpoint and p,h good endpoints. In particular a
bad endpoint forces a nonempty word. If both tuples have nonempty
words, their first letters are **different**. A common first
letter would have no misses on any inside row. Its old x also
projects on q, so would provide a split or a unanimous projection.

## 4. Three inside rows suffice

In M′ we may keep a few unary letters as variables and replace
all the other unary letters by identity, selecting the only child
at each deleted head. This cannot increase ground head count.
The resulting term N still hits at q with h a miss and every
retained letter identity. With the global tuples supplied,
N's words are the indicated subsequences of the original words
by substitution in the conversion. A word used as the
**implementation** of a retained letter below is the full
original word as a unary function, using the implementations
of section 3, **not** the shortened word. Each implementation
is identity at q.

Try these cases. Any entry not specified on a new row is a miss.

1. **All endpoints good.** Delete all letters and ask for one
   row per tuple with h a hit. N works. A implements this demand
   on every old inside row.
2. **All endpoints bad.** Retain each tuple's first letter,
   which is distinct if there are two. Ask for one row per
   tuple with its own letter a constant hit. N works because
   that letter is first. Implement each retained letter by its
   tuple's word. This supplies the required hit on every old
   row of that tuple.
3. **One endpoint bad at t and one good at s.**
   If Wₜ contains a letter absent from Wₛ, retain just one
   such letter. Require it to hit at t and require h to hit
   at s. The shortened t word begins with the chosen letter,
   and the s word is empty. Implement the letter by Wₜ.
4. **Remaining mixed case.** Every letter of Wₜ occurs in Wₛ.
   Keep their distinct first letters a and c, respectively.
   Use the following three rows.

   | Tuple | a | c | h |
   |---|---|---|---|
   | t | Hit | Miss | Miss |
   | s | Miss | Hit | Miss |
   | s | Identity | Identity | Hit |

   N meets the first two tests by their first letters and
   the last test by its good endpoint. Implement a by Wₜ
   and c by Wₛ. Each old t row meets the first prescription.
   If Wₛ is constant p on an old s row, the second prescription
   holds. Otherwise Wₛ is identity on it. **Every letter** of
   Wₛ is then identity on this row, since a composition with
   any constant would be constant. By containment every letter
   of Wₜ is identity too. Thus the last prescription holds.

For a single tuple case 1 or 2 applies. With no inside rows
one can just use the ordinary moves. The proof has used neither
a common projection support on all returns nor a restriction
on the higher globals.

## 5. The decision and the bounds

There is no need to guess M or test its open normal forms.
Try at most two new unary variables, each implemented by
any word of section 3's unary expressions, and h implemented
by A. It suffices to enumerate words without repeated letters,
including the empty word. Each is identity at q and the
old inside entries are exactly computable from the table of
section 3. Try at most three new inside rows using the same
inside tuples and the new variables. On each old inside row
require the implemented entries to dominate one new row of
its own tuple. Before, use the old global tuple, identities
and a miss at h. Remove all old locals from the new problem.

These tests are finite. Any passing choice with a solution
at the new cut gives a solution at the old one. Substitute
the implementations simultaneously, without capture. The
order on inside results and the comparison at q suffice for
every occurrence, including any copying after substitution.
Conversely sections 3–4 supply a passing choice with no
increase in the number of ground heads of the common answer.
The possibly large A and word implementations are used only
for the converse construction of terms, from new to old cuts.

Use [ordinary sparse steps](sparse.md#2-the-finite-menu).
Keep the unique before row's globals fixed and send at most
one before continuation with projections or misses on the
new locals. Its other tests are inside with tuple d, shifting
the old locals. Inside, keep the actual globals and old locals
unchanged and require the ordinary inside tests on each new
block. There is no need to erase an old hit inside. This is
why the global tuple count outside d never increases. Use the
local head rule on all old locals. Let K ≥ 1 bound the number
of child rows at one argument for one parent row, from the
finite menus. It is independent of the number of old locals.

For an initial list of length m keep at most

```text
max(m, 4K) total rows
```

in the following table. Allow the arities 0 and 1 and all
initial and ordinary local arities. With at most L rows the
number of columns after identification is at most the sum of
`(r+2)^L` over those arities r. All other data are fixed by
the input. Compute least closure with these rules.

* Use the inside decision on an all-inside list. Reject a
  list whose inside sublist alone fails.
* On at most four total rows with q use ordinary steps. Use
  the spare for an empty demand.
* On larger lists with q remove unanimous projections and
  use a split if possible. If no split is possible, reject
  the covered case of section 2. Otherwise use the finite
  compression above, trying all passing choices. The reduced
  question has at most four rows.

The table is finite. Every positive entry has a finite
derivation giving an actual term. For completeness use
induction on the lexicographic pair of ground head count in
a long common answer and row count. Ordinary steps with
the answer's actual arguments decrease head count. Splits
decrease row count without increasing head count. Removing
unanimous projections and duplicate columns cannot increase
either count. The new reduction strictly decreases row count
when used and does not increase head count. This proves the
least closure complete.

The bound above is on the **augmented** search. To get a
computable sufficient bound on simultaneous local returns
in the uncompressed [single-source search](tokens.md), first
apply this decision to the stated initial list. Return zero
if negative. Otherwise construct a long witness by the proof,
including the actual implementations of all new columns.
Let D be its ground head depth after normalization, and L
at least one a maximum number of tests for one child of one
row in the original single-source menus. For m starting rows,
`m L^D` suffices, since the [move proof](tokens.md#3-why-these-moves-suffice)
on that term advances one head at a time. This second argument
is for initial requests in the input format of that search.
It does not assume that every compressed state or a row with
several hits was a single-source state.

A closed pure witness additionally requires pure inhabitation
in the leading context. If this is possible, replace the spare
in the final answer by a pure ground inhabitant there. Hits
are preserved by monotonicity. In the unrestricted convention,
close extra names to spares and send extra atoms to o as in
[the initial reduction](rows.md#1-terms-and-levels). With the
[J product](../../../research/fixed_target/child.md) these
ground tests can be combined in a single pure equation with
unknown order at most five and target order four.

The restriction concerns the prepared list, not the number
of occurrences in the printed product. For a nested input
one may apply [the finite disjunction](rows.md#3-removing-nesting-from-the-input)
first. A negative decision by this method requires excluding
every disjunct, with no verdict from a list beyond the
proved scope.

## 6. An order-five example

Write S for `o → o`, P for `o → o → o`, L and R for its
first and second projections. Use the following types and term.

```text
C = P → o → o          order 3
Y = C → o              order 4
X : Y → S → S → S → o → o      order 5

M y a c v h = y (λk z. k (a (c (v z))) (c (a (v h))))
```

Keep only y global. These are its three supplies.

```text
q d = g (λz.d L (d L z))
t d = d L (d L b)
s d = d R (d L b)
```

A dash means a constant miss, + a constant hit, I identity.
On q use the before goal. For each other row use the inside
goal with the displayed supply for y.

| Tuple | a | c | v | h |
|---|---|---|---|---|
| q | I | I | I | – |
| t | + | – | – | – |
| t | I | + | – | – |
| t | I | I | + | – |
| s | – | + | – | – |
| s | + | I | – | – |
| s | I | I | + | – |
| s | I | I | I | + |

Every local column has a miss. On the erased q, y is
constantly b. A global query returning a hole there must
already have that hole as head, so cannot split the list.
The displayed M works. After section 3 the two words, up
to deletion of repeated letters, are `a c v` ending in b
and `c a v` ending in h. Section 4 retains a,c and removes
v. The reduced witness uses I in place of v. Its four
tests are q and the three rows of case 4. At the original
cut use the two entire words for a,c with their indicated
orders. For A one can take
`y (λk z. k (a (c (v b))) (c (a (v h))))`.
It may miss at q. Its only required successes are inside.
In particular the last s row uses both identities and
the fallback h. The first s row would fail if it had to
use the first word before the second.

## 7. Checks and next question

Run from the repository root with Python 3.9.6.

```sh
python3 -B experiments/closed_children_overnight/j_five/one.py
```

[The check](one.py) uses all words without repeats on three
letters and both one- and two-tuple cases with all three
endpoint kinds. It omits impossible empty bad words and lists
with the same first letter, which have a split or unanimous
projection. It tests the four rules on 756, 165, 372 and
288 descriptions respectively. Direct evaluation of all
46,275 successful old rows agrees with the construction.
There are 19,656 further comparisons of a word with its
first occurrences through length five.

There are 18 typed tests of projection and 31 of the example,
including the inside implementation, the reconstructed
answer and three altered negative tests. Each uses long
normalization and the finite evaluator. Ten two-factor
products are checked by normalization. These do not
implement the whole search or prove its termination.
No independent review or Lean check is claimed.

The word argument used one set of projections on the
surviving before rows. Different projections can leave
genuine branching after the change of variables. Even with
one before row, with three other tuples two words can start
with the same letter while a third row prevents a split.
[The three-track example](triangle.md) needs 2k−2 tests under
substitution of unary words. Another body needs just three.
The open point is how to find such bodies in general.
