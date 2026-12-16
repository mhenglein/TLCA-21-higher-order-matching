# Splitting on a disagreement between before rows

**Ordinary proof for review.** At the fixed target `J = λg.g I`,
a new sufficient condition gives a computable bound on simultaneous
local returns. It allows any finite number of before requests and
arbitrarily many inside rows per input. Before projections can
**disagree**, even at arbitrarily many successive calls. When two
before requests remain, their projections are completely unrestricted.

There are two tests on the given data. One restricts disagreements
when at least three before requests remain. The other rules out
certain pairs of distinguishable inside inputs. Section 1 states
the tests. Neither test is necessary. This does not give an
unrestricted decision at J.

At the first disagreement we keep a variable that can select
several arguments. We use it to choose **how to replace every
other variable**. This makes it possible to turn different
parts of one answer into words without assuming that a written
occurrence is confined to one part. The number of such choices
is bounded by the number of before requests. Word lengths need
a separate stopping argument.

## 1. Effective hypotheses

Use the [two levels](rows.md) over one atom o of order one,
arrow order `max(1 + domain order, range order)`, αβη equality,
long forms and capture-free simultaneous substitution. The target
has order four. Unknowns have order at most five. Work on one
prepared list for one unknown. We can keep all its leading
parameters as globals, of orders at most four. A local has type
`oʳ → o` for some r ≥ 0. A miss means constant b, the spare.

* A before request a has a fixed tuple of globals over b,g. It
  asks for `g I`. Write d(a) for that tuple with g erased to
  `λf.b`. Old locals before have projections or misses.
* An inside row has a fixed tuple t over b,p for the globals.
  It asks for the pin p. Old locals inside have projections,
  misses or hits (constant p).
* The common answer may use globals, old locals and b. It
  cannot name g or p. Globally supplied expressions do not
  have access to the old locals. All comparisons use the
  [substitution order](rows.md#1-terms-and-levels). A miss
  is least, also before with the inside tests included.
  A hit is greatest **inside**.

At ordinary higher heads use [sparse before moves](sparse.md).
Only one before continuation per request is allowed, with
projections and misses on fresh locals. Any other tests of
that request use d(a) inside. On an inside row use ordinary
sufficient tests, retaining its actual globals and old local
entries. In particular old inside hits need not be erased.
Thus every inside input belongs to a fixed finite pool T of
initial inside inputs and d(a)'s. Identify equal inputs using
the inside tables.

**Test on projections.** At each old local, among the before
requests either

1. all projections select the same argument, ignoring misses, or
2. there is no miss.

Require this at the start and on fresh slots in each child.
More precisely, for every higher global, every subset of initial
before requests and every independent choice of successful
denotable argument values on them, there must be a simultaneous
choice of sufficient sparse moves met by those values, including
the shifted tests, with this property among the continuing
before rows in each child. This is the finite [menu test](triple.md#1-inputs-and-test)
with agreement weakened as above. With at most two before
requests it holds automatically. Splitting or losing requests
preserves the property. An initial parameter giving a before
hit can always be kept global.

**Test on inside inputs.** Two distinct inputs t,s are separated
if a ground expression over the globals, b and two ground holes
promises the first hole on t and the second on s. A promise of
a hole means success with p there and b at the other hole.
An unconditional p suffices for either promise. For every
initial before request a, require that no pair in

```text
T \ {d(a)}
```

is separated. This is effective by the [binary query test](cuts.md#1-a-fixed-finite-family-of-global-tests),
using the repository's projection-target result based on
Padovani's cellularization. **Only pairs left after one deletion
are tested.** For example, with two before requests and no
further inputs, the pair of distinct erasures may be separated.

## 2. Preparing a cut

Let Q be the surviving before requests and R the inside rows.
Use the [preparation of the three-request argument](triple.md#2-which-inputs-survive).
In particular solve R alone by the [inside decision](cuts.md#2-a-finite-obstruction).
Reject if this fails. Keep a term A solving R. If Q is empty
we are done. We can always use a new ground variable h with
misses on Q, hits on R, implemented by A. When R is empty
take A to be b.

Use any available local or binary global query with no misses
that discharges rows or splits them into strictly smaller
groups. Use d(a) for a in the query. A promise of a hole on
d(a) forces that projection since d(a) has no p. Restoring g
keeps it. A common solution works on every group unchanged.
Conversely use the local or query to assemble their solutions.
Remove unanimous local projections by substituting the indicated
projection. All these operations terminate between ordinary
higher calls. Keep global and local names distinct throughout.

If no split is available and no unanimous local remains,
some d(a) with a in Q must be absent from R in a solvable list.
Otherwise supply each represented inside tuple to a common
solution M with locals free. The resulting heads can only be
locals or p, since a b head fails. Different local heads, or
a p head and a local head, give a splitting query by replacing
the locals by constants at the holes. This query covers Q
because all d(a) are represented. At a d(a) only a local head
is possible. If the same local heads all the results, it also
heads every before result with the locals free. Erasure of g
cannot produce a local head. So no row misses at that local,
giving a split or unanimous projection after all.

Reject such a fully covered list. By the second test, all the
represented inputs in a remaining mixed cut are pairwise
nonseparated. The next construction uses just this fact about
the inputs at the cut.

## 3. Building the tree from a successful answer

Assume for this direction only that M solves the cut. Build
a tree with a word of unary variables at each node, followed by
a stop or one branching variable (a **pivot**). Its state has

* a nonempty group L of before requests, initially Q,
* some remaining rows of R, initially all, and
* a partial assignment σ of original locals to projections,
  initially empty.

Every remaining row agrees with σ. The assignment records the
path of the **inside** computation. It need not agree with every
row of L. Before requests missing at a unary step stay in L.

If no inside row remains, stop. Otherwise for each represented
t, supply its globals and σ in M, leaving the other old locals
free, and normalize. Head b is impossible. If some heads are
different, replacing the remaining locals by constants at
holes separates two such inputs. The replacement, including
σ, is the same expression on both inputs. Hence either all
heads are p, in which case we stop, or they are the same
unassigned local x of arity r. No remaining row misses at x.

Look at the set D of slots prescribed by projections at x on L.

* **D empty.** End here with h in place of x. Every remaining
  inside row can use h. On L, x had only misses.
* **D = {j}.** Append a fresh unary variable u to the current
  word. Give it identity I on the members of L projecting to j,
  and misses on all other before rows. Implement it at the
  old cut by `λz.x A ... A z A ... A` with z in slot j.
  On a remaining inside row, a hit or a projection different
  from j at x gives a hit at u. Finish that row. The other rows
  give I. Continue in the same word with them, keeping L and
  adding `x ↦ j` to σ.
* **At least two slots.** End this word with a new pivot v
  of arity r. The projection test implies x has a projection
  on **all Q**. Give v the entire original before vector and
  implement it by x itself. Finish any remaining row with a
  hit at x or a projection to a slot outside D. For each j
  in D start a new node, even if it has no remaining inside
  row. The new L consists of its old members selecting j,
  the new inside rows are those selecting j, and σ gains
  `x ↦ j`. Slots outside D will always be filled with h in
  the forward transformation. In particular v itself is
  **not** promised to hit there.

Each continuation fixes a new local, so the construction
terminates. At a pivot the nonempty before groups partition
L into at least two parts. With q = |Q| there are at most
q leaves, q−1 pivots and 2q−1 words, including empty ones.
An original variable cannot be read twice on a path. It can
serve different purposes on incomparable paths.

## 4. One intermediate list

Keep Q with its original globals. Add h and the variables
just described with their before vectors. Also keep one
auxiliary variable for each type and original before vector
that is needed at a leaf for an unread local. Use this
variable's recorded vector on Q and implement it by one
original representative of that type and vector. There are
only finitely many possible auxiliary variables, uniformly in
the number of old locals. All new columns pass the projection
test. In particular the unary columns need not be available
outside their own group.

For each original inside row keep **one test** with the same
input, as follows. Give h a hit. Along its path give earlier
unary variables I and earlier pivots the prescribed projection.
At its stopping position use

| Reason | Additional entry |
|---|---|
| Unary hit | Hit on this unary variable |
| Pivot hit | Hit on this pivot |
| Pivot projection outside D | That actual projection on this pivot |
| p head or substitution of h | None |

Give **every** other variable a miss, including all auxiliary
variables. Identify duplicate tests. Call the resulting list
a template.

**Backward direction.** The stated implementations dominate
the before vectors. They also dominate the associated test
at each old inside row. In particular a projection away from
j at a unary implementation returns A, and an unused slot
of a pivot has its real projection in the test. Consequently
*any* solution of the template works at the old cut after
simultaneous substitution, by the substitution order. A is
an expression in the old context, never a recursive definition.

**Forward direction.** For each old local y make a single
expression F(y) with ground arguments z₁,...,zᵣ. Follow the
tree from its root. Use only these rules.

1. If this word assigns a unary u to y at slot j, return
   `u zⱼ`. If the stop here replaced y by h, return h.
2. At a pivot v for y, apply v to zⱼ in slots j in D and to
   h elsewhere.
3. At a pivot v for a different variable, apply v to the
   **recursive expressions for y on the same z's** in slots
   j in D and to h elsewhere.
4. At a leaf where y is still unread, apply its auxiliary
   variable to the z's.

Abstract over the z's. Replace every old local in M by its
F simultaneously, with fresh binders, and take long form.
Equivalently substitute at the written heads with their
transformed children as ground arguments. This changes no local
bound inside M. Call the result N.

On a before row, the pivots route the expression for y down
the branch whose group contains that row until the rule for y
applies. Every old projection of y is returned unchanged. A
miss can improve. This gives all before answers, even in
contexts that go under g.

Consider a new inside test. Follow its path from the root.
Every y fixed by σ is now exactly its prescribed projection
under F, since previous routing pivots and its own variable
have the recorded entries. For the next original head x,
normalize M on these fixed variables and the global input,
with the other locals still free. This conversion remains
valid when we simultaneously supply their F's. The expression
F(x) uses only earlier routing pivots and the displayed
operation for x, or h. A prescribed hit returns p regardless
of arguments. A pivot going outside D returns h, also p. A
continuing step fixes x exactly as required for extending σ.
A p head stays p under all remaining substitutions. These
facts prove success on the test, including when supplying
the globals duplicates an occurrence. No consistency between
different invocations of a callback has been assumed beyond
ordinary substitution.

Measure a long body by the **maximum number of global heads
on a syntax path**, counting all the leading parameters kept
global, including lower orders. N has measure at most that
of M. Every F uses only new locals and ground arguments.
Inserting it at a ground head can copy whole transformed
children, but no path goes through two such copies. There is
no application to a copy as a function. This proves the
inequality by induction on the long syntax. The total number
of heads could grow.

## 5. Effective comparison and descent

M is not needed by the search. At a prepared cut guess a tree
as above, with no original name twice on a path. Guess the
stopping test of each old row. Check the stated vector and
path conditions, and domination under the listed implementations.
All choices are finite, since every path uses at most the
number of old locals, q is fixed and the arities lie in a
fixed finite set enlarged by 0 and 1. The implementations
use just the old entries and the known hits of A. No exact
before value of A is required. Only tests receiving an old
row need be retained. The two directions above prove that
the successful guesses are sound and include a successful
one whenever the cut was solvable.

For comparison forget the old names and the implementations.
Use canonical names by position. Keep as finite data

* the before indices, global tuples, ordered branching tree,
  pivot arities, vectors, active slots D and groups,
* the list of auxiliary profiles (arity and before vector),
* for each pivot hit, each unused slot and each leaf stop,
  the set of inputs with that test.

The words label each letter by its before vector and the set
of inputs with a hit test there. This is a finite alphabet.
Every inside test is determined by the data and words,
including every earlier I or pivot projection. In particular
this description has no hidden equality condition between
two occurrences of a variable on different branches.

Compare two templates with identical finite data when **each
earlier word embeds as an ordered subsequence of its later
word**, preserving labels. A later solution gives an earlier
one. Rename corresponding variables and substitute I for
unmatched unary variables. This can only improve misses before.
For every earlier test choose its later counterpart. Extra
variables along the path to that test were I, and extra
variables off it were misses. Thus this substitution works,
without increasing global depth. The old implementations need
not agree between the two cuts.

These comparisons always occur in an infinite sequence. First
fix the finite data on an infinite subsequence, then apply
Higman's lemma to the words. Equivalently concatenate the words
in tree order with distinct single-use separators for the
boundedly many boundaries. For completeness, if there were
a sequence of finite words with no increasing pair, choose
each successive word of shortest length still allowing such
an infinite continuation. No word is empty. Infinitely many
end in the same letter. Keep the prefix before the first of
these and follow it by those words with their last letter
removed. There is still no increasing pair, since a pair
among shortened words extends by the same last letter. This
contradicts the first shortening. This is the usual minimal
bad sequence argument.

**Algorithm.** Prepare as in section 2. Take a template.
Reject this branch if some earlier template on the branch
compares to it. From this template run ordinary local steps
until a global step or a terminal case. Do **not** take a new
template in this intervening local phase. One can delete
unanimous local projections throughout the syntax, since they
have no effect. Any other usable local head discharges rows
or splits them into strictly smaller groups. Reject an
unusable choice, never the list for that reason alone.
An empty list can use b. Inside-only lists can be solved
immediately. Allow the ordinary global step at any point in
this phase. At a higher global enforce the projection test
on the chosen moves. After a global step start again on each
child with section 2.

All phases between template comparisons have finite branching
and finite paths. An infinite path would have infinitely many
templates and hence a comparison. Therefore the explored tree
is finite by finite branching.

To see completeness, at each solvable template consider a
solution of **least global depth**. Deleting unanimous projections
does not increase that depth. Follow the solution at local
heads, then use the actual argument values and the sufficient
moves of section 1 at a global head. Each continuation of
that head has strictly smaller global depth. In preparing the
child we may use its solution literally on the smaller groups,
even at a split using a global query. We do not count the cost
of *reconstructing* the solution here. Section 4 gives a
solvable template at no extra depth. Hence the successive
minimum depths on this descent decrease strictly. A comparison
would give the earlier template a smaller solution, impossible.
The algorithm need never find these minima. Soundness uses
the reverse constructions, not a claim that they preserve
depth.

**Bound for simultaneous local returns.** Run the search on the
prepared list. Return zero on failure. On success reconstruct
and normalize the actual witness, including all implementations.
For pure witnesses separately check inhabitation and replace
the spare as in the [original search](rows.md#4-the-search-for-a-witness)
before measuring it. For unrestricted witnesses the
[closing convention](rows.md#1-terms-and-levels) permits b.
Let D now be the **whole ground head depth** of this witness.
For m initial requests let K ≥ 1 bound the number of tests on
one child of one row in the original finite [single-source menus](tokens.md).
Then

```text
m K^D
```

bounds the row count, hence the simultaneous local returns,
in *some* original derivation. Apply the original completeness
construction to the printed witness and count one factor of K
per head. The point of the new decision is to compute D without
assuming such a bound. It gives no small complexity estimate.
For nested input use the [finite disjunction](rows.md#3-removing-nesting-from-the-input).
One successful alternative suffices. A negative decision requires
handling every alternative. Failure of either test is never a
reason to infer unsolvability.

## 6. One written occurrence, two uses of the same selector

Here is a mixed cut. Put

```text
S = o → o                  P = o → o → o
D = o → o → o → o          C = D → S → o
Y = C → D → o.
```

Use globals y : Y, w : o and locals u : S, x : P, z : D, e : o.
The orders of C,Y and the unknown are three, four and five.
Write `K v = λ_.v`. Let

```text
B c f = c f (λv.c f (K v))
M = y (λf s.u (x (f (s w) (s w) e) (f e e (s e)))) z.
```

In long syntax z in the last position is η-expanded. It occurs
**once**. Use these before assignments, where a digit selects
a slot and – means miss.

| Request | y | w | u | x | z | e |
|---|---|---|---|---|---|---|
| 1 | B | g I | I | 1 | 1 | – |
| 2 | B | g I | I | 1 | 2 | – |
| 3 | constant g I | g I | – | 2 | 3 | – |

The third request needs no tests at y, so even the universal
menu check holds. Inside use y = B and w = b or p. These
inputs cannot be separated. Normalize a query on B with w
still free. Its result is a hole, b or w. Likewise the third
erasure, y constantly b and w = b, cannot be separated from
either input. A promise there must select the same hole
after restoring B and w. Thus the inside test of section 1
holds.

Take all successful inside assignments of the old locals.
With y = B the body has the effect of

```text
A = u (x (z w w e) (z e e e)).
```

Indeed if the path enters s, the copied callback chooses the
same path again and returns its saved ground argument. A
constant head on the path would already have stopped the
first call. This also proves that A serves as inside answer.
At this cut there is no immediate split. Every old local
misses somewhere, and a query covering the third erasure must
select the same hole on the other inputs.

Use a unary α for u, a pivot v for x, a pivot t for z down
branch 1 and a unary δ for z down branch 2. On branch 1
slot 3 of t is unused. Its before entry at request 3 remains
3. At a stop replacing e by h on branch 2, keep a ground
auxiliary k for e at the two unread leaves of branch 1.
The four replacements are

```text
F(u) = α
F(x) = v
F(z) a b′ c = v (t a b′ h) (δ c)
F(e) = v (t k k h) h.
```

Implement α,v,t,k by u,x,z,e, implement δ by `λn.z A A n`,
and h by A. The same replacement for z works through the
copy of the callback, even though the two uses have different
arities in the template.

Run [pivot.py](pivot.py) from this directory with `python3 -B pivot.py`.
It checks the three before rows, all 240 inside assignments
across the two inputs, the 120 successes after reconstruction,
the 14 distinct tests, two inserted letters and deletion of
those letters. It compares [typed normalization](../check.py)
and the [finite evaluator](crossing.py), with 664 row checks
and 16 products of positive rows. Forcing the left or right
implementation of z on both sides fails. So does using the
auxiliary k instead of h in its unused slot. The forward
term grows from 18 to 41 ground heads. Its global depth stays
at two. This checks the example, not the search on all inputs.
