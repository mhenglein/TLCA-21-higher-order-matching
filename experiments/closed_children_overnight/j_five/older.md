# A bound by changing the answer at the first loss

**Ordinary decision theorem for review.** For the fixed
`J = λg.g (λx.x)` at order five, the [test on reads](late.md#the-test-on-reads)
alone suffices for a computable bound on simultaneous local
returns. The additional test on a third request or on paths
can be removed. This allows arbitrary finite numbers of
callbacks, slots, before requests and inside requests.

For example, with a binary and a unary slot in one callback
one can now use **any mixture of 251 out of 285** productive
dark tables for each order-four parameter, with arbitrary
lower-order parameters. This includes all eight tables
missed by the [simple selector probe](filtering.md#1-scope-and-probes).
That probe separately covers all the other 277 tables
together. These two statements do not allow all mixtures
of the 285. In particular, 34 tables fail the test on
reads. The unrestricted return bound at J remains open
in this draft.

The key change is the order of the argument. Look down
the answer to the first place where the number of before
requests can decrease. **Choose a different answer there.**
First prove a bound on how many older variables can still
cause disagreements in that answer. The bound works for
two arbitrary readings, even ones unrelated to the original
requests. Then apply it to the whole preceding part of the
answer. A separate induction gives a finite search.

This is work for [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).
The [checks](older.py) are bounded. There is no Lean check
or independent review of this argument.

## 1. Statement and data

Use one atom o of order one. At arrows take
`max(1+domain order, range order)`. Work with long
forms, αβη conversion and simultaneous substitution
avoiding capture. Let `S = o → o`, `I = λx:o.x` and
`g : S → o`. J has order four. Use the [finite preparation](rows.md#3-removing-nesting-from-the-input)
for repeated and nested occurrences. Fix a list for one
unknown of order at most five. Seek a common ground body
in its leading parameters, called globals, and a spare b.
It has no direct access to g or p. Use [the open and pure
conventions](uniform.md#1-scope-and-the-spare).

* A before request a gives the globals over b,g and asks
  for g I. Write dₐ for its dark tuple after erasing g
  to `λv.b`. A shift inside uses this tuple.
* An inside request gives them over b,p and asks for p.
  Keep initial inside requests inside. All further inside
  global tuples are among the initial ones and the dₐ.
* At a cut, Q and R are the current before and inside
  lists. There can be arbitrarily many older locals. A
  local of arity s has type `oˢ → o`, with s ≥ 0.
  On a before request the assignment is quiet, a
  projection or a miss at b. Inside it may also be a hit
  at p. Use [positive comparisons](rows.md#1-terms-and-levels)
  on denotable values, including the shift before.

Write a global as

```text
y : C₁ → ... → Cₖ → o
Cᵢ = B₁ → ... → Bₙ → o     Bⱼ = oˢʲ → o .
```

Every argument, or callback, binds its own list of
slots of types B. The two lists can be empty. Put

```text
K = max(1, max over y of ∑ over i of ∏ over slots j in i of (sⱼ+1)).
```

Use one if there are no globals. This counts choices of
one argument and one quiet assignment there, with a
lower bound of one.

### Hypothesis

Use the tests in [section 1 of the earlier count](late.md#1-tests-and-theorem).
We recall the exact requirements. Supply y from dₐ.
Take any successful before tuple c of arguments with g
allowed only in argument i. Take any sufficient [sparse
move](sparse.md#2-the-finite-menu) met by this tuple.
It has a quiet before continuation on i at some δ, and
possibly shifted tests. Erasing g would otherwise preserve
the hit while eliminating its only source.

A direction at a slot in δ counts if changing it to a
miss loses the quiet hit. Two different before requests
are eligible if at some common y,i and slot they can
count opposite directions, meaning any two distinct
directions, possibly on different tuples and moves.
For every request in an eligible pair require the
following at **each** such application and met move,
including other globals and slots.

Normalize the arguments with the slots still free.
Cut any set of ground subtrees in this forest to b,
obtaining c′. If the dark y on c′ has head g but
no longer gives g I, then `c′ᵢ δ` must likewise have
head g and fail to give g I. Call this condition (L).

The test is finite by [paired closure](late.md#2-effectivity-and-the-descent-property).
It holds automatically at dark globals through order
three. No hypothesis here concerns the actual supplies
at the source of g. In particular nothing limits the
number of other requests continuing below that source.
At a cut assume that every pair with different projections
of an older local is eligible. This is vacuous initially
and preserved by the choices in section 2.

### Numbers

For n ≥ 1 define

```text
W₀ = 1                          d₀ = 0
Eₙ = max(2,K²) Wₙ₋₁
Pₙ = binom(n,2) Eₙ
Wₙ = Pₙ + 2                     dₙ = dₙ₋₁ + Pₙ + 1 .           (1)
```

These sequences are nondecreasing, with E and P starting
at n = 1. For q initial before requests the [calculation
with bounded promotions](promote.md) suffices with budget
d_q per syntax path. A promotion keeps the slots of a new
block at their original arities for arbitrary later use.
Other operations can still make new unary variables.
Section 6 turns the budget into a bound in the original
rules. These estimates are deliberately loose.

## 2. Which readings have to be followed?

Put a distinct fresh unary tag around each written ground
head of interest, including under binders. Identifying
all the tags with I deletes just these unary nodes from
a normal form. Thus on a successful before request the
result with tags free is

```text
U (g (λx.V x))
```

for words U,V. A site is read if its tag occurs, early
if it occurs in U and late only if it occurs in V alone.
The same site may be copied and read more than once.
At an older local head a before reader necessarily
projects. The readers of each particular arm are the
readers choosing it there, with the same phases. A miss
kills any read. These statements use a fixed projection
for every copy of this old local on the request.

### Quiet continuations

On a successful global application distinguish the
origins of g by separate names. Identifying the names
in the long answer cannot erase a head. Exactly one
source survives. Keep g in that part and erase the
others on this request. If the source is in the head
itself, use just inside tests on the dark arguments by
the [erased argument lemma](sparse.md#1-inside-observations-of-an-erased-argument).
Otherwise keep g in the contributing child, darken
the head and all siblings, and take a met sufficient
move as in section 1. Use the actual supplies inside.
Restoring erased g's preserves the hits, including the
tag words on successful before readings. In fact the
erased form has no b where another g could have been
cut. Equivalently mark origins before substitution and
use the tagged conversion.

At a quiet continuation **drop all unused projections**
from δ. Normalize the contributing argument with the
slots free. The quiet path runs to a particular g and
then to a particular occurrence of its bound variable.
Keep just the projections visited on this path. They
suffice for the same hit. A test with the other slots
missed implies the old test by monotonicity. This is
why different projections of one new variable on two
continuing requests imply eligibility. Inside tests
impose no such restriction.

We will need two facts about changes in this argument.

1. **Down to the quiet child.** Under (L), a site read
   late only at the application is still present and
   read late only on the quiet continuation. Indeed
   giving just its tag the value constantly b preserves
   the head g and loses g I. On the normalized forest
   this cuts a set of ground subtrees, since multiple
   copies can survive. Apply (L). The characterization
   by loss with head retained gives exactly the claimed
   reading at the child. Local projection steps have
   this property directly.
2. **Pruning without losing success.** Suppose one cuts
   ground subtrees to b in the normalized arguments and
   the application still succeeds with the dark head.
   The trimmed quiet vector can be kept, but the list
   of shifted tests may have to change.

For 2, take a met move on the pruned tuple. Its positive
tests held on the original tuple as well. All met moves
there follow the very same path in the normalized
argument, by [uniqueness of its two endpoints](retry.md#2-the-projection-is-intrinsic-to-the-call).
Briefly, erasing all g's except the quiet path's g
preserves that test and every shifted positive. So this
g has to be the survivor in the application. Under this
g, give the different occurrences of x separate binders
and use a fresh rigid head accepting that larger argument.
Identifying the binders restores the original answer
without deleting any rigid head. The head returns one
particular binder. Keeping x only at the quiet endpoint
still meets the move, so this is the returned binder.
This proves uniqueness even when the normalized tree
has many copies. A surviving quiet path after the cuts
is the same path before them. Both trims therefore
agree. Take the new shifted tests, or all shifted
positives of the pruned arguments. The same proof works
for deleting a collection of written sites before
normalizing. Leave their unary tags free first.

### Moving a set of sites

Use the [moving rule](sites.md#2-marking-and-moving-a-set-of-requests-inside).
For any nonempty proper sublist T of Q consider these
two problems at the current cut.

* D solves T before and R inside.
* B has an extra unary u. It solves the other before
  requests with u missed, R with u a hit and, for
  every a in T, an inside test on dₐ with the old
  quiet locals and u a hit.

Say a move is possible if both problems have answers.
On substituting `λz.D` for u in B we have a solution.
Indeed on T the new successful inside test can substitute
g I for its pin and restore the erased globals. On R
the replacement hits and on the other requests it
dominates a miss.

A sufficient reason for such a move is a set of disjoint
written ground sites whose before readers together are
precisely T, each reading at least one such site early.
The original body works for D. Replace the sites by
`u b` for B. On dₐ the first early tag now returns p,
by substitution in the conversion, and R can only
improve. Conversely, given answers D and B we may take
each u-application in B to be `u b`, since u is always
constant in these tests. The inserted copies of D are
then disjoint sites. No other before request reads any
of them, since its test already succeeded with u missed.
Each a in T reaches one early. Its erased test could
obtain p only from u. Marking these copies and restoring
does not change the early reading. This converse will
let us recognize the place to move after pruning.

## 3. A count for arbitrary readings of older variables

For a written solution at a cut, now test it quite
independently of Q and R. Give every global occurrence
an arbitrary typed supply over b alone. Give each
**older** local one quiet value, the same at all its
occurrences. Distinguish the written ground applications
of the older branching locals by unary tags. A reading
is the resulting word on b. New slots bound in the
solution are not older at this cut.

For two such readings count the number of **distinct
older variables** f with the following property.

* At least one and the same written occurrence of f
  is read in both, and the two values of f project to
  different children.

Say the solution has width at most w here if this
number is at most w for every two readings. This
counts neither all uses of f nor the number of local
returns. The two actual before readings on any pair
are included by replacing g by `λv.v b` in their
supplies. This concatenates U and V without disturbing
the tags. The definition allows different arbitrary
supplies at different occurrences so it also covers
erased sites.

### Flat answers

A flat tree over the older variables, b and the
[fixed ground queries](cuts.md#1-a-fixed-finite-family-of-global-tests)
has width at most one. A query is an expression on
the globals and two **ground** holes. Under the test
of this section its expansion normalizes with the
holes still free to b or one of them. Even if the
expansion has many copies of the holes, just one
can contribute. To see this, use separate ground
names at the copies first. Thus every reading follows
one path of the flat tree. After a shared opposed
choice the paths enter disjoint subtrees. This remains
true for tags put at written sites **after** expansion.
Every solvable inside-only list has a flat answer by
[inside synthesis](cuts.md#2-a-finite-obstruction),
using the projection decision based on Padovani's
cellularization. All inside data and assignments here
are finite on the particular cut.

### Changing the older variables at entry

Let M be successful. Suppose at most p older branching
variables have a shared opposed site on the **actual**
before list Q. Keep these variables. For every other
older branching variable f, at each occurrence choose
the unique direction j used by before readers there,
arbitrarily if there are none. Use one common flat
answer A to R at this cut. It exists since M solves R.
With no rows take b. Change the application to

```text
f A ... A Nⱼ A ... A                                      (2)
```

where Nⱼ is the changed selected child. Do this on
the old body, without changing the inserted copies
of A. This transformation keeps success. On Q it only
alters branches never read, as can be seen by setting
their tags constantly b first. On R each new alternative
gives the greatest ground result p. Importantly A is
in the context **at entry**, independently of all
later binders.

The resulting raw term has width at most **p + 2**
under the arbitrary readings above. Here are the
details, including what happens under duplication.

* Count the p retained variables in full. At an
  application (2) with a shared opposed choice one
  of the two readings must go to a copy of A. Call
  this a mismatch. There can be only one mismatch
  read in each reading. With the fixed older values
  and supplies, such an application with its tag
  reduces to a closed word of tags on b, independently
  of the intervening binders. If used, it ends the
  word apart from the tags in that copy of A. This
  can also be seen by replacing each such application
  by a separate ground name first. A ground result
  can end in just one such name. For nested mismatches
  use the outermost ones, which discard their other
  children.
* A shared opposed site **inside** an inserted A
  requires both readings to enter the same written
  copy. They then used the same mismatching arm in
  (2). Neither reading can have any other mismatch,
  so the preceding bullet contributes no shared
  opposed site. In this copy of A there is at most
  one by flatness.

If the two arms of (2) were both allowed to use
younger binders, the assertion about the last
mismatch would be false. Section 7 gives an example.
This change of M is for a raw existence proof. It
does not assume a bound on the size of A.

### At one head

Suppose a body begins with a global y and each child
has width at most w, including its fresh slots among
the older variables of that child. Then the body has
width at most K² w.

Indeed in each of the two readings every tag read
from an argument can be seen on **some** quiet
assignment in that argument. Normalize the arguments
with their slots free. Give each surviving copy its
own tag temporarily. Set the chosen tag constantly p
and all the others to identity. The application gives
p. If no quiet test in that argument saw the tag,
all arguments would be safe, where safety is b at
ground and preservation of safety on denotable
arguments at arrows. Safe slots are precisely
projections and misses. The supplied head over b
preserves safety by induction. This contradicts the
p result. Undo the temporary names. This is the
[single-tag part of the path proof](sites.md#5-counting-the-charges).
There are at most K choices per reading. A common
written site is in a single child, so each pair of
choices covering it counts at most w distinct
variables there. Sum the bounds. No path assumption
is used on the supply.

At a local head the analogous bound is `max(1,w)`.
Either the readings enter the same child or they
have no common site below that head. At a moving
step using `B[u := λz.D]` in the form of section 2,
the bound is the sum of those for B and D. For
sites in B use u missed. Entering a copy of D
gives a closed tag word on b under the arbitrary
test, so the reading of B is the one with u missed,
followed possibly by the word in one copy of D.
Sites in two different inserted copies cannot be
shared. Thus even unrestricted use of u costs only
one bound for D. These calculations on the raw
terms require no restriction on the future number
of before or inside readings.

## 4. First induction, choosing a different answer

We prove that a solvable cut with n before requests
has **some** successful raw answer of width at most
Wₙ. Induct on n. At zero use a flat solution. For
n positive take any successful written body.

### Stop at the first loss

Follow a path in the body with all n requests. At
each cut use the following priorities for this
existence proof.

1. If a move of section 2 is possible for any T,
   stop. This refers to existence of the two smaller
   answers, independently of the current body.
2. Otherwise take the head of the body. At a local
   use the given entries. At a global use the
   choices of section 2, including trimming. If
   every child receives fewer than n before
   requests, stop at this head.
3. Otherwise continue into the unique child receiving
   all n. The other children need inside tests only.
   Retain the head, the tests and these children
   for reassembly. This part of the path is called
   the prefix. It may have length zero.

Use the [ordinary inside steps](sparse.md#2-the-finite-menu)
keeping the old local assignments on descent. One
may always take every positive inside test. Each
continuation goes to a proper subterm and b cannot
succeed before, so a stop is reached. The priorities
are not an algorithm testing unsolvability. Section 6
uses a different, finite search.

At the stop choose the smaller solutions anew, by
induction. For case 1 combine them by the moving
construction, keeping its disjoint sites. For case 2
use the same head and the new solutions of its
children. The head estimates of section 3 give a
raw solution here of width at most

```text
Eₙ = max(2,K²) Wₙ₋₁ .
```

This includes all slots of the prefix as older
variables. At a local split count the local head
itself when the two readings disagree. All the
chosen tests still suffice on reassembling the
prefix, so we obtain a successful raw body at
every cut of it. No preservation of the old
witness's sources inside the new solutions was
required.

### Which variables can still disagree?

Look at the reassembled prefix, at **any cut** of it,
including the stop. Suppose two before readers choose
different directions at a shared written use of an
already bound variable. Call this a conflict.

Strictly above the stop, readers of one of the
opposed arms cannot all be early. Otherwise that
one argument site would permit a move of section 2,
since its readers form a nonempty proper subset
of Q. Hence select two late-only readers on opposite
arms. The head itself is late only on both. They
are eligible by the entry assumption or by trimming
at the variable's binder. By (L) the same site is
read late only on these two requests all the way
down to the stop. This reasoning uses the dark
head and the tests retained in the prefix. Each
of these tests is still met. Erasures of siblings
cannot hide a new reading on a successful result,
by section 2.

Thus every variable in conflict **anywhere along
the prefix** occurs in conflict at the stop. There
the two readers may just be any opposed readers.
The reading pair can change when passing from an
original conflict to its two late-only witnesses.
There are at most `binom(n,2)` choices at the stop
and each gives at most Eₙ variables by width. All
the retained positions are in the very same chosen
body. Consequently at most Pₙ distinct variables
are involved altogether, including any introduced
in the prefix. Count variables by binder and
position in its block, with fresh names throughout.

At entry change the older variables as in (2).
They have at most Pₙ conflicts by variable and
therefore the new body has width at most Wₙ.
This proves the induction. It changes neither a
shared context nor the input constraints. The
replacement (2) at entry is used only to prove
the assertion promised to the next induction level.

## 5. Second induction, bounding promotions

Prove by induction on n that a solution can be
represented with at most dₙ **further** promotions
on each path. This statement is relative to the
variables already available. They may be old unary
names or a finite list at full arities. The total
number of full blocks in the resulting calculation
from the initial problem is bounded at the end.

With no before requests use inside synthesis.
Otherwise take the prefix and the new solution at
its stop **before the last change (2) at entry**
in section 4. At most Pₙ variable binders need
account for conflicts up to that stop. Promote the
whole new block at a global step in the prefix
if one of its slots has a conflict at its birth,
that is, in the reassembled continuing body just
below the binder. This costs at most Pₙ promotions.
We justify that no others in the prefix are needed.

### At a block with no conflict

Use the [per-occurrence substitution](sites.md#4-keeping-a-block-only-for-a-conflict-at-one-site).
At this cut let A be a common inside answer for the
current inside list of the continuing child **with
the raw block available**. There is one, since the
present child succeeds. Introduce unary names

```text
v_f,j = λz. f A ... A z A ... A                         (z at j).
```

For a fresh branching f at each written application
keep just the one arm j read on the current before
tests, or any arm if unread. Replace the head by
v_f,j on the changed j-th child. Pass a unary slot
itself. Pass a ground w as `λz.w` applied to b.

Before, promise identity on v_f,j where f projects
to j and a miss elsewhere. The implementations
dominate these entries also on shifting. Inside
use their actual entries. On a projecting f,
v_f,j passes j on agreement and hits on disagreement
because A hits. A hit or miss of f is retained.
Thus the new body still succeeds inside by a
pointwise improvement on the rows here. On each
current before request a changed application with
a wrong arm was unread on that request. It now
gives b. All other retained applications have the
same projection. The before hits and remaining tags
are unchanged.

The implementations are outside the continuing body.
This transformation does not insert new branching
sites into it or copy retained positions. The new
slot directions can differ **between written uses
of one variable**. No agreement is required between
before and inside projections.

### Following the reassembled prefix after a change

There is a point to check about the inside tests.
The argument just given uses A on the **current**
inside list. It makes no assertion that A would
hit on later shifts from before. Use the following
induction down the prefix.

* Keep the before continuations. At **each binding
  trim again on the reassembled arguments**. The
  former vectors still give met moves there by
  reassembly, but a projection formerly used could
  have become redundant in the new lower answer.
  Its removal is another cut, turning applications
  of this projection to b. It does not change the
  quiet success or its tags. On the new unary
  variables use the promises. For each before
  reading a replacement already made has the effect
  of a cut to b on mismatches and the old projection
  otherwise. Thus on specializing the older entries,
  the current before term is obtained from the old
  one by pruning. This holds through binders. To
  mark cuts before normalizing, tag the old results
  at the mismatch sites, leaving the heads of
  later blocks untouched.
* At a later global head in the prefix the hit with
  the same source child persists. The current cut
  still succeeds before. A pruning cannot introduce
  a new surviving g or change the surviving site,
  by the tag calculation. Darken the head and
  siblings as before. Apply fact 2 of section 2.
  The trim for the reassembled application, computed
  before the incoming cuts, still works with **new**
  shifted tests met by the changed arguments. It
  can only lose entries from the vector in section 4.
  On this quiet child the former result was pruned
  and still succeeds. Hence every surviving tag
  there is from the same old reading. In particular
  no later block gains a new conflict. A block for
  which we planned no promotion still needs none.
* At a local head continuing with all n, all take
  the same arm. If already replaced by a unary name,
  it passes on all n. Follow that child. On any
  current inside requests take met inside moves
  anew at each head. At every step all the required
  lists on the changed children therefore have
  witnesses. This argument needs no bound on the
  intermediate list lengths.

To spell out the pruning assertion, when a ground
application in the old term would have used a
different arm under the assigned old projection,
the promised unary on the kept arm now returns b.
No interpretation of a still free fresh slot is
changed. Deleting these applications commutes with
specializing older projections in a retained child.
The tagged normal form can be cut in several
positions or none. When it still gives g I it
keeps exactly the tags it read before among the
surviving sites. In particular a pruning above
some later head that **is** reached does not
alter this assertion for the continuing body
of that head. This proves the induction without
requiring preservation of the former list of
shifted hits.

### At the stop

If the stop was a local split, the opposed choices
are still read at its head. A retained unary could
not make that split. If it was a global, the same
source choices still give a strict loss on every
branch. Indeed on a head source darken the children
and use only their inside tests. On any remaining
continuation use fact 2 again. Pay at most one
promotion and apply induction to all the smaller
problems.

If it was a move, keep the tags around the inserted
copies of D from section 4. Their readers were
precisely T, with an early reading for every member.
The successive cuts preserve this on the before
tests. When a tagged root becomes a unary
application keep its tag around the result. Sites
lost altogether had no reader. The remaining sites
are disjoint and still allow a move by section 2,
also with the **new** inside list. In particular
one need not assert that the two old components
still work separately. Apply induction to the new
smaller problems. Their combination is one fixed
operation with a unary parameter.

In all cases we used at most Pₙ promotions on
the prefix and at most one at the stop, followed
by at most dₙ₋₁ on each resulting path. This
proves (1).

## 6. Effective return bound

Use the [finite library with unary names](colours.md#3-a-finite-list-of-operations-for-the-syntax)
and its [extension by bounded promotion](promote.md).
The first induction placed no syntactic bound on
flat answers. For the second induction include
the following shapes.

* A promoted node binds all its original slots.
  Other global steps with a continuing child give
  it just the unary names above. Include all possible
  choices of continuing child. At a local or a
  query use ordinary ground branches.
* For the fresh A and for side children use inside
  synthesis. In a fixed implementation it needs
  only a bounded number of heads apart from words
  of older unary names. Indeed ignore these names
  while counting distinct inside assignments. A
  needed branching test or ground query strictly
  reduces that count in each child. An older
  unary can only reduce it or leave it unchanged.
  The count is at most the inside pool size times
  the product of `arity + 2` over the full variables
  including any one fresh block. From the initial
  list there are at most d_q promoted blocks on
  a path. These shapes are therefore effective.
* For moving take `B[u := λz.D]` with two children.
  Count promotions separately on each path before
  expanding this substitution.

The bounded calculation uses the word argument of
[the colour construction](colours.md#6-the-finite-calculation).
It tests actual terms. Every implementation can be
expanded, so there is no need to enforce the
nonconstructive priorities of section 4 in the
search. Sections 4 and 5 give coverage. In the pure
convention also check inhabitation of the original
unknown type, even on empty lists, and use the body
of an inhabitant to replace the spare under fresh
binders. For open substitution use the collapse of
extra atoms and closure by spares in the preparation.

On success print the expanded long answer. Let h
be its height in ground heads and m ≥ 1 bound the
total number of child tests per request across the
children in an [original move](tokens.md). Then

```text
(q+r) mʰ
```

bounds simultaneous local returns in a successful
derivation, where r is the initial inside count.
Use zero on rejection. Take maxima over the finite
preparation as appropriate. This is a computable
sufficient bound via a decision procedure, with no
efficiency claim.

## 7. Examples and finite checks

Write L and R for the two binary projections and
`K u = λz.u` with fresh z. This K in terms is
distinct from the number in (1). Put `Z = K b`,
`P = o → o → o`, `C = P → S → o`, `Y = C → o`.
Their type orders for P,C,Y are 2,3,4.

### Changing the example with the third request

Recall the [incomparable sites](late.md#6-why-keep-the-test-on-a-third-request).
Use globals `s,y : Y`, `r : S → o`, `v : S` and
a ground argument supplied with b. Take
`y c = c L (K (c R Z))` on all three rows.

```text
       s c           r d         v
a      c L Z         g d         I
a′     c R Z         g d         I
w      c L Z         d b         K (g I)
```

For n ≥ 1 use n nested `s (λwᵢ uᵢ.…)` calls,
then `r (λx.D₁(x))` where

```text
Dᵢ(x)     = y (λf h.f (wᵢ (h b) (h b)) Dᵢ₊₁(x))
Dₙ₊₁(x)  = v x .
```

All return g I. The two choices of wᵢ lead to
the same restart of y on R,Z. The sites wᵢ
are all read late only by a and a′ in opposite
directions. Their count n is unbounded even though
(L) holds and there is just one other request.
At r both a and a′ can go inside with x at p,
while w still needs its before continuation at x
missed. Here are valid smaller answers in that
child. Use A = x, a flat answer to the two inside
tests. On w keep the first arm of each wᵢ.
The new step is

```text
Dᵢ(x)     = y (λf h.f (wᵢ (h b) x) Dᵢ₊₁(x)).
```

Now on a′ the **first** wᵢ returns x and no
later one is read. On a and w all n are still
read. All three answers are unchanged. Only one
wᵢ still has a shared opposed site on these
readings. The original other arm `h b` used a
younger variable, so using it as the replacement
would not give the count. This example illustrates
the change of witness at a decrease. The construction
might find an earlier move and the list also has the
short solution `r v`.

### Two last mismatches really can occur

In a cut with old binary u,v, consider

```text
y (λf h.f (u (h b) b) (v b (h b))).
```

These are forms (2) with b as backup. On
`y c = c L (K (c R Z))` and u,v both L the
tag order is u,v. On `y c = c R (K (c L Z))`
and u,v both R it is v,u. Both sites are shared
and opposed. The mismatch ends one reading at v,
the other at u. This tests the arbitrary readings
of section 3, independently of a list of successes.

### Reproduction

From the repository root run

```sh
python3 -B experiments/closed_children_overnight/j_five/older.py
```

The [script](older.py) checks all 20,246 entries
of the [binary and unary comparison](late.py) in
which the cut and original application both hit,
counting the listed moves and table triples as there.
The trimmed quiet vector persists in every case.
In 468 the **former shifted list** has a lost
test. The check verifies sufficiency against all
45 before values after recalculating the list.
This includes supplies failing (L), since the
pruning fact itself needs no (L). As a control,
keeping an untrimmed quiet vector can be insufficient
even with all the new shifted positives. There are
80 such entries, all at supplies failing (L).
The proof uses the trim throughout and does not
require a converse for the untrimmed vectors.

The typed checks include 36 tagged successes, 126
deletions and 12 packed products at J for the
three-row example through n = 6. They include
44 tests for moving two sites under binders.
On the fixed repeated y of the example, the
script also compares all pairs of quiet assignments
through n = 5, before and after changing the other
arm to a ground spare. Across 726 readings and
132,858 ordered pairs the maximum at each n drops
from n to one, or stays one at n = 1. It separately
checks the two reversed orders above.

With K = 6 and q = 3, (1) gives W₃ = 7,994 and
d₃ = 8,067. These are overestimates for a general
construction. The [three-input argument](three_inputs.md)
already handles three erasures without any condition
on reads. The gain here is allowing arbitrarily
many requests and erasures under (L).
