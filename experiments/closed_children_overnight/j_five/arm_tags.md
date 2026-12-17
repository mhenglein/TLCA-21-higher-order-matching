# Replaying a branch up to a marked position

**Draft theorem at J for [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).**
Take one branching slot f and arbitrarily many unary
slots in one callback. Two finite tests below give a
computable sufficient bound on simultaneous local returns
at order five. They allow a unary to be used before f on
one request, after f on another and first under g on a third.
There can be different second slots in the **same** arm,
and arbitrary numbers of visits to the callback.

Why count positions in an arm? On a new request the same
saved f may have to pass more unaries before the answer
appears. We save through the last position reached in the
first arm, even on requests that ended earlier. Some tests
in that longer list can fail on the old callback. A replay
with just one arm changed can still supply their answers.

The [24 supplies](#7-example-and-limit) combine real
transmission through another arm, changes of direction
after a unary prefix, opposing choices under g and a
missing direct probe. The rule here uses
two kinds of replies when projections differ. A further
example defeats this rule. This is an ordinary mathematical
argument with [bounded checks](arm_tags.py). The general
bound remains open here.

## 1. Setting

Take one input atom o of order one and arrow order
`max(1+domain order, range order)`. Use long normal forms,
αβη equality and simultaneous substitution avoiding capture.
All new variables, including those in separate copies of
a term, are fresh. Write

```text
S = o → o       I = λx.x         g : S → o       J = λg.g I
P = oⁿ → o      C = P → Sᵏ → o                   y : C → o .
```

Here n ≥ 2 and k ≥ 0. Powers denote lists of arguments.
C and g have order three. J and y have order four.
Abstracting over y gives order five.

Use the [finite preparation](rows.md#3-removing-nesting-from-the-input)
and [spare and closing conventions](uniform.md#1-scope-and-the-spare)
as in the [two-slot theorem](diagonal.md#1-conventions-and-the-two-tests).
A prepared list seeks one ground body in its parameters,
called globals, and a ground spare b. The body cannot
itself use g or the pin p. Convert initial tests inside to
before by replacing p with `g I`. Write q for the number of
before requests. Before we require `g I` on assignments over
b,g. Erasing g to `λv.b` gives a dark input over b. Inside
we require p with globals dark and older locals over b,p.
The preparation handles repeated and nested occurrences.
No use bound on a solution is assumed.

Each global binding a branching slot must take the displayed
form, with its own n,k, and pass the two tests of section 4.
As usual a ground slot may be made unary by supplying a
constant and reading it at b. Test after this change.
Other globals through order four may have several callbacks
with only unary and ground slots. One can also use the
separate [two-slot](diagonal.md) or [prefix](prefix_unaries.md)
construction at a different global, with its own records.

Write Y for a dark supply of y. If it is constant b it
cannot succeed. Otherwise it starts with its callback and
returns z on a callback constant at z. Work with
[positive comparisons](rows.md#1-terms-and-levels).
A slot takes a projection or a constant, D at b and H at
p inside. Write i for projection Πᵢ at f. A quiet vector has
only D and projections. A list of tests is sufficient for
Y at a given level if any callback meeting it gives a hit
under Y. Inside the positives of any successful callback
suffice. Before, a [sparse move](sparse.md) at a successful
Y c gives a quiet test δ on c, plus the inside positives
of its erasure. We can trim δ to the path through g to the
bound x. When a head itself supplies the surviving g,
only inside tests are needed for that request.

## 2. An arm and its word of positions

Call the unary slots r. Write U z for the composition of a
word U of those slots on z, outermost first. In a specialized
callback reduce repeats on each path. A constant ends the
reading and a later visit to a projection can take its
earlier arm. This includes visits under g. The reduction
preserves the tests above. Up to the first g or p, a
successful callback is either a unary word ending there,
or has shape

```text
U (f (V₁ z₁) ... (Vₙ zₙ)).                                 (1)
```

An end zᵢ can also be b. Each U Vᵢ has distinct letters.
Different Vᵢ can overlap. Use the following notation.

* A stop in U puts I before one letter and H at that letter.
  Unspecified entries, including f, are D.
* On reaching f put I on U. The f stop puts H at f.
  A stop on arm i puts i at f and stops in Vᵢ in the same
  way as above. An endpoint test there puts I on the whole
  word Vᵢ and i at f. Use D elsewhere.
* A test at a specified cut d in arm i uses the endpoint
  test on the first d letters of Vᵢ. Positions start at zero,
  just before the first letter. A stop at position d has H
  at letter d+1.

For an inside callback of shape (1) with b or p leaves,
its stops and its p endpoint tests generate all its
positives by monotonicity. This follows by following the
projections until the first constant. For U p use its
stops and the quiet tuple putting I just on U.

### Reading a supply

Put distinct **ground names** zᵢ at the ends of (1).
Put a distinct free **unary** tag around each suffix of
each Vᵢ, including its last, empty suffix. Thus the tag
(i,d) occurs before letter d+1 or at the end when
d = |Vᵢ|. Apply Y to this callback. The long normal
form is a word W of tags on b or one zᵢ. We retain
repetitions. Assigning I to a tag deletes it. Assigning
a constant at a ground term to a tag replaces the entire
suffix starting at its first occurrence in W by that term,
provided the term is independent of the tags. This follows
by substitution in the normal form. No evaluation order on
the written calls of Y is assumed.

A visit to (i,d) entails an earlier visit to every (i,e)
with e < d. One may cut at (i,e) to b in the written
callback. That removes (i,d), so it cannot have occurred
before the first (i,e) in W. This proof also treats copies.

When W is nonempty write h for its first arm. Then

```text
P(U)(a₁,...,aₙ) = Y (λf r. U (f a₁ ... aₙ)) = aₕ .        (2)
```

Indeed set all tags at zero to their respective constants.
If a successful reading needs an arm at all, W must be
nonempty. In particular a successful pruning that still
starts with U then f needs a p leaf in some arm.
Equation (2) gives the sufficient inside list of U stops,
the f stop and the test at (h,0). Also `Y (λf r.U z) = z`.
For the latter, use the hit in (2) on all p, then improve
the whole f application to p. With z free the answer is b
or z. These facts apply when U is empty too.

### An inside list that works for longer readings

Choose a nonempty word W and let d be the largest position
visited on h. Stop the word at its **first** (h,d).
Build a callback B by making that cut p. On each other
arm i keep just the letters visited **before that cut**,
with b at the end. More explicitly, if the largest earlier
visit on i is e, retain `min(e+1,|Vᵢ|)` letters. With no
earlier visit keep zero. Y B hits by the tag substitution.
An omitted suffix on another arm begins at an unvisited
tag, or its end name can be set to b. Write B also for its
sufficient list, consisting of

1. all U stops and the f stop,
2. all stops in the retained letters of every arm,
3. the test at (h,d).

This list also gives a before move by making the cut
`g I`, using the test at (h,d) as the quiet one and the
stops as shifts. Indeed the tagged substitution works
with this constant too. The sparse rule applies and the
only g is at that cut. We may use any initial segment of
W through a specified visit for this construction.

Now suppose several inside callbacks are obtained by
pruning (1) to b or p, including cuts before f. For
a successful one still reaching f, mark its actual cuts
by constants in W. The first marked tag must give p.
At an uncut end regard its terminal tag as marked.
Retain all letters visited before this first mark, up
to the length of the actual arm, and keep just the
one p at the mark. The same tag argument proves success.
Thus there is a sufficient list of **actual positives** β
for this callback. At h it asks for at most d identities,
possibly followed by H on letter d+1. A p cut on h
also uses at most d identities. This is why we shall
consult a fresh unary **before** a saved one.

For a successful shorter U′ p, with U′ a prefix of U,
use the list for U p from (2). Every test in that list
already hits on U′ p.

## 3. Extending a reading through g

On a before success with f before g, take a trimmed quiet
test δ. Suppose its arm is j. Erase other g leaves to b.
On that arm we can use

```text
Vⱼ (g (λx.T x)),
```

where U Vⱼ T has no repeated letter. In fact f has already
projected. Under g there is just a unary word to x after
reducing repeats. Keeping this path and the original erased
callback preserves the met move. The quiet vector is j with
I on U Vⱼ T. Write c⁻ for the erasure, which has the words
U,Vᵢ of (1) with b leaves.

Compute the word W⁺ of section 2 with T appended to Vⱼ.
It ends at zⱼ. Its initial part through the first visit
to (j,|Vⱼ|) records the reading up to g. Write W⁰ for
that part, including the indicated tag.

To justify both claims, put the tag (j,|Vⱼ|) just outside
g in the before term. The tags for the positions
beyond that cut are put below g after
the corresponding letters of T. If T is empty use only
the tag outside g at this cut. The tagged normal form
is a word on g applied to a lambda with a word on x,
since deleting the tags gives `g I`. The unique g is
immediately under that one tag. No other copy of this
tag can occur since it always has g just below it.
Putting `g := λv.v zⱼ` now gives exactly W⁺ on zⱼ.
Putting `g := λv.zⱼ` gives W⁰ on zⱼ. Other arms can
have distinct end names in these calculations. Setting
such names to b gave the tagged success, so none of
them survived.

A sufficient before list on c consists of δ, the stops
in U, the f stop and the stops in the letters of each
Vᵢ visited in W⁺. Here a visit to (i,e) with e < |Vᵢ|
counts letter e+1. Do not count T. To prove sufficiency
cut off the remaining letters on the other arms at b.
This changes no tagged answer, even below g. Apply the
sparse rule to the result with its single g and endpoint
x. Its trimmed quiet path is still δ and the shifted
positives are generated by exactly the stated stops.
Each of those shifts hits on c⁻.

If the before callback starts U then g, use its trimmed
quiet tuple δ and the stops of U instead. These are
all the shifts it needs. A successful `Y (λf r.U (g v))`
implies `Y (λf r.U z) = z` by substituting `λv.z` for g.

## 4. Two finite tests

Check each dark Y, and all the before successes of
section 3 with f before g. It suffices to enumerate
U,Vᵢ,j,T as above, with b off j. The preceding pruning
argument covers every other before success with that
shape. The first arm h is the same in W⁰ and W⁺.

**First test.** If j differs from h, the largest position
on h in W⁺ must already have been reached in W⁰.

Choose a saved before list as follows.

* If j=h take the actual list in section 3, including
  δ with the possible letters of T.
* Otherwise use B from W⁰, with h as the quiet arm.
  In particular all its stops hit on c⁻. The first
  test ensures that the fresh actual stops on h
  require at most d identities followed possibly by H.

**Second test.** For each ordered pair i,h with i ≠ h,
seek one ground term `Lᵢₕ(Y,c,R,b)`. It receives a supply
Y, a callback c, the saved unaries R and b. For this
test all data are inside. Require p in the following
two finite collections.

* In each saved before list above, take each stop α on
  i ≠ h. Give the term c⁻ and the unaries of α.
* Enumerate all shapes (1) with W nonempty and form
  B from the whole W. For **every** successful inside
  pruning c′ that still starts U then f, take each stop
  α of B on i ≠ h. Give the term c′ and the unaries of
  α, even if c′ itself misses on α.

One and the same term for the ordered pair must work
across all the dark supplies of this global. The choices
are independent between pairs. This is a finite list
of inside problems with fixed types, solvable by the
[projection-target calculation](cuts.md#1-a-fixed-finite-family-of-global-tests)
based on Padovani's cellularization. We need only positive
tests. One may also exhibit the terms directly. The actual
supplies can be chosen as representatives of the finite
tables of the preparation. The tagged calculations use
these fixed representatives. We require the tests on
those representatives. Soundness uses only success of
the reconstructed terms.

### A useful term for the second test

Write Kₙ a for the n-ary constant at a. Consider this
choice, with r local to the replay.

```text
Lᵢₕ = Y (λf r. c (Kₙ (f A₁ ... Aₙ)) r)
Aₗ  = c Πₗ r                                      l ≠ i
Aᵢ  = c Πᵢ (λz.R₁(r₁ z)) ... (λz.Rₖ(rₖ z)).
```

This always meets the second bullet. It also meets
the first whenever the requested off-arm letter was
visited **up to g**, in W⁰. To see this, c starts U
then f in the indicated cases. The call puts U above
f and once more on entering its arm. On the changed
arm all R on U are I. Repeating U has no effect on
any slot assignment. A constant would have stopped
already and projections pass both times. Likewise
one may drop repeated unary letters in each arm
before making this comparison, since the whole
composed unary is then repeated.

The result therefore puts the old R in front of
each corresponding letter on arm i alone. R gives
I before the selected position on that arm, then H.
In the common tree this is a p cut at the marked
position. Later changes on this arm have no effect
since the first H already stops it. The selected
position is visited before the cut defining B.
On the actual pruning, either a still earlier p
answers or this p does. An earlier b would contradict
success of the pruning. The identical reasoning
before erasure reaches any chosen position visited
before g. This explains why using just `c Πᵢ R` can
be too weak on a pruned callback.

In particular any dark Y where re-entries into c are
all constants ignoring their ground arguments passes
the first test and permits this replay. More precisely,
in the open long tree require each slot supplied to
c to be a literal projection, a constant at b or a
constant at another such c call with **no** outer
ground variable free. Once a surviving application
reaches g, all slots that transmit x have to be
literal projections. A constant cannot transmit x,
including a constant that restarts c. Thus no new
letter of a Vᵢ is visited after g. Capturing calls
are allowed by the two tests themselves.

## 5. The two calls

At the first placement of a record use

```text
y (λF R. y (λf r. main X s)).
```

Use separate callback holes main, test and sideₗ.
First fill them all with the original callback c.
On before requests we keep g in just one of those
holes, supply y dark and use the erasure in test.
Define

```text
P(a₁,...,aₙ) = y (λf r.test (Kₙ (f a₁ ... aₙ)) r)
Wₗ           = sideₗ Πₗ r
Gᵢₗ          = P(Lᵢₗ,..., Wₗ at i,...,Lᵢₗ)       i ≠ l
u z          = f z ... z
vᵢ z         = f Gᵢ₁ ... Gᵢ,ᵢ₋₁ z Gᵢ,ᵢ₊₁ ... Gᵢₙ
X x₁ ... xₙ  = u (F (v₁ x₁) ... (vₙ xₙ))
sₐ z         = rₐ (Rₐ z).
```

Use test as the callback of L. P uses its own fresh
binders. Where test starts U then f, P is exactly
P(U) of (2). The main body receives only unary data
u,vᵢ,sₐ from the fresh block. F is already in scope.

Call the saved and fresh vectors α and β. A constant
fresh f wins, followed by a constant F. Equal projections
pass their argument. When they differ, say saved i
and fresh l, only two cases will be needed.

* At i=h the fresh alternative Wₗ answers.
* At l=h the answer comes from Lᵢₕ.

Here the relevant test callback starts U then f.
When the body stops earlier on U the value of X
is immaterial. For unaries, the first hit of either
word on a common path answers if both have passed
up to it and the fresh unary there is H or I.

### Before rows

Use the saved before list of section 4 outside.
On its quiet tuple use the actual list of section 3
inside. For U followed by g use its own list twice.
On the two quiet tuples use main as the only source
of g except in the following case.

* If f is early and j differs from h then the fresh
  direction is j, the saved one h. Keep g in sideⱼ
  alone. U passes and X gives that alternative on
  exactly the quiet arguments. Even the erased main
  starts U then f. Thus the result is `g I`.
* Otherwise both quiet tuples are δ. Every required
  projection passes, also under g. No disagreement
  term is needed there.

At a fresh shift with saved tuple quiet, a stop on U
or f passes. A fresh projected arm other than h has
a positive fresh alternative, giving H at X. On h
the saved unaries pass up to the fresh hit. For j=h
they include all of Vₕ. In a switch this uses the
first test and the order `rₐ (Rₐ z)` when the stop
is on letter d+1. These are positives of the erased
main. In particular we can promise H at f whenever
the two projections differ, and only h when a
projection must be promised.

At a **saved** shift use sufficient inside tests β
of the fresh call, as follows.

1. At a stop in U use the list for U p. A fresh
   stop no later than the saved one answers. Otherwise
   the fresh copies pass until the saved hit.
2. At an f stop or an off-arm stop i ≠ h use the
   list for P(U). After U the fresh f hits or selects
   h. A saved f hit then suffices, or Lᵢₕ hits by
   the first bullet of the second test. Promise
   just the f stop in these cases.
3. At a stop in Vₕ, in a switch take the inside
   version of the saved B list. Otherwise use the
   list for the erased shape with its end on h
   made p. It is sufficient since putting
   `g := λv.p` in the single-g calculation gives
   that hit. All off-arm stops on these lists hit
   on the erased callback. At every such departure
   the fresh alternative thus answers. On h,
   the fresh endpoint passes up to the saved hit,
   or a fresh stop or the saved hit answers first.
   The main can be promised the earlier of the
   two stops. Again only h can be needed.

### Existing inside rows at placement

Use [compatible groups](ray.md#4-the-invariant-at-a-cut).
For a single dark input group, normalize the **written**
callback with older written locals still free. Choose
the common projecting direction of each old local
where one exists. Constants in a member just cut
this tree to b or p. Reduce repeated fresh slots
along paths. The successful callbacks in this group
are thus prunings of (1), with a common U and Vᵢ,
or are all prefixes of a unary word ending at p.
A before request has a reserved group of its own
on the erased input, compatible also with its quiet
older assignments. The common tree there includes
the before erasure as a pruning. Its path up to g
has no older miss, so agrees throughout with the
common tree. On other arms the before erasure
may have shorter words than the common tree.

Use the inside B list of the common tree for every
member at placement. If the group contains the
before erasure starting U then f, include that
shape when deciding whether f is reached, even
if every existing member stops earlier. The first
arm h comes from U alone. For a member stopping
at a prefix of U use the U p list fresh.
For a member still reaching f, reason as follows.

* At a saved U stop, an f hit or an off-arm i use
  1 and 2 above, now with the **second** bullet
  for L. These tests are allowed even when the
  saved vector itself misses on that member.
* At saved h use the sufficient list of actual
  positives for that member in section 2. It may
  have a p endpoint away from h. Every fresh
  disagreement again gives H by the positive
  fresh alternative. At h, earlier stops answer,
  or the saved identities pass through to the
  actual p endpoint or the fresh hit on letter
  d+1. This uses just the recorded prefix on h.

If all relevant paths stop before f, take the
longest U, using the before U if present. In a
reserved group starting U then g all existing
members must end at p by that point, since the
erased g is b. Use the list for U p on both
calls. It suffices by success on the longest
word or by the before calculation in section 3.
No f projection is promised on the inside rows.

### Splitting the before requests

The choice of source of g is separate for each
request. When those choices differ, regard the
double application as one fixed operation on the
callback holes. With y supplied, its order on the
holes is four. The [single-source argument](tokens.md#2-a-smaller-kind-of-move)
assigns each quiet test to its designated hole
because we proved success keeping g only there.
Shifted tests are met by the erasures. The inside
argument above handles existing rows too. All
children have fewer before requests. At this
step we may keep full slots in each child.

If all designate the same sideⱼ then every request
uses f before g in direction j. Use the simpler
[restart at j](retry.md#3-restarting-on-a-mismatch)
instead. Pass `λz.f W₁ ... z ... Wₙ`, with z at
j, and all unaries unmodified. The main body
uses this unary on its j-th child. At an inside
disagreement the restart at the actual direction
answers on the original tuple. Quiet before calls
use j. Only j is ever needed as a written projection
on any group, and the alternatives need only inside
solutions. This step requires no storage.

## 6. Reuse and termination

The remaining case has main designated throughout.
Keep F,R. At another occurrence of the same record
use just

```text
y (λf r. main X s).
```

Use a solution A of the **current parent inside
rows** in place of each L. This changes nothing
needed on a before row or its immediate fresh
shifts. Their saved vector is δ. On those rows
a disagreement after U has saved direction h
and takes the fresh alternative. At an existing
inside row with a different saved direction, A
hits. This supplies exactly the required answer
even when the current callback differs from
the one at placement.

Here are the details that allow finitely many records.

* In an interval of unchanged before set, number
  the ordinary groups at entry and reserve one
  group per before request. Preserve membership
  on inside descent. A new shift enters its
  originating reserved group. We have required
  agreement only of projections of the written
  variables. The implementation may improve these
  entries at the physical variables. In particular
  a p hit may replace a written projection inside.
  A later change of level uses the same older
  implementations, with the shifted assignments.
* Record y, the before indices, their shapes with
  quiet vectors, and per group its common shape,
  the choice of list B or unary path, or absence.
  Include the before path in a reserved group even
  when empty. If it has no members yet, take that
  erasure alone for the shape. These data, including
  the word choices, are finite. We can record the
  entire reduced shape on fresh slots. Neither the
  old variables nor the number of rows in a group
  occur in a record.
* On a repeat every existing row descending from
  an existing row at placement still has a saved
  vector from the indicated list. A row shifted
  **at** placement also has a possible outer shift
  of its before request. At any later shift it
  inherits the saved quiet vector of that request.
  For U then g all these have a U stop or I
  throughout U. For U then f, the before path
  uses j=h. Thus in the reserved common tree the
  largest position on h is exactly |Vₕ| of the
  before call. Indeed the common tree reaches its
  erased g on that arm, and the reading reached
  this end before erasure. More explicitly, the
  tag word up to that cut is preserved on extending
  other branches past old misses, since no such
  miss was visited. Hence a quiet saved δ passes
  all required letters on h. An outer shift on h
  is a stop there. Other outer shifts require
  only U, the f hit or A as just explained.
  So the placement proof for existing rows
  applies on every repeat. The only written
  projection needed at f in each group reaching
  f is h. Its value may differ across groups.
* Use [inside synthesis](cuts.md#2-a-finite-obstruction)
  for A and the supplementary terms. In particular
  require the mismatch reply on every designated
  inside test, including the shifts. The displayed
  expressions with original callbacks and older
  implementations witness existence by monotonicity.
  A mismatch reply used only inside need supply
  just p on those assignments. The guards may be
  synthesized as whole ground terms after fixing
  the two indices. No syntax test of a callback is
  needed during evaluation. At a split the fixed
  operation itself has the indicated callback holes.
  For the placement without a split the outer
  application binds a full block. Each fresh step
  then passes only u,vᵢ,sₐ. With a fixed bound on
  saved blocks the [inside terms have bounded shapes
  apart from words of old unary names](colours.md#3-a-finite-list-of-operations-for-the-syntax).
  Their only extra branching inputs beyond the
  saved blocks are the one fresh block. Consequently
  all these uses are covered by the finite library.

As in [the pair count](diagonal.md#7-the-bound) use
induction on before count and written size for
coverage. At a global whose head supplies a g, or
at a split of designated holes, keep a block and
decrease the before count in every child. For local
heads dispatch projecting rows and discharge hits.
Other unchanged-count descents are on proper written
subterms. Unary-only blocks need no storage. New
groups after a strict loss can be obtained by
refining the previous ordinary and reserved groups,
and new shifts, by the one full written block.
Let B₀ ≥ 1 bound the number of assignments per such
block, using products of arities plus two, with
the addition taken in each factor. Use the counts

```text
c₀ = 0                  cᵢ₊₁ = B₀ (cᵢ + 2q).
```

Count all records on c_q ordinary numbers and q
reserved numbers, say N possibilities. A sufficient
number of promotions on each path is

```text
q + (q+1) N .
```

This is computed before choosing the size of the
inside library. Run [bounded promotion](promote.md#6-termination-and-scope)
and the [word calculation](colours.md#6-the-finite-calculation).
These test actual terms in the resulting syntax.
On acceptance print a witness, expand definitions,
undo padding and use the original spare and pure
inhabitation conventions before normalizing. For pure
solutions also test every original unknown type for
inhabitation, even on an empty list. The search is
sound by expansion and complete by the construction.

Take zero on rejection. Otherwise let e be the long
ground-head height of the resulting witness and M ≥ 1
the maximum total child count from a single row in
the [original moves](tokens.md). The resulting computable
sufficient bound on simultaneous local returns is

```text
q Mᵉ .
```

This counts all descendant rows, including the ones
that are still before. Take maxima over preparation
alternatives and add for lists kept in parallel.

## 7. Example and limit

Take a binary f with arms L and R, and unaries r,t.
Use K for the unary constant constructor. Use D
at the argument's own arity. The following 24
supplies pass the tests together.

```text
12    c v                                    v any quiet triple
 6    c D (K (c i I a)) D                    i = D,L,R   a = D,I
 1    c D (K (c R I (K (c L I I)))) D
 4    c R (eₐ (K (c L (eₖ (K (c R I I))))))   a,k ∈ {r,t}
 1    c L (λx.c R D (K x)) D .
```

In the fourth line eₐ supplies two arguments, D
except at the named unary. These are bodies of
Y on c. For h=R use the replay as the reply to
a saved L. For h=L use `saved_t b` as the reply
to a saved R.

The first four lines have no captured argument on
re-entry. In the first two lines at most one arm
can be used on a successful path. More precisely,
for the second line f cannot be used at the outer
invocation and only i can answer at the inner one.
In the third line the middle call can start on R
or can be bypassed by t in U. In the latter case
only the final L can be used. In the fourth line
the first arm is R if U is empty. A nonempty
U can force the second invocation first.
If its first letter is not k
the second invocation misses before reaching f.
If it is k the third invocation comes first and
uses R. Thus no reply to a saved R against h=L
is needed in these four lines.

On the last line, to reach f after a nonempty
U one would have to start with r. The inner
invocation then starts with r set to D, so there
is no arm visit. With U empty, h=L. A switch
can end on R only when the call there returns
the g itself. The inner slots are literals or
constants, so no further L position is needed
under g in that case. A visited stop on R needed
for a return to L has to be on t. Indeed the
other unary there is D, and t returns the
enclosing argument, ending the inner invocation.
Thus `saved_t b` suffices. For instance

```text
c f r t = f (g r) (t b)
```

gives `g I` on this supply. Cutting the right
arm to b preserves the head g but loses x even
though the quiet test (L,I,D) still succeeds.
This fails the [earlier read condition](older.md#hypothesis).
The replay of section 4 with the erased c gives
b too, since on L it reaches b before any r.
The second and first lines include the conflicting
late choices after r and directly, together with
the literal test `c D I D` that allows `g r`.
The [unary prefix criterion](prefix_unaries.md#1-conventions-and-the-word-tests)
therefore does not apply. To make the pair in
the read test eligible one can use the last line
with f at L and a literal supply at R.

Here is a reason for the replay on the other
orientation. In the fourth line take a=r, k=t.
Consider the common shape

```text
f (t z₁) (r z₂)
```

and the pruning `f b p`. Its value under the
supply is p. The shape reads R, L, R, and reaches
the end on R. The saved B list includes
(L,D,H). The pruning gives b there. The replay
still gives p as it stops already on R. A
second pruning that actually uses both letters
is `f (t b) (r p)`. The two can be obtained from
one written tree using older unary locals to cut
the arms. For example take `f (u (t b)) (v (r z))`
with u=D,v=H on the first row and u=v=I,z=p
on the second, with z an older ground name.

### Growth after a switch

Consider [the earlier supply](asymmetric.md#1-three-unary-requirements)

```text
Y c = c L (K (c R D (λx.c L I (K x)))) D
c f r t = f (r (t b)) (g t).
```

Here the answer is `g I`. The positions through
x on the extended word are

```text
(L,0) (R,0) (L,0) (L,1) (R,1).
```

The g cut is the first (R,0). Before it we saw
only position zero on L. Under g we have to
pass r on L to reach t. This violates the first
test. The problem is real for the displayed
implementation. Keep g only in side_R and
choose `saved_t b` against a saved R. The
double call gives `g (λx.g I)`. Indeed the
fresh call reaches the side on R and supplies
t by a further call on L with r=I and t=K x.
On that call the fresh r passes to the saved r,
which is a constant independent of x. It
cannot transmit x, whatever the older reply.
With the indicated reply this constant supplies
the inner `g I`. Reversing the priority on r
[works for a separate family](asymmetric.md).
This failure does not refute decidability.

## 8. Checks

From the repository root run

```sh
python3 -B experiments/closed_children_overnight/j_five/arm_tags.py
```

The [program](arm_tags.py) computes the words by typed
normalization with a separate unary variable at each
position. For the 24 supplies it checks 317 successful
before cases with one marked g after f and 2,356
successful inside prunings reaching f. It checks
sufficiency against the reduced callback tables,
592 fresh shifts and 19,379 comparisons at placement.
In 20 guard comparisons the saved test misses on
the actual pruning.

A separate check uses representatives of all 344
before and 150 inside callback values. It checks
11,856 original applications and all 1,621 successes
after the double call. Of these 31 use a designated
side. There are 18 comparisons at two or three visits
sharing a saved block and two products at J. Controls
check both failed replies and six losses after a
switch. The term checks use long normalization, the
three-value observer and head reduction. None of
these finite checks implements the general search
or constitutes a Lean verification.
