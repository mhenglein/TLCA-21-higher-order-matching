# Two branching slots in one argument

**Draft ordinary theorem.** For the fixed target
`J = λg.g (λx.x)` at order five take at most two before
requests and any number of inside requests. Allow each
global binding a branching slot to take one callback,
of either of these forms.

* One branching slot, with any number of unary and ground
  slots, as in [the earlier result](duo.md).
* **Two branching slots, with no other slots.** Their
  arities can be different and arbitrarily large.

The other globals can have several arguments. No restriction
on the supplies is needed. There is a computable sufficient
bound on simultaneous local returns. The theorem includes
the [two-slot obstruction](duo.md#6-examples-and-checks).
Section 7 extends the criterion for longer lists.

The new case has a shared early choice at f and different
late choices at r. The earlier rule could miss a required
return through another arm of f. We allow that return.
At f use the same arm before, but let the other arms
answer separately inside. At r a **fresh constant acts
before the stored selector**. Otherwise a stored miss can
lose a fresh hit. The proof of reuse on other inside inputs
depends on which of f and r is read first.

This argument uses [preparation](rows.md),
[sparse moves](sparse.md), [restarts](retry.md),
[the moving rule](sites.md), [the double call](ray.md),
[inside synthesis](cuts.md) and the [finite calculation
with boundedly many retained blocks](promote.md). It is
for review. It has no Lean verification or independent
review. Arbitrary slot lists remain open here.

## 1. Conventions and reduction to the new case

Use the single atom o of order one. An arrow has order the
maximum of one plus its domain order and its range order.
Use long forms, αβη equality and simultaneous capture-free
substitution. Put `I = λx:o.x`, `g : (o → o) → o`,
`Pᵤ = oᵘ → o` and `b : o` for a spare. The target J has
order four. For one unknown of order at most five, seek
a single ground body in its leading parameters, called
globals, and b. It cannot write g or the pin p. Before
the supplied globals use b,g and we require `g I`.
Inside they use b,p and we require p. The shift of a
before input replaces g by `λv.b`, giving its dark input.
Use the [finite alternatives for repeated and nested
occurrences](rows.md#3-removing-nesting-from-the-input)
and [open and pure conventions](uniform.md#1-scope-and-the-spare).

A local slot at an application has a projection Πᵢ or a
constant miss D on a quiet before test. Inside also allow
the constant hit H at p. D is least. H is greatest
inside. The [positive order](rows.md#1-terms-and-levels)
preserves hits under substitution, including on shifting
before values. A sufficient list for an inside y means
that every callback hitting on those tests makes y hit.
In particular one can take all minimal positive tests
of a callback on which y succeeds. We sometimes use an
artificial callback for this purpose.

Follow the [two-request proof](duo.md#2-the-local-alternative).
For a head supplying the surviving g on some request allow
a promotion, retaining the whole block of slots. That
request stops with only shifted tests. Otherwise darken
this head on each before request, restoring it at the end.
For the new case write

```text
C = Pₛ → Pₜ → o           y : C → o             s,t ≥ 2 .
```

A before hit at `y c` then has a sufficient move met by c
with one quiet test δ and some tests after shifting. Follow
δ in the long callback with its slots free. A first visit
under g is a late choice. A visit before g counts as early,
even if repeated later. Choose any such met move on each
request.

1. If at each slot all its late choices agree, restart on
   the other directions at both slots. This uses unary
   interfaces only. Copies made by a restart have smaller
   original global depth than the application.
2. If all visits are late, use [storage along a path](ray.md).
   The paths **to** g are empty, so the erased callbacks
   on the before data are b. There is no required shift.
3. Otherwise call a slot with opposite late choices r,
   exchanging the argument names as necessary. Both
   requests first use r under g. The other slot f is
   early on at least one. If its early direction is not
   used by the other request, keep this block and apply
   [the moving rule](duo.md#5-a-test-for-larger-lists)
   at an early written use of that arm. Both resulting
   searches have fewer before requests. Otherwise the
   before tests have the form

```text
δₐ = (Πⱼ, Πᵢₐ)                  j shared by the two requests.
```

We handle this last case below. It allows the second
request to use f only under g.

## 2. The term

At a first placement use `y (λF R.y (λf r.N))` and
keep the pair F,R at its actual types. At a repeat
use just `y (λf r.N)` with that old pair. In the
recursive body, implement the two **written** slots by

```text
X = λz₁ ... zₛ. v zⱼ
Z = λw₁ ... wₜ. u (R (u₁ w₁) ... (uₜ wₜ))

u z  = r z ... z
uᵢ z = r A ... A z A ... A                      (z at i)
v z  = f W ... W (F L ... L z L ... L) W ... W   (both at j)
L    = R A ... A .
```

Here N applies the recursive abstraction to **unary**
v,u and the uᵢ. The expansion of X and Z within that
abstraction needs only these names and the old R.
Use fresh binders in all the formulas.

* A answers the existing inside rows of the parent.
  It can use the older parameters. It gives p there.
  On a newly shifted before row it gives b.
* W answers tests of the **original** c on the fresh
  pair. Impose every positive test of c on each current
  inside assignment, and every positive test of the
  shifted c on each current before assignment with the
  older quiet entries. On these lists c itself works.
  Synthesize W separately by [the inside decision](cuts.md#2-a-finite-obstruction)
  with f,r available. The construction needs no
  recursive copy of c. In particular W never has to
  produce the variable bound under g.

Both exist by the given successful body, using the older
implementations. If the lists are empty use b. For W one
can equivalently impose just the positive tests used below.
The lists do not depend on any future choices of N.

On two copies of a quiet δₐ the result is δₐ, regardless
of A and W, also on shifting. Write the old pair as
`α=(F,R)`, the fresh pair as `β=(f,r)`, using the same
letters for variables and entries. Inside the rules are
as follows.

* A fresh constant f gives that constant at X. At another
  projection than j it gives H whenever c hits on β.
  At j, F decides. A constant F gives itself. A projection
  to j passes the j-th arm. Another projection gives L.
  On existing inside rows L hits whenever R is nonmissing.
  On a new shift L hits when R is H.
* A fresh constant r gives that constant at Z, **even at
  R = D**. Otherwise use R. A constant R gives itself.
  Equal projections give that projection. Different
  projections give H on existing inside rows by A.

The expression `u` outside R is what lets a fresh hit
pass a saved miss. We never need A on a new shift for
the case of different projections at R and r.

## 3. The before requests and their own returns

Supply the older data and leave f,r free. With f late,
the first head is g. With f early, follow its j-th
branch to g. Before that g, a repeat of f takes the
same branch, and r does not occur on this path. On
the shift, after following j, this answer is b.
At another arm k every hit has to come from r,
since fixed globals and older entries are dark there
and the branch already fixes f. Reduce repeated visits
to a slot by taking the projection used at the first
visit on that path. A constant would already have
stopped that reading.

Thus with f early use the shifted tests

```text
S = {(H,D)} ∪ {(Πₖ,H) | k ≠ j and the erased arm k uses r}.
```

These are precisely the minimal inside positives of
the erased callback. They suffice with δₐ. With f late
use empty S. In particular the only off-direction
shift comes with **R or r a hit** at the corresponding
application. Keep this choice of S in the record for
the call.

When f is early the inside list

```text
Vₐ = S ∪ {(Πⱼ,D)}
```

is sufficient for the dark y. To see this, take c
in long form with the slots free. Keep just the
occurrence of g reached on the quiet hit. Erase
every other g head, obtaining a callback that still
passes δₐ and S. Now substitute `λv.p` for the surviving
g in this successful conversion. The resulting
callback has exactly the displayed minimal positives.
The selected g was reached by projections, and the
other arms still have their erased values.

**New shifts.** With old pair δₐ take the fresh
before move. On every fresh test of S the written
X gives H. This uses W for a different projection.
The shifted c hits on `(H,D)`. At placement, there
are also the outer shifts α in S. For each of
these take all β in Vₐ on the inner call. Again
X gives H. At `β=(Πⱼ,D)` this follows from F being
H or R being H at the old off-direction test.
Thus `(H,D)` always suffices as the written promise
on these new shifts. With f late no new shift is
needed. This proves both the outer and the inner
obligations at placement.

**Existing rows from this request.** Use the
[reserved groups](ray.md#4-the-invariant-at-a-cut).
Each has the dark globals of its before request.
No older written local takes different projections
there and on that request. At placement use Vₐ as
the old tests if f is early. At a repeat the saved
pair on this group is from Vₐ or δₐ. This includes
rows first shifted after placement.

When f is early the inside c of such a row is constant
p or starts with f, with a **constant** j-th branch.
Indeed normalize with the older locals and f,r free.
The path to g on the before assignment can be cut
earlier at an old constant, but no old projection
can send it elsewhere. The erased g gives b. A
constant b at the root could not succeed since the
dark y cannot supply p.

Use all actual positive tests of this inside c
for β. For a constant p there is no restriction
on X,Z. For an f root, a fresh H or a nonpreferred
projection gives H at X. At j the original branch
must be p. The saved pair from Vₐ or δₐ makes X
pass j or hit. Hence one can promise D for Z
throughout this group. There is no need to follow
a different projection at f in the written body.

With f late the inside c can only be constant p,
by the same comparison up to g with no fresh slots
on that path. At placement use the single old test
`(D,D)`. It suffices since y accepts the constant
p callback. The fresh test `(D,D)` still works with
any saved pair. Use written misses. Such an old
group may be empty. At the first shift into it
after placement the saved assignment is δₐ.

## 4. Inside groups reading f first

An ordinary group has one inside global input.
No two of its rows have opposite projections at an
older **written** local. For a fixed c all individual
callback trees are therefore prunings of one tree,
with cuts at b or p. Normalize leaving the older
locals free and follow the common projection wherever
one exists. In particular all nonconstant callbacks
have one common first slot. Constant p imposes no
constraint on the result of substituting X,Z.
A constant b can succeed only if y accepts every
callback. Then use an empty sufficient list for
the old call. If there are only constant p trees
use `(D,D)` at both calls.

Suppose the common first slot is f. Each such
inside tree in reduced form is

```text
f B₁ ... Bₛ           Bₖ = b, p, or r on leaves from {b,p}.
```

The following data depend just on this inside y.
Make an open probe with fresh unary labels aₖ
and ground names zₖₗ, all distinct.

```text
y (λf r.f (a₁ (r z₁₁ ... z₁ₜ)) ... (aₛ (r zₛ₁ ... zₛₜ))).
```

The result is a word on the labels ending at b,
p or one zₖₗ. Calculate it by normalization. If
the endpoint is zₖₗ then aₖ occurs in the word.
Otherwise setting aₖ constantly b could remove
every occurrence of that name from the expression
without changing the answer. Retain only the
first occurrence of each label. To evaluate at
any of these callback trees set each aₖ to
identity at an r node and to the corresponding
constant otherwise, using the actual ground
leaves at r nodes. A repeated label cannot
matter. This justifies the word even for a
supply that copies or re-enters its argument.

We give a sufficient list V for the old tests α.
At **each** α in it, for **each** successful c
in this group we give a sufficient fresh list.
All fresh tests here are actual positives of c.
The written X uses only projection j when it
projects. For Z we will use at most one projection
d across the entire group. Unneeded projections
can be weakened to D, as can any unneeded entries.

### The word ends at p or at a name zₖₗ

Take V from the minimal positives of the artificial
callback with an r node at every arm, with only
b leaves except for p in place of the named leaf
if there is one. The probe proves sufficiency.
These tests are

```text
(H,D),                (Πᵢ,H) for every i,
and (Πₖ,Πₗ) if the endpoint is zₖₗ.
```

Use d = l in the named case and any d otherwise.
Use all positives of c for β. For a nonconstant
c the fresh f cannot miss. Only `f=Πⱼ` needs a
check. If F hits or chooses another arm then X
hits, since in the latter case R is nonmissing.
Otherwise X takes j. Here R is H or Π_d, so
Z preserves each fresh constant and gives H or
Π_d at a fresh projection, giving H whenever
the projection differs from d. This preserves
the positive test of the j-th arm.

### The word ends at b

Every successful nonconstant c has a first
constant p in the word, with only r nodes before
it. In particular the word is nonempty. For a
position i form the callback which has `r b ... b`
at each preceding position, p at i and b on
every other arm. Its
minimal positive tests are

```text
(H,D),                (Πₖ,H) for preceding positions k,
(Πᵢ,D).
```

Positions in this display are the arm indices
in the word with repetitions removed. The list
is sufficient by the probe. For V choose i = j
if j occurs, otherwise choose the last position.
For the fresh list choose the position of the
first constant p in c. These are genuine positive
tests of c.

On a fresh projection different from j, W makes
X hit. If j is absent this covers every fresh
projection. If j occurs, at the preferred fresh
projection an old F different from Πⱼ either
hits or goes with R = H. Otherwise X takes j.
The fresh r is constant and therefore passes
unchanged to Z, **including a hit against a
stored miss**. This preserves every required
test. No projecting Z is needed.

## 5. Inside groups reading r first

Now apart from constant p the trees have an r
root. Use the probe

```text
y (λf r.r z₁ ... zₜ).
```

Its answer cannot be b. Setting every zᵢ to p
improves any r-rooted tree. At answer p use the
single test `(D,H)` both times. The fresh hit
gives H at Z. Otherwise the answer is some z_d.

Among **all** successful r-rooted trees for this y,
if any uses f in branch d take one such c₀. Otherwise
take any successful r-rooted tree. The chosen tree
need not occur in the group. Let V be its
minimal positive tests. Thus R is nonmissing,
and whenever R = Π_d and any tree in the group
uses f after d, F is nonmissing too.

* With R = H or R = Πᵢ for i different from d
  use fresh tests `(D,H)` and `(D,Π_d)`.
  They suffice by the probe with p only in
  position d. They need not hit on the particular
  c. The implemented Z hits on both, using A on
  a disagreement of projections. No requirement
  on W is used in this case.
* With R = Π_d use all positive tests of the
  current c. For an r root, Z hits or takes d
  on these tests. If it takes d then the fresh
  r was Π_d. When that arm of c is constant it
  must be p. Otherwise F is nonmissing. A fresh
  nonpreferred projection at f makes X hit by W,
  a hit stays a hit, and at j the old F passes j
  or gives a hit since R is nonmissing. A fresh
  miss at f would have failed the actual test.
  Again the positive test is preserved.

Thus only j at X and d at Z need be promised.
Constant p rows can use written misses in either
case. We record V and d, so that even when the
group changes at a later call, every α saved
from this V has the property just proved for the
new group whenever the record agrees.

## 6. Bound and decision

The [two descriptions of each local](ray.md#4-the-invariant-at-a-cut)
are important here. In the original body the entries
are written promises. In the new syntax use their
implementations on the actual stored variables and
unary names. On every row they must dominate the
promises, also on shifting a before row. The preceding
checks give the promises for a recursive call of the
original body. For example when X gives H and the
written callback starts with f, Z may be promised D.
When a fresh constant must hit despite a stored miss,
the actual value of u passes that hit. A and W are
chosen on the physical parameters, using existence
on the written entries and this dominance.

While the before set stays fixed, keep the ordinary
groups and one reserved group per before request.
Each ordinary group starts with its own inside
request. Inside descent retains all older entries.
At a first shift the older quiet entries are unchanged.
Sections 3–5 establish that the new written entries
still have at most one projection per slot in a group.
In a reserved group they agree with that request
where both project. Thus group membership persists.
In particular on a repeat a row has the old entry
it received at placement or the before entry δₐ
when shifted later. No new ordinary group is needed.

For a record use the global, before indices, slot
order, j, quiet vectors, early or late cases and
shift lists. For each ordinary group include its
choice of first slot, V, d if used, and the cases
of absence and constants. The possible data are
finite. The test set for any one pair is a subset
of a set of size `(s+2)(t+2)`. Count **all** such
records, including the [earlier path records](duo.md#3-why-storage-and-restarting-can-alternate)
at calls using that rule, to get an effective N.
Different rules use separate records.

At each new record apply the old call then the
fresh one. The fresh lists are sufficient for
each required old assignment, then the old lists
are sufficient. At a repeat, use just the fresh
call for the retained old assignment. Section 3
checks new shifts at both kinds of step. Recurse
only on the original body of c. For the auxiliaries
use [bounded inside syntax](colours.md#3-a-finite-list-of-operations-for-the-syntax),
with arbitrary words in older unary names. At
most the already saved pairs and the fixed slots
of this step enter these implementations in
addition to the initial globals and such words.
They fit the finite library for a bounded number
of promotions. In particular the arity of a
recursive parameter in the formula for v is one,
even though W can use r at its full arity.

Count one promotion per first record and at most
one more whenever the number of before requests
drops on a path. After the first loss all choices
can restart or stop. As in [the earlier
count](duo.md#4-the-count), `q+N` suffices for q
before requests with q at most two. Original
global depth decreases on continuing calls. A
move to two smaller problems decreases q, and
ordinary local steps descend the syntax. This
gives coverage of the bounded syntax. The
[finite calculation](promote.md#6-termination-and-scope)
checks actual terms, including any chosen
auxiliaries. It supplies the decision in the
other direction without relying on a successful
guess of why a record was made.

On rejection take zero. Otherwise print a
witness and expand the operations. For a closed
pure answer also check inhabitation of the original
type even on the empty list, filling b with the
body of a pure inhabitant under fresh binders.
The spare is least. For open witnesses use the
[closing reduction](rows.md#1-terms-and-levels).
Let h be the ground-head height after expansion
and long normalization. Let M ≥ 1 bound the
total number of child tests from one row of one
[original move](tokens.md). For r₀ initial inside
requests use

```text
(q+r₀) Mʰ
```

as a sufficient bound on all simultaneous rows,
hence on local returns. This counts the original
rules applied to the printed answer. Take a
finite maximum over preparations as needed.

## 7. A test on longer lists

Add a fourth option to the [larger-list test](duo.md#5-a-test-for-larger-lists).
Allow a single callback with exactly these two
slots when all before paths at this step use the
same j at f and **no request uses r before g**.
Here δₐ may assign r a miss if unused. No
opposition at r is required for this option.
All arguments work unchanged. The before
diagonal including a missed r is exact. The
only use of an old test δₐ on an existing row
from this request is at the preferred arm, where
section 3 did not require any value of R.
The count for larger lists is the one in the
earlier test with these extra records included.
This is a sufficient test only.


## 8. A fresh hit against a stored miss

Take two binary slots. Write L,R here for the
**projections** and `K₂(t)=λa b.t`, with fresh
binders. D is `K₂(b)` on the spare b. Let j be
right. Inside take

```text
y c = c R (K₂(c L D))
c f r = f p (r b b) .
```

Then `y c = p`. The probe of section 4 gives
the word right, left, ending in b. At storage
the sufficient list taken there includes `(R,D)`.
For the fresh call it includes `(R,H)`. At this
pair X passes the right arm. The formula for Z
gets a fresh H, even though the saved second
slot is D. Removing u would make Z a miss.
This is a loss at the selected test. The program
also checks failure of the full term without u.

For an example before, take i = 1,2 and

```text
yᵢ c = c L (K₂(c R Πᵢ))
eᵢ f r k l = f (r b b) (k (l b b) (g (λx.Bᵢ)))
B₁ = r (l x b) b                   B₂ = r b (l b x).
```

The term `λy e.y (λf r.y (λk l.e f r k l))`
has order five. Both calls can require the left
return, with right on the quiet path. The second
slots have opposite first uses under g. One saved
pair with two fresh calls suffices. The program
also uses a supply calling back under its own
ground binders and cases with both slots late.
Its implementations of A and W are direct witnesses
to the required positives, using the old callback.
The bounded search instead uses inside synthesis.

Run at the repository root with Python 3.9.6.

```sh
python3 -B experiments/closed_children_overnight/j_five/twoslots.py
```

The [script](twoslots.py) generates every word
of different arm indices with endpoint b, p
or a leaf at a visited arm. It does this
separately for both roots, allowing all those
word descriptions without a realizability
assumption. Sufficient lists are checked against
**all** reduced trees with that root. A test
giving H at the root and D elsewhere excludes
b and all trees of the other root. A constant
p callback succeeds whenever there is a success.
One preferred direction suffices up to uniformly
renaming f's arms.

| Arities | Word descriptions with a successful rooted tree | Old and fresh test comparisons | Losses on removing u |
|---|---:|---:|---:|
| 2,2 | 42 | 9,056 | 4 |
| 3,2 | 124 | 293,884 | 160 |
| 2,3 | 124 | 132,576 | 8 |

There are 8,192 typed checks of the two implemented
slots and 31 typed applications with two successive
calls, including negative controls. They compare
long normalization, a three-value observer and
direct head reduction. These finite checks exercise
the lemmas. They do not implement the interval
calculation or assert an unrestricted order-five bound.
