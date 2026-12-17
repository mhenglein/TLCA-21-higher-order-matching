# Saving a different choice for each set of inputs

**Ordinary theorem for review at J.** Consider prepared lists
with at most two erased before inputs. The initial inside
inputs may now form **two sets**, with no test between the
sets. Within each set their erasures cannot select opposite
holes. In particular the theorem allows **any two initial
inside inputs**. We impose two finite tests on calls, given
in section 1. There is a computable sufficient bound on
simultaneous local returns for this class.

Here is one family to which the tests apply. Put `P = o → o → o`
and `S = o → o`. Allow parameters through order four with
any number of arguments, subject to the following conditions.

* At most one argument binds a branching slot. That
  argument has type `P → S → o`. Other arguments can
  bind any numbers of unary and ground slots.
* At each before erasure, after fixing the other arguments
  and calling the indicated argument c, the parameter acts
  as `c d I` or as `c D (K (c d I))`. Here d can depend on
  the other arguments. It is a projection or D, the miss.
  I is identity and K makes a constant unary.
* On an initial inside input, allow `c d u` where u is
  fixed at I or D, with d arbitrary and again allowed to
  depend on the other arguments. A parameter with no
  branching slot has no test.

[Section 6](#6-a-selector-that-disappears-on-a-return)
gives an example where a global expression cannot
supply the choice required even on **one** of the two
sets. It also explains why simply keeping a variable with
its old promised values can fail.

The proof adds a second use for a retained block. Alongside
a written variable x keep separate expressions, one for
each set where x projects. If x projects on **any** row of
one input, its expression for that set must give that
projection or a hit on **every** row of that input. The
expressions may behave differently elsewhere. When later
arguments need x on both sets, a test on the *first*
branching slot lets us use x itself instead.

This extends the [argument using an earlier choice](common_need.md)
in a different direction from [saving just a prefix](short_save.md).
It relies on the previous ordinary lemmas linked below and
has [bounded checks](individual.py). This is a draft for
[issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).
It has no Lean verification or independent review. The
unrestricted return bound remains open.

## 1. Setting and tests

Use one atom o of order one and arrows of order
`max(1 + domain order, range order)`. Use long forms
modulo αβη, with simultaneous capture-free substitution
and fresh binders in copies. Put `g : S → o` and
`J = λg.g I` of order four. Use [finite preparation](rows.md#3-removing-nesting-from-the-input)
at unknown order at most five, including nested and repeated
occurrences. In a prepared list seek one body over the
parameters of the unknown (globals) and a spare b. It cannot
use g or the inside pin p directly. Use the [closing
and pure conventions](uniform.md#1-scope-and-the-spare).
A before request supplies the globals over b,g and wants
g I. Its erasure sets g to `λw.b`. An initial inside
input supplies them over b,p and wants p. Keep these
requests inside. Their erasures put b at p.

Group before requests by componentwise identical erasures
up to α in long form. Allow at most two classes, with dark
inputs d₁,d₂. Partition the indices t of the initial inside
inputs into at most two sets. Within each set require that
no ground expression over the globals, b and two ground
holes gives opposite holes on two of the **erased** tuples.
These finite positive tests use the [query decision](cuts.md#1-a-fixed-finite-family-of-global-tests),
based on the repository's projection result using Padovani's
cellularization. A required projection on dark data is exact,
since there is no p.

At a global y call its arguments callbacks. Each binds
a list of slots of types `oᵏ → o` with varying k ≥ 0.
A slot can miss (D, constant b), hit (H, constant p
inside) or project to one of its arms. It branches if
k ≥ 2. A quiet tuple has no hits. Use the [positive
order on denotable values](rows.md#1-terms-and-levels)
including the shift inside in comparisons before.
Write `Y_s(c)` for y with one callback c left open in
position i and all the others (siblings) supplied by s.

We recall the two finite checks used here. Neither
requires enumerating witnesses to the original matching
problem.

### Before. Can every unary slot transmit?

Take the [class quantifiers](first_difference.md#1-the-finite-test).
Consider any simultaneous successful uses of a dark head
with dark siblings, the two classes continuing in one
position i. Within a class use common siblings, a common
erased callback tree and a common met sufficient quiet
test δ together with the positives of the erasure. Trim
the quiet projections to the union of uses down to the
bound x of the surviving g. If possible do one of the
following first.

1. [Restart a slot](retry.md#5-what-remains-on-an-arbitrary-list)
   for which first uses **under g** do not require
   opposite directions.
2. [Remove a class](union_probe.md#3-removing-one-class)
   when a direction used before g is missing on the other
   trimmed quiet tuple.

For the first alternative repeat the tests on heads
in the finite library of such edits. One may fix an
editing order. When neither alternative applies and
branching slots remain, they are all in position i.
Each first occurs under g with opposed quiet directions
on the two classes. Write Wₐ for the word of unary
slots used up to g in the active callback on class a.
Take first readings. No other slot occurs up to g.

Require that δₐ can include **I on every unary slot**
of i. More precisely use the tuple obtained by adding
the missing identities, keeping the branching projections
and ground misses. Require it to be sufficient together
with the original shifted positives for the same partial
application. It is still met by the actual callback by
monotonicity. Use this enlarged tuple from now on.

One useful check for sufficiency is to form a callback
with Wₐ outside g and, under g, a single path to its bound
variable through all remaining positive slots in the
enlarged tuple. Use the proposed projections, b on all
other arms. If Y_s returns g I on this callback, its
[met sparse move](sparse.md#3-one-test-for-a-surviving-application)
must use the specified projections since each was read.
Its erasure is still `Wₐ b`. In the introductory family
the second kind of before application needs the unary
before g to require the branching projection under g.
In the first kind the actual tuple already has I. Thus
the check holds.

### Inside. Does the first probe suffice for later tags?

Use [condition 2 on the inside probes](common_need.md#1-finite-conditions)
at each such unresolved y,i on each initial inside input.
For clarity, for a path σ of distinct slots with directions,
write `Tσ(z)` for the callback following σ to z with p
on all other arms. Use U for a word of distinct unary
slots and f for a branching slot. Suppose σ begins with
U then f at j. At arbitrary denotable siblings s,s′ require

```text
Y_s(Tσ(z)) = z
Y_s′(λslots. U (f z₁ ... zₖ)) = zⱼ
    imply    Y_s′(Tσ(p)) = p .
```

The names here are free and distinct. In the introductory
family no further branching slot can be required after f.
A further unary slot that transmits in the first premise
is fixed at identity, so it still transmits. We do **not**
impose the earlier condition on bottom siblings or any
condition on which *proper subsets* of the inside inputs
admit fixed separating queries. The tests of this section
are finite by the [denotable tables](rows.md#2-computing-the-finite-data)
and the [bounded trees for the before test](first_difference.md#1-the-finite-test).
For a free hole one can test first with every hole b,
then with p at just the required one.

## 2. The extra invariant

Use [one common before move per class](probes.md#1-erasure-and-common-before-tests).
With fewer than two classes use [restart](retry.md).
If d₁,d₂ admit no separator use the [union theorem](union_probe.md).
Hence assume a global separating query exists.

If no branching slots remain after the edits, use
the ordinary descent with just unary parameters.
This costs no retained block and introduces no
branching promise. No tests on the inside probes
are needed in this case.

Use [written variables and their implementations](ray.md#4-the-invariant-at-a-cut).
Follow a successful written expression at the promised entries.
Terms on the physical variables dominate those entries.
Keep one ordinary group of rows per initial input t,
with two **sets** of groups as in section 1. A shift
from before creates a reserved row of its own class.
Keep the following properties until losing a before class.

* Each written branching variable has two opposed quiet
  projections. On ordinary rows of the same set all
  projections of a given written variable agree wherever
  present. Constants may differ. Reserved projections
  agree within their class and with the before assignment
  where it projects.
* For each written branching variable x and **each set**
  there is a second expression B for x over the physical
  variables. It has the same two prescribed projections
  on the dark before assignments. For every t in the
  set where **some current row** projects at x, the
  expression gives that projection or H on **all current
  rows of t**.

This second requirement need not give H on rows where
x itself hits. Thus B does not replace x in the recursive
body. It is used in probes and auxiliary calls only.
There is no requirement on B on a reserved row. One
can always use the global separator mapped to the two
required arms if there is no ordinary projection to meet.

The invariant is initially empty. It persists on reducing
the ordinary rows or appending assignments to them, since
no new ordinary input or parent assignment can arise.
The earlier entries do not change. A later shift adds
a reserved row with the quiet entries. Sibling arguments,
tests and auxiliary choices may be large in the existence
proof. The count in section 5 explains why none of these
choices has to be put in a finite record.

### Paths and older tags

Use the [ordinary step](short_save.md#at-a-global-step)
and the edits of section 1. At a loss of a class retain
the fresh block in each child. As there, assume no
older written branching variable is read before g in
the **parent**. Otherwise use the exclusive earlier
direction to remove its class already at the parent.
No such variable can occur on Wₐ either. For example,
erase the other g's and replace g in the active
callback by `λv.p`. The resulting parent hits even
when all older branching variables are D. A cut to b
above the endpoint on the unary path Wₐ would destroy
this hit. More directly, use [visibility of earlier
readings](visible.md#2-which-older-variables-remain-visible)
for the path to the surviving head. Each unary
ancestor of that head in its written callback persists
in any copy giving the head. This applies just as well
with the siblings supplied. In this argument one can
tag every old local by a unary operation on its result.

For each row i of t use the [named reading](short_save.md#the-path-for-one-row).
Keep the actual siblings of that row. If `Y_s(λslots.b)=p`
call it idle. Otherwise start at the empty path and read
the active callback c of that row. At a slot w after
ν ask for `Y_s(Tν(w z₁ ... zₖ))`. On name zⱼ extend
by w at j. On p finish **before** w. At b the original
success would be impossible. A p endpoint finishes the
path. Remove repeated slots by taking their earlier arms.
Write ρᵢ for this path. A row participates if its path
uses a branching slot.

By [the common reading proof](short_save.md#compatibility-across-inputs),
**within each set** the nonidle ρᵢ are prefixes of one
list. A named probe has a common answer and the same
set of old tags on all its named readings there. Indeed
supply common projections with unary tags on the older
variables, b under a ground tag. Different next slots,
different answers or a different tag set would give
a separating query between erased inputs of this set.
Tags on a named reading must all transmit there. It
suffices to compare rows whose probe is named. These
arguments use the **written** promises. The two sets
can have completely different paths.

For each t with a nonidle row let ρₜ be its longest
such list. Consider the older branching tags in the
siblings on the named probe `Y_s(Tρₜ(z)) = z`, taking
a row witnessing it. All shorter named probes have a
subset of these tags. Otherwise putting just an extra
tag constantly b loses even the shorter test at p,
while the longer test at p still hits. The longer
callback is below the shorter one at p. This
contradicts monotonicity on the common data for t.
The same proof works between an initial unary prefix
and the first branching test.

When t has a participant, write U,f,j for its initial
unaries and first branching entry. **Every older branching
tag of the longest named probe is read at the first
branching test.** Indeed on the common projections change
just an extra tag to D. The first test still gives zⱼ.
The longer probe would now give b even at p, contrary
to the inside test of section 1. The first test has the
same tags as `T_{U(f,j)}(z)` by setting all the other
names to p. Hence any tag needed for any named probe of
a set with participants is read on **every participating
row of that set**, including when it arose at a different
input with only a shorter unary reading. Here one uses the
common tags at that shorter probe and their containment in
the first test on a participating input.

## 3. Choosing the other arguments

If no row participates, use the global separator as the
choice between the two before arms at every new branching
slot. Otherwise, if some older branching x is read on
the first branching tests of **every set with a participant**,
use x as this choice. It projects on all participants by
section 2. Take the [direct replacement](common_need.md#4-realization-and-bound).
Namely, at each fresh slot h use its diagonal unary and
`vᵢ z = h E ... z ... E` with z at i. Here E solves the
inside rows at the parent. Under the diagonal use the
choice on the two corresponding v arguments. For x send
its two before arms to the corresponding arguments and
extra arms to the first. A fresh hit wins. At a required
projection the choice projects to the correct v or
gives a hit by mismatch. On a nonparticipating row one
can take [tests without branching projections](short_save.md#the-path-for-one-row).
Before and on a shift use δ and the unary stops.

Promise a written projection only when the choice
selected that same fresh direction. In that case the
second expression for the new h on this set is just
the second expression for x with its arms routed in
the same way. Its applicability follows because a row
projected at x on this t. It covers **every** such row
of t even if a different row is now reading h. This
establishes the extra invariant in the direct case.

### Preparing the outer call

In all other cases an older branching tag is needed
in the longest named probes on **at most one set**.
Otherwise there are two such sets, and section 2 gives
the direct case on all participating rows. Make new
siblings as follows.

* For each such older branching variable use its
  second expression for the set in question. For
  an unneeded one use the global separator with
  the two corresponding arms.
* Replace older unaries by I and older ground variables
  by b.

Call this partial application Y⁺. For each nonidle t
(meaning that at least one of its rows is nonidle)
we have, on every row of t,

```text
Y⁺(Tρₜ(p)) = p .
```

Indeed the chosen named reading on t forces every
consulted older branching variable to project there.
The second expression gives its direction or H on
every row. Unconsulted names can be changed arbitrarily.
To check this last point normalize the probe tree leaving
the older variables free. Keep all projections along
the named path first. The other entries do not matter.
Then improve some of these projections to H.

We need a little more. For a branching w in ρₜ, take
the prefix through w. Put p at its indicated endpoint.
The other arms can now be set arbitrarily to b or p.
The resulting probe still hits on every row. For
a rigorous check give the other arms **distinct**
names before supplying them with p. An output z
on the target path cannot have come from one of
these p's. Therefore with these names left free it
was z, and the same tags were read. Use the preceding
replacement proof at this shorter named probe.
When truncating the path one can also give the
subtree directly at the selected arm of w. This
observation concerns the ordinary t only.

On the dark before assignments Y⁺ has the same or
better siblings and accepts the move in section 1.
On earlier reserved rows of class a we have
`Y⁺(λslots.Wₐ p) = p`. Use the [reserved comparison](short_save.md#before-and-reserved-rows).
With the old branching variables all D the parent still
reaches p in place of g. The active argument is at most
`Wₐ p` on these diminished assignments. Raise old
unaries to I and put any values at old branching
variables in the siblings. This proves the assertion
without using a projection promise on a reserved row.

The new siblings can be chosen separately by [inside
synthesis](cuts.md#2-a-finite-obstruction), requiring all
the positive tests of their constructed values at the
ordinary and reserved rows and dark quiet assignments.
The [erased comparison](sparse.md#1-inside-observations-of-an-erased-argument)
gives the before implication. For the other-arm tests
use the positive requirements with b,p ground
assignments as above. Thus replacing a constructed
sibling by an improvement preserves all needed tests.
The actual inner siblings are separately implemented
from the original positive requirements throughout.

### An idle input and storage

If t has **only** idle rows it will disappear. In
this case one must ensure that changing the siblings
at the outer call cannot prevent that disappearance.
Here is a convention avoiding any assumption about
these rows.

Take a finite record of the head and position, classes,
δₐ,Wₐ and each longest ρₜ, with distinct markers for
absent and wholly idle inputs. At the first use write

```text
Y⁺(λF. Y(λh. M with h implemented using F,h)) .
```

Here M is the original active body and F,h denote
whole blocks. Use the original siblings in Y.
**If there is any wholly idle input**, add the
following outside this display. Apply Y to a callback
`λF′` with the displayed expression as its body.
In this case use the two retained blocks F,F′ together
as specified below. A wholly idle input gets no tests
of that outer callback since `Y(λslots.b)=p` there.
Thus no Y⁺ test is needed on it. Otherwise no extra
block is needed.

At ordinary rows take these tests on the retained
blocks, in outside-first order.

* At F′, when present, take no test at an idle row
  and the minimal positives of `Tρᵢ(p)` at other rows.
  These suffice by the actual named readings.
* At F take the minimal positives of `Tρₜ(p)`. These
  suffice by the outer sibling construction. When F′
  is present the Y⁺ test is independent of F′.

At a single slot of positive arity define the saved
operation R to be F if F′ is absent. If F′ is present
use

```text
R(z₁,...,zₖ) = F (v′₁ z₁) ... (v′ₖ zₖ)
v′ᵢ z = F′ E ... E z E ... E                   (z at i).
```

Use again E solving the parent inside rows. Give
the recursive child the operation

```text
u z = h z ... z
vᵢ z = h E ... E z E ... E
X(z₁,...,zₖ) = u (R (v₁ z₁) ... (vₖ zₖ)) .
```

Only the unaries u,vᵢ are needed from the new h.
Take a fresh ground slot unchanged, by a constant
unary on b. On old inside rows X gives the fresh
constant first, then a saved constant, the common
projection when equal, H on disagreement.

Fix a nonidle row i. At the first departure of either
retained tuple from ρᵢ, both tuples are nonmissing
there. This follows because each meets the positive
test of a path extending ρᵢ. Up to that point R
transmits all indicated arms. At the departure R
hits or takes an off-path projection, including
when the two retained values are the same off-path
projection. If neither departs, R passes the whole
path. This is the only comparison needed for the
extra block.

Take the [fresh tests](short_save.md#ordinary-rows)
at the inner Y. If R follows ρᵢ take the minimal
positives of its endpoint callback, ending at p
or at the last unextended slot with b in every arm.
If R leaves at w after ν, take the positives for
`Tν(w p ... p)` with b just at R's off-path arm
if it has one. The original named answer at w
proves sufficiency. An earlier fresh departure
hits. A fresh H at w wins, and a fresh projection
there hits by R or a clash. At an unextended slot
a required fresh H suffices even with R missed.
At an idle row take no tests of the inner callback.
Promise only the path projections needed up to the
hit, any required hit and D elsewhere. Thus a
branching projection is promised only on its named
path. Different t within a set have compatible paths.

On the two before classes use their respective δ
throughout. At reserved rows use the [unary prefix
comparison](short_save.md#before-and-reserved-rows).
Explicitly, use the usual stops Sₐ (I on a strict
prefix of Wₐ then H, D elsewhere) at any new shift.
For an inner copy of Y or Y⁺ on the erased quiet
data after such a stop use Vₐ, those stops plus
the full word of passes, D elsewhere. At an older
reserved row use Vₐ at Y⁺. At each actual Y on
that row the callback is a prefix of Wₐ ending at
p or b. Take its minimal positive tests, stops or
the whole prefix in case of p. All the blocks thus
pass through the same prefix to a stop or the
required endpoint. The first H in any of them
suffices. This check includes a shift at the
outermost copy when F′ is present. No projection
of a branching slot or use of E is needed on these
inside rows.

On reuse take just the inner Y and the earlier F,
without F′. A record that lost a whole input cannot
repeat. A current ordinary row has the saved test for
its own t. A reserved row from the earlier placement
has Vₐ, and a later shift inherits the saved quiet
tuple. Thus the same comparisons work. The actual
siblings, the sources of their projections and the
expression M can change completely.

## 4. Obtaining the second expressions

This is where the full unary requirement enters.
Work at the first placement. Fix one of the two
sets and a branching slot w occurring on at least
one of its ρₜ. Consider **all** the t of this set
whose ρₜ contains w. Their paths have a common
prefix σ through w, with initial unary word U,
first branching slot f and specified directions.
Write j for the indicated direction of w. We need
a term selecting the before direction of w on
each dₐ and giving j or H on **every row** of
these t. This includes saved stops before f,
off-path projections at f and rows whose own
path never reached f.

### Separate tests for the two before directions

For each class a make a term `Dₐ(z₁,...,zₖ)` on the
k holes of w. Require only these tests.

* On the dark quiet assignment of a it selects
  `z_{δₐ(w)}`, using a projection index as subscript.
* On every indicated t it gives zⱼ or p.

There is no test on the other before class. Here
and below E solves the existing inside rows of the
parent. When using a term from this context under
F it is independent of F.

**If Wₐ is not a prefix of U**, it has a first new
letter l different from the next letter of U or
from f after U ends. Let V be the common initial
word. Apply the written M of this placement after
these replacements.

* Set older unaries to I. Give older ground and
  branching variables constant E.
* Put I at fresh slots in V, the constant at
  `z_{δₐ(w)}` at l, and constant E at every other
  slot.

At dₐ the word reaches l. No older branching
variable intervenes by section 2. On each t take
a witness of the named path. With its actual
older transmitting projections the tree reaches
the different letter. Setting old unaries to I
preserves the reading. Replacing all old branching
variables by constant E can only stop it earlier
at p. This argument applies to every row of t
because E gives p on all of them and the older
variables have otherwise been removed. Thus Dₐ
gives H there.

**If Wₐ is a prefix of U**, use the partial
application Y⁺ of this placement. Give it the
callback that follows the common path σ until
its end or the first disagreement with δₐ.

* At a disagreement, put `z_{δₐ(w)}` on the arm
  selected by δₐ and E on the arm specified by
  σ. Stop there.
* Without a disagreement put zⱼ at the endpoint.
  Here j is the before direction of w too.

At earlier branching slots put b on the unused
arms. Put b on other unspecified arms as well.
The quiet test follows Wₐ and then the indicated
before selections. It reaches the required hole
since all later unaries pass too. All the unary
stops on Wₐ are preserved. To see the exact
selection, put g I at the required hole and b
elsewhere and use the sufficient before move on
the dark application. Only the required hole
could have given that result.

At the indicated t put p at zⱼ, b at the other
holes. Along σ the callback reaches p, possibly
at the first disagreement via E. The shorter
probe observation of section 3 proves the hit,
also with b at the off-path arms. Hence the
required positive test holds on every row of t.

The two cases construct terms over the physical
context. In the second case one uses the **earlier
outer** siblings. The arrow comparisons require
only positive tests of the displayed applications.
A chosen realization of the siblings can improve
the answers. This is why the ordinary test allows
H as well as the intended projection.

### Selecting a test with the retained block

Use just F even when F′ is present. Denote by
`F[U]` the saved unary composition in U order.
Use the following operation for the second
expression of w on this set, abstracting its
k holes.

```text
F[U] (F_f (... D₁ at the first class's arm of f ...
                D₂ at the second class's arm of f ...)) .
```

Put E at all other arms. On each dark quiet tuple
every letter of U passes by the before test,
and F_f chooses that class's D. **The total
choice can work even when neither D works on
both classes.** On an ordinary row of any of the
indicated t, the saved α at F meets `Tρₜ(p)`.
It either hits on U or passes U and hits or
projects at f. At a projection, whichever D it
chooses has the required test, and E also hits.
This proves the extra invariant for w. In
particular the first branching slot supplies the
choice even for a **different**, later w.

Save this existence fact for the whole record,
including every named w. Every later use on a
row at t inherits both the old entries and
the positive comparison. A new projection of
w requires w on this same recorded ρₜ. It has
the same j. No second expression is needed
outside the sets where a projection is promised.

## 5. Counting

The actual implementation of a written variable
uses only fixed heads over globals and retained
blocks, and unboundedly many ordinary unary
parameters. The second expressions are used
to **prove existence** of sibling answers and
of further such expressions. In the printed
syntax synthesize the siblings by their positive
tests as in section 3. There is no copy of a
future recursive hole in its own implementation.
Inside answers, direct choices and these sibling
answers have [bounded shapes apart from older
unary words](colours.md#3-a-finite-list-of-operations-for-the-syntax).
Use [the unary factorization](outer_siblings.md#2-a-projection-with-a-unary-guard)
for any direct choice involving an older
implementation. These arguments treat a bounded
number of retained blocks as extra globals.

Let N be the finite number of records, allowing
every inconsistent combination as well. Enumerate
the finite library, positions, sets of two classes,
quiet assignments, words and paths without
repetitions, and the absence and idle markers.
The fixed partition needs no change. A sufficient
promotion budget per syntax path is

```text
2N + 2 .
```

Each first placement retains at most two blocks.
A repetition needs none. A strict loss of before
classes costs one per path, at most twice. A
one-slot edit decreases the [finite editing
measure](retry.md#5-what-remains-on-an-arbitrary-list).
At global descent the remaining original global
depth decreases. Replacements for the written
names are first-order on their arguments and do
not increase this depth. Local heads use ordinary
descent on syntax size. For a class move use
induction on the number of classes.

The [bounded promotion calculation](promote.md#6-termination-and-scope)
therefore decides the covered lists. Take zero
on rejection. Otherwise print an answer or use
fair enumeration after this decision. Expand
the terms, do any pure replacement, and normalize.
For h its ground-head height, q and r the original
before and inside counts and K ≥ 1 bounding the
number of [original tests per child per row](tokens.md#2-a-smaller-kind-of-move),
use `(q+r) K^h`. This bounds all simultaneous
local returns of some solution. Take finite
maxima over the covered prepared alternatives.

## 6. A selector that disappears on a return

Use `P = o → o → o`, `S = o → o` as above. L,R are
binary projections. Write D for misses at the
indicated types and K for unary constant formation.
Use three globals of respective orders 4,4,3.

```text
w : (P → S → S → o) → o
y : (P → S → o) → P → o
e : P → S → S → P → S → o

w (λx s v. y (λf u.e x s v f u) x)
```

Use A,B before and T,T′ inside. After abstracting
the globals the body has order five. Supply

```text
      w c                         y c d
A     c L I I                     c d I
B     c D D (K (c R I I))         c D (K (c d I))
T     c D (K (c L I D)) D         c d D
T′    c R D D                     c R D

      e x s v f u
A     g (λz.f (s (v (u z))) b)
B     v (u (g (λz.f b (s z))))
T     s (f p b)
T′    x b (f b p) .
```

Both before results are g I. On B the outer
application of c at w misses at x. It can reach the
invocation supplying R only through v. That call
supplies both unary
identities. At y the analogous passage uses u.
This proves the before test for w and y whenever
a branching projection first required under g
is present. For the inside test w has no sibling,
and y uses no transmitting unary on T,T′.
The erasures of T,T′ select opposite holes on
`y (λf u.f l r) L`. Use separate sets.

At T the outer s can call back with x at L.
At T′ the x and f choices are both R. Each
result is p. For a single inside answer E one
can use `e R I I q I` with
`q l r = y (λf u.f l r) L`. Take fresh variables
in the expression for q.

On the path at T the retained w tests include
the following two.

```text
          X     S     V
          D     H     D
          L     I     D
```

The first stops immediately at S. The second
continues to X. A direct use of the old x on
the first row can therefore be a miss. At y,
the named test `λf u.f l r` needs the sibling
on T but ignores it on T′. The real application
on the first row still succeeds because of s.
One cannot infer that the same sibling will
supply the desired **longer probe**.

Use the second expression of section 4 at w.
Here U is s, W₁ is empty, W₂ is v. Its two
arguments for holes l,r can be taken as

```text
D₁ = w (λx s v.s (x l E))
D₂ = y (λf u.e (K (K E)) (K E) (K r) f u) (K (K E))
B(l,r) = S (X D₁ D₂) .
```

On the dark quiet tuples B gives l,r respectively.
On T it hits at the first row and gives l at the
second. On an off-path saved R it gives p via D₂.
On T′ it **misses** at its actual saved S, which
is allowed because that input does not consult x
as a sibling at y. The construction uses B only
in the outer call of y, retaining the usual x
implementation at the inner one.

**There is no global replacement giving these
two quiet choices and a nonmiss on T.** Use the
[logical relation on triples](first_difference.md#5-a-limit-to-the-choice).
When all three ground answers differ from b,
require equality of the first two. Lift at arrows.
Use the erasures of A,B and the actual T.
For w the first two arguments to c on B miss
and the third argument on T misses. For y the
first argument to c on B misses and the second
on T misses. Each supplied tuple is therefore
related on arbitrary related arguments. A miss
at one coordinate stays a miss on every further
application. The erasure of e on A always misses.
The relation contains the shared b and holes,
so induction on terms excludes the proposed
answers. This also applies with T′ in place of T.
Thus the [fixed-query test on proper subsets](common_need.md#1-finite-conditions)
fails for y. This is a limit of that test, not
a lower bound on solutions.

### Checks and limits

Run `python3 -B individual.py` here. The [script](individual.py)
checks the original and doubled applications on all
four rows by typed normalization, a finite observer
and direct head reduction. It checks eleven open
tests, then a separate path from a binary to a
ternary slot on two quiet and seven saved tests.
Changing a before identity to a miss loses an answer
in that construction.

For the extra outer block it checks 55,968 comparisons
over 1,152 successful supply and callback pairs on
the binary and unary tables. It checks the required
fresh lists against all 24 possible callback replies.
With two unary slots, a binary and a ternary it
checks the two guard cases on 18,840 choices and
the saved result on 24,216 cases, including 11,616
where a later slot is absent. These are local checks.
They do not implement the unbounded diagram search.

The proof can fail to supply the second expressions
if some needed unary does not transmit on one
before class. A separate problem occurs when an
older variable is needed on one set at the first
branching test, and on the other set **only later**.
Then it need not project on every participating row.
See [the change at the later test](common_need.md#6-why-the-longer-path-is-tested).
With three sets a tag can be needed on two of
them without serving on the third. The choice in
section 3 no longer follows from the count alone.
