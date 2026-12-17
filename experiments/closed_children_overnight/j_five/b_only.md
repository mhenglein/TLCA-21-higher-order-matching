# A final argument needed only on B

**Order five at J. Draft for [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).**
The [linked trees proof](linked_trees.md) assumes that a
head needed on B has a head on A at every shared address
in a final argument. Here we remove this coverage condition.
The before forms, the main chain and the inside comparison
are still required. We use an additional **finite endpoint
test** on the continuing supplies. One sufficient condition
for it is that each inside call be bounded by using the
actual erased A assignments even at missing slots.

**Claim.** For the inputs of section 1 there is a computable
sufficient bound on simultaneous local returns, allowing
all witnesses. The final bodies under g and all their
inside versions may use their arguments arbitrarily.
This is ordinary mathematics for review. No unrestricted
bound, independent review or Lean verification is claimed.

The point of the extra test is that a successful inside
path need not run to the end of the desired B path.
We give a missing A head a provisional behavior for
the inside calculation. It can even be a constant hit.
That hit has to be checked at the **actual** supplied
operation. We never assume it is a projection on A.
All required projections on A are tracked separately.

## 1. Supplies and the endpoint test

Take [the exact inputs of the linked trees proof](linked_trees.md#1-setting)
**without condition 3**. Briefly, equality is αβη in
long forms with simultaneous capture-free substitution.
One atom o has order one and an arrow has order the
maximum of one plus its domain order and its range order.
At `J = λg.g (λv:o.v)`, of order four, two before inputs
A,B require g applied to the identity and the nonempty
finite inside list T requires p. The order-five unknown
can use the globals and b, with the
[usual convention for open or pure substitutions](uniform.md#1-scope-and-the-spare).
It cannot write g or p. Use D,H for constant b,p.

Each argument of a global takes a list of slots of
types `oⁿ → o`, n ≥ 0, and returns o. At each final F
the before body starts with `g (λv.… )`. For every
continuing Y with main callback c and links d, before
use the forms

```text
Y_A(c,d) = c (W₁(c,d)) … (Wₕ(c,d))
Y_B(c,d) = c (V₁(c,d)) … (Vₕ(c,d)) .
```

The W,V use only c,d,b and their binders. Keep
the comparison `Yₜ ≤ Y_A⁺` of that proof, where ⁺
changes the internal b's to p. Keep also the
requirement per slot s of Vₛ literally constant b
or some t where every hit of Yₜ has a passing c
test with D at s. Use the same inside decision,
free queries, common-erasure reduction and main
chain argument. In particular a solution P₀ on T
alone is necessary, and when T is free the earlier
decision applies. Below T is non-free.

Call a slot B-capable if `Vₛ(D,b′)` projects on some
dark tuple b′. Choose for each Y an upper call

```text
Ŷ(c,d) = c (U₁(d)) … (Uₕ(d)) .
```

To form Uₛ use Wₛ with c replaced by D or H.
Independently one can change any of its own b's
to p. Use **one** such choice for all t at this
Y. Require `Yₜ ≤ Ŷ` on inside arguments. This
holds for the choice with H and all b's raised,
by the original comparison. The extra requirement
is as follows.

Take any tuple d of reduced inside trees. Its
formal heads and leaves are addressed as in
[the word construction](linked_trees.md#2-computing-the-words).
Mark even p leaves with distinct unary guards.
Take any list of distinct slots

```text
s₁,…,sₗ, s
```

such that U of the first l slots projects and
Uₛ gives H, with s B-capable. Retain in d just
the nodes visited in obtaining these l projections
and this H. Cut to b elsewhere. Call the result d₀.
Compute visits by normalizing with the guards
free, then taking the letters on the way to
the selected hole or p. For the preceding list
of l slots use their projecting directions.

* Let C⁺ follow the list with p on every other
  arm, then apply s with p on **all** arms.
* Let C⁻ follow that list with b on every other
  arm, then apply s with b on **all** arms.

Require for all these tests and every t

```text
Yₜ(C⁺,d) hits   implies   Yₜ(C⁻,d₀) hits.                       (E)
```

This is finite, including the search for upper
calls. At each argument enumerate trees without
a repeated formal slot on a path. A previous
constant would have ended the path. At slots
use the projections, D and H. The
[substitution order](rows.md#1-terms-and-levels)
justifies testing on these representatives.

**When the endpoint comes from a link**, (E) is
automatic. Raise all unvisited subtrees to p
at their cuts. The displayed U paths still give
their holes or p. Now change the one visited
endpoint p to b. The earlier projections persist
and Uₛ gives D. Thus even Ŷ misses on C⁺.
The enlarged actual hit before this change had
to select this very endpoint, by giving the p
sources distinct names. We may set all other
argument p's to b. This gives (E). In particular
with `Uₛ(d) = Wₛ(D,d)` at B-capable slots, no
internal p is available there and every endpoint
test follows. One must still check domination.

## 2. Two trees and one extra calculation

Use the [finite problem on words](one_line.md#1-finite-input-and-exact-problem).
We describe its data. A real A tree is a reduced dark
tree. A second dark tree is required for B. Alongside
them compute a **guide** tree for inside use, extending
the A tree at b. Its extra heads do not give any
permission to rely on them before on A.

Walk down the trees. At an A head keep that head
in the guide. If both heads are required choose
a split or keep their common head. A split puts
the B subtree on the B arm and continues in the
guide with just A required. At A alone use a
plain site. If neither side needs a head, use a
p leaf in the guide. At a head on B alone choose
one of the following.

* Keep the B head, with the guide going on down
  its children. The site is kept.
* Stop, with p in the guide and the literal B
  subtree on the second arm. This is a split site.
* Cut to b in the guide and retain the B tree
  on B. For links only, this is an unused part.

At an argument of F, handle cuts by the filters
below. For a link put a plain site also at a p
leaf with neither requirement. This site may
carry arbitrary tests. A cut b has no site.
Repeated formal slots need not be introduced,
since a B requirement descends only through
common heads or through a B-only part.

### The final words

Choose F, reduced dark trees meeting its two
before requirements, and a walk as above. Keep
the A and B heads even if not minimal. In the
description for a B-only position, allow a
global one-hole filter before testing its head.
Choose any set I of inside inputs and a subset
to discharge. Require the filter to transmit
on erased B, give p when discharged and transmit
or give p on the rest of I. Such promises are
decidable by [inside synthesis](cuts.md#1-a-fixed-finite-family-of-global-tests).
At a given t for this calculation do the following.

* Outside I cut this whole part to b.
* Where discharged put p without a tag.
* Otherwise follow the keep or stop plan.

The initial positions are the A heads and the
B-only heads or stops on this walk. Call the
first group **required on A**. The others only
require B and the indicated inside behavior.
Give each position a distinct unary tag above
its head or stop wherever we follow the plan.
Apply Fₜ to the guide arguments with the indicated
filters treated by these rules. Require a word wₜ
on p. For a set R of positions write T(R) for
the t whose wₜ visits some position of R.
Declare R free when the global two-hole query
chooses the first on A⁰ and T(R), the second
on B⁰. The set family is downward closed.

For the closure required by the single-line
theorem also permit changing a kept position
to a split. Make its remaining descendants plain.
**Keep the original wₜ** even on changing a
B-only keep to a stop. In this case the longer
word is a lower bound. Section 5 explains how
to read the added positions.

### The blocks

Choose a Y and real dark tuples a,b′ for its
links. Choose their guide d. These choices are
made before testing any lists. For each slot
compute

```text
Aₛ = Wₛ(D,a)         Bₛ = Vₛ(D,b′)         uₛ = Uₛ(d) .
```

When Aₛ projects, uₛ is the same projection with
the same word of visits (using the same markers
also on the dark trees). The route to the hole
uses no missing part of a and neither b nor the
inner D. Use the following slots only.

* If Aₛ projects, the slot is real.
* Otherwise require Bₛ to project and uₛ to be
  a projection or H. Such a slot may occur on
  positions **without** an A requirement only.

When Bₛ and uₛ are the same projection put the
slot among the neutrals. When Bₛ projects and
uₛ is a different projection **or H**, put it
among the choices. The remaining usable slots
have Bₛ = D and are A tests. A choice of the
second kind may have no actual projection at
all on A. It can still give a stop inside and
a projection on B.

Use the word of visits in Uₛ(d) as ρ(s),
including the last visit at a p leaf if present.
A hit supplied within U itself need not make
that last visit. For the slot comparisons and
(2) use the unmarked tuples. For every position j test
lists Lⱼ of distinct slots, admitting only real
ones where j requires A. Compute the reader sets
R(e) from all these lists as in [the earlier
proof](linked_trees.md#2-computing-the-words).
Use the chosen site plans on visited link nodes.
Unvisited parts can simply supply B. When a
real slot is required by some j on A, every
node on its path is a real A head with j
among its readers. Every test placed there
must therefore also be real since its own list
must contain it at j. This inheritance is why
no new kind of request is needed.

For each t concatenate Lⱼ along wₜ, keeping
first occurrences. Truncate just after the
first s with uₛ = H if any. Call this list π.
Keep just the nodes of d visited by the words
ρ for π, with b cuts elsewhere, obtaining d|π.
Form Pπ as follows. Follow the projecting
directions in π with b elsewhere. End at p
if all project, and at the H slot applied to
**all b** otherwise. Require

```text
Yₜ(Pπ,d|π) hits.                                               (2)
```

These are finite block tests in the sense of
the single-line theorem. In particular all
uses of a slot with no real A projection, even
a diagonal test, have their readers checked.

## 3. The word estimate

For projecting slots the
[guarded transfer](linked_trees.md#3-the-guarded-word-calculation)
applies using Ŷ. We detail the extension.
Represent a current slot s by its prescribed
projection, D or H if uₛ projects. At a slot
with uₛ = H allow just D or H. A slot not
listed on a route can be set to D for a
lower test. A projecting slot acts on the
word by its unary guard I,D or H, while
a slot with uₛ = H has guard D or H.

Consider a word on p of old letters and
current tests, in any order. Its current
first list must give π after the stated
truncation. Follow each current projection
on its assigned arm only, putting b on the
others. At the first current H slot use
all b. This callback suffices for a lower
bound. In fact a continuation which dominates
the word on the indicated assignments dominates
this callback on all denotable inputs. At
an H slot the callback can hit there only
on an actual H. Otherwise use the usual
initial path to the first hit or the endpoint,
giving D to unused slots.

Guard each retained node of d|π, including
its p leaves. Apply the actual Yₜ to those
links and the lower callback. It gives a word
on p by (2) at identity guards. Its upper
bound via Ŷ is the word obtained by keeping
old letters and replacing each current test
by ρ(s), ending at p at the first H slot
if any. The actual first list begins with
the upper first list, by testing a missing
letter with D and a reversal with opposite
constants. All available guards are in the
upper list. Old letters beyond the H slot
were discarded in forming the callback. Thus
the two first lists agree.

Consequently we may substitute the writings
of the visited nodes for their guards. Using
even the **untruncated** substituted word on
p is a lower bound. A prefix ending at p
dominates any further continuation. This
point also allows extra tests after stops
in the construction of separate witnesses
in the single-line proof. It does not allow
changing the order before a stop.

## 4. Extracting the guide from an answer

Take the real A and B trees of the actual erased
arguments. On each t raise every main call to Ŷ,
leaving the actual globals in the links and final
arguments. The hit persists. The upper assignments
now compute from the outside in, independently
of the main continuations. They remain disjoint
from the A assignments. Use D on A against D
or H at a replaced inner callback and b against
b or p for the changed leaves.

### The groups of inside inputs used in the proof

Call a nonempty group V inseparable here if there
is no global filter transmitting on B⁰, transmitting
or hitting on V, and hitting on even one member of V.
For any I take a filter discharging a largest subset.
Such subsets are closed under union by composition.
The remaining V, if nonempty, is inseparable. One
could otherwise put the new filter inside the old.
This is the [filter calculation](slot_graph.md#3-separating-before-inputs-and-filtering-inside-inputs).

Consider an address test. Fix earlier formal slots
on the path to their path projections and give
the other formal slots distinct constant names.
If the test has a non-b answer on B⁰ and on every
t of an inseparable V, with actual assignments to
old slots, then the first head with those old slots
free agrees on the entire group and B⁰. Indeed
replace the old slots by constants at new distinct
names. No result can be b, since a b head would
have missed already. Keep just the B name as a
hole and give all others P₀. A p result stays p.
This would discharge any difference. The argument
still works after fixing old slots to any common
projections that have actually been read on all
these inputs.

### Choosing the raw words

Process blocks from the outside in, with uₛ
already fixed for earlier bound slots. Use the
same procedure last at F.

At each A head take the address-test word on A⁰,
leaving the old slots free and following their
actual erased projections. Use the [paired-head
rule](linked_trees.md#dividing-the-writings-into-parts)
where B also has a head. Fix common neutral slots,
split at a common different choice or at different
open heads, and keep a common formal head. At
different open heads the global query works on
all t that project here as on A. This will include
all required t below. Continue with the A word
after a split.

At B alone take the B⁰ address test, following
its projected old slots. At each such read s
the B projection is defined. Use the following
rule on the **direct** word.

1. While uₛ is that same projection keep the
   read in a common word.
2. At a different projection or H choose a stop,
   using s as its selector. Retain the prefix
   through s and nothing beyond it.
3. At D cut this node. At the final arguments
   this case has no remaining inside visitors
   after filtering, as shown below.
4. On reaching the formal name keep the B head.

Use no tests at a guide p with no requirements.
These rules compute the link guides without
knowing which groups of t will need each one.
They use whole address words, including the
ancestor path. Repetition of transmitted guards
on such a path has no effect on first reads.

### Comparing a guide with the actual upper inputs

The following assertions hold for each inseparable
V. They are only used where the actual upper address
tests on **all** members give non-b results. At a
slot require its actual upper values to be non-D
on all of them. Use the same assertions for real
A heads and real projecting slots on even a single
t, without the inseparability assumption.

* A formal guide head, or a projecting uₛ,
  gives that same name or projection on every t
  under consideration.
* A b cut in the guide, or uₛ = D, is impossible
  in the stated non-missing situation.
* At a guide p or uₛ = H we require no agreement
  beyond the stop.

Include the following order assertion. Guard each
slot of any one already bound block, and recompute
later assignments. For a formal head or projecting
result the first guard list agrees with the one
obtained by expanding the raw words. At a stop
the retained list is a **prefix**. At the block
whose own slots are guarded, count the read of
the stopping slot itself, even if its actual value
is a constant.

We justify these assertions by induction over
blocks. At a real head use disjointness and
[the comparison with one block free](linked_trees.md#the-tests-on-t).
It applies also to the upper calls here. It
gives both agreement of names and equality of
first lists. When computing a B-only address,
the first-head rule on V applies with all old
slots free. A common first slot must be non-D
on every member. Thus by induction a matching
uₛ transmits in the B direction everywhere
and can be fixed. Its word agrees in first
reads. At a different projection it still gives
the corresponding word, though it need not
choose the B arm. At H its word is a prefix.
In these last two cases retain just the reads
through the slot. At D one would contradict
non-missing on V. If the test reaches a formal
name it is common. A blank p leaf requires only
an empty prefix. This proves the assertions
at the new links.

For the next slot use Uₛ on these links. Follow
its evaluation on the guide, including calls
inside other calls. At a formal head its test
on the actual inputs must give a non-b result
on every member. Otherwise the first such
failure would already give D at this slot.
The previous heads choose the same formal
slots, so up to this point the same visits
are made. Apply the just proved link comparison.
At a first p stop we need only the prefix
through it. A b stop with all previous heads
matched would miss. If all heads match to a
formal hole it is the same hole on every member.

For more detail about this reading argument,
leave the ground holes of Uₛ distinct and put
a separate unary marker above each node of
the guide links. Up to the first changed
subtree the normal route is determined by
the common heads. A b in place of the next
head loses the result. A different subtree
at a p stop can only add a suffix to the
markers through that stop. One can prove this
by replacing that subtree by a fresh ground
name first. Calls to its formal arguments
are needed only on restoring the subtree.
For old guards at a visited node use the
whole address-test word. The already passed
ancestor guards may be repeated since every
concrete assignment reaching the node has
transmitted them. Thus the ordered lists just
described are exactly those given by substituting
the link words for the markers, up to first
occurrences. This is the same
[guard composition](linked_trees.md#raw-writings)
as at real nodes. It proves the induction also
for nested link calls. At the chosen block of
guards itself one just marks each actual slot's
result before using it. If a nominal H is met
the assigned slot is still read, and we make
no further assertion about that route.

### At F and at each individual block

At each B-only initial head take I to be the t
with non-b actual upper address test and choose
the maximal filter just discussed. On any
remaining V the induction applies. Thus a D
cut in rule 3 cannot have a remaining member.
With none, simply retain the literal B subtree
where needed. Inputs outside I cannot have
used a visit there, and the filter covers
those discharged. One can take the B head
as kept in this vacuous case and choose empty
writings in the now unused part.

Apply the comparison at F. Each retained formal
head matches on the t using it. At a stop we
shorten the actual path, and a b cut cannot
be used before that shortening. Hence the wₜ
calculation succeeds. For a given block i,
the first reads π found from the raw expansion
on t are a prefix of the actual upper first
reads at i. They project as indicated, except
that at the last nominal H we require only
that this slot be read. There is no unexamined
suffix between retained pieces. In the nominal
computation every H slot reached on the B path
ends that direct word. When expanded it ends
either internally or at the last link visit
of its word. Such a visit in turn either stops
there or ends in the next stopping choice.
The initial B-only stop ends wₜ. All other
retained paths to formal heads have equality
of first lists. This also shows that all
relevant t reach the paired A names used for
the real global queries.

Keep Yₜ actual just at i and Ŷ elsewhere. This
still hits. The actual incoming links can be
raised to the required guide nodes with p
at unvisited parts. Indeed before a stop all
visited heads agree, and at a guide p the
entire subtree can be so raised. The current
callback can be raised to the projecting prefix
with p off its path, ending at p or at the
last s tested on all p. This is domination
on all denotable inputs since at a departure
one takes p, at a constant one stops, and
the preceding projecting reads are as proved.
A repeated slot may be skipped after its first
projection.

If π consists only of projections, changing
the endpoint to b now loses the upper hit.
Thus the [endpoint argument](linked_trees.md#the-tests-on-t)
gives (2). Otherwise apply (E) to the enlarged link tuple. It is
still reduced. The visits for π in it are
unchanged, including the H endpoint. Thus
cutting it to those visits gives exactly d|π,
and the consequent is (2).
Every nominal H slot retained in the extraction
has a B projection. These arguments justify
the block tests on the actual choices.


## 5. Printing a single answer

Use the [single-line theorem](one_line.md). The initial
plan includes the filter decisions and the words wₜ.
Allow a change from kept to split with descendants
made plain as in section 2. All earlier guide heads
on the first arm, tags, filters and the wₜ are left
in place. In particular a **new** split at a B-only
position keeps the old continuation on its first arm.
An original stop had p on that arm. This gives the
required closure. For each block the site plans and
the test of the L lists are finite. The test needs
no information on where an occurrence of a slot was
written, since the restrictions by position apply
to **all** readers.

Take a finite witness printed by that theorem.
Abstract the slots of successive blocks from inner
to outer. Use fresh names throughout, copying only
with capture-free weakening. Write the following at
initial and link sites.

* At a kept site put the tests of the common word
  before the common head. In a split put them before
  its selector. For a test give the continuation on
  the B arm and, if u projects, on its arm too. With
  u = H only the B arm is needed. Other arms can use b.
* For a split by a choice give the literal B tree
  on the B arm. If u projects use the first arm on
  its projection. For u = H the other arms may all
  use b. The estimate on D or H reads no continuation
  in that case. If the selector is empty use its
  two-hole query with the two terms.
* In an arbitrary word use the u direction with b
  elsewhere, and all b for u = H. After this word
  put the guide head with its children or P₀ at p.
  Use b at an unneeded leaf, or the required B tree
  in an unused part. At F wrap the indicated B-only
  sites in their filters, including any now on a
  plain arm. Filters precede the site's whole writing.

If u = H and we omit an arm, the planned words
for it can still be used in the **lower estimate**.
Consequently the finite lists need not be the exact
reads of this particular printed term.

On dark erasure check the B tests from outside in.
At common positions every earlier B projection used
is present. The selectors give the B subtrees, and
the filters transmit. Only a b of the required tree
can be improved. On A keep just the initial positions
required on A and the link heads read from those
positions, following ρ recursively. Every used slot
there is real by the reader inclusion of section 2.
Thus every needed arm exists in the printout. The
same induction gives the required projections and
heads. In detail, when an s must project, all heads
used by its erased computation are present, since
their tests used strictly outer slots already checked.
This gives s even if the other subtrees changed at b.
The final tests therefore give v on restoring g, by
[the before argument](linked_trees.md#5-sufficiency-and-the-return-bound).

Now fix t. Under the slot assignments of section 3,
F gives at least the word wₜ with each tag replaced
by its tests and local selector if any. A filter can
improve transmission to p, or has the promised hit.
A free selector transmits on a visited site. To see
that unvisited sites need no promise, mark all sites
first. An unvisited tag can be set to constant b
without changing the word. At a visited formal head
use the tests of the printed word. At the first u = H
they either miss or hit outright, which suffices even
with a nominal continuation after that point. This
calculation also works in arguments to the same
function, by substitution into the tagged normal form.

Continue through the blocks. In (2) every retained
node of d|π has t among its readers. For a link this
means membership in T(R(e)). Thus its selector
transmits on the guide arm if it is global. The
printed link gives at least the marked tree with
each retained marker replaced by its tests. This
follows down the retained heads. At cuts we require
only b. Section 3 gives the next lower word by the
**full** substitution, keeping the possibility of
discarding a suffix at each step. This is why the
same calculation applies even after changing a kept
position or duplicating tests. The final lower word
is p, so t passes. The syntax for all t was the same.

This proves sufficiency. The extraction proved
necessity, including for unrestricted solution terms
on the given inputs. On rejection return zero.
Otherwise normalize the printed witness, expanding
all auxiliary terms. For ground-head height h and
M ≥ 1 the largest number of successor tests per
source row across all children of one move in
[the return rules](tokens.md), use

```text
(2 + |T|) M^h .
```

At any depth this bounds even the total number of
rows, hence the simultaneous local returns. Use
the [spare convention](uniform.md#1-scope-and-the-spare)
when passing back to the original problem.


## 6. Three four-row examples

Use S = o → o, C = S → S → o and D,H for constant
b,p of type S. Let K make a constant function. Take
Y of type C → o, F of type S → S → o, and z,b of
type o. The parameter orders are 4,3,1,1 and the
unknown has order five. Use the following supplies.

| Input | Y c | F a h | z |
|---|---|---|---|
| A | `c D I` | `g (λv.a v)` | `g (λv.b)` |
| B | `c I D` | `g (λv.h v)` | `g (λv.b)` |
| 0 | `c H D` | `h b` | p |
| 1 | `c D (K (c H I))` | `a (h b)` | p |

Think of z as a final with no arguments.
In this first example use

```text
Y (λf k. F k f) .
```

It gives the required before tests. On 0, h gives p.
On 1 the inner callback gives `I (H b)`, hence k
hits. In the upper test use `c H I`. Condition (1)
holds. Indeed on 1 a miss of the inner call makes
the outer test smaller than the inner one. The
first slot has its D test on 1, and the second is
D on B. The two endpoint lists are f and k,f.
On 0 the first still hits on all b and the second
misses even on p. On 1 the first misses and the
second still hits. This proves (E).

For a second example add a link d of type S to Y,
giving it type C → S → o. Change the first slot
in the A and 0 calls and in the **inner** call on
1 to d. Use

```text
Y (λf k. F k f) (K z) .
```

The same tests apply using `c d I` as upper.
Here the H comes from a link and (E) follows
automatically. The erased link is D on A.
The guide gives it a p leaf. For both examples
take the position for a plain, the position for
h a B-only stop with both t present, and the
lists k and f respectively. The reader on 0
tests f. On 1 it tests k then f. The choice
is unary. Its two uses are transmission on B
and a stop in the upper calculation. One can
write f in the common word and then again as
its selector as in the [single-line proof](one_line.md#4-checking-one-split).
Both writings work.

**Why a B-only argument is needed.** On every
solution the chain ends in F since z alone
fails before. On the upper inside inputs the
chain gives the successful final tests on 0,1.
The erased A argument a is I, so its upper
counterpart on 1 can only be I or D by
disjointness. It must be I. Thus h must give
H on both upper rows. On B it must give I.
It cannot have a head on erased A. This holds
even if one tries adding A heads beyond the
ones needed in the final test.

Nor can a global filter discharge even one of
the two t here while working on both. On the
three rows B⁰,0,1 take a ground set with b,p
and a fresh name. Require that whenever none
of three results is b, all three agree. At an
arrow use preservation on related inputs.
All globals preserve this relation. At F and z
the B erasure is b. At Y the first supplied
slot is D on 1 and the second is D on B.
Thus both slot tuples preserve the relation,
whatever was supplied for the link or the
inner call. A filter on the fresh name would
violate the relation. This also rules out a
free split with both t, and proves no answer
can use zero blocks. In that case h itself
applied to a fresh name would violate the
relation.

**A failed generalization.** In the first example
change only row 0 of Y to `c I D`. Condition (1)
and the chain test still hold. Only `c H I` can
be the proposed upper, since `c D I` misses on
the test `λf k.f p` on 0. Now f alone passes
C⁺ there but misses on C⁻.

There is **no** solution. Erased B and actual 0
now have exactly the same Y. Use disjointness
between these rows. The finals are b on erased
B and the identical Y preserves disjointness.
The f,k assignments on the main chain are I,D
on both rows. At F, h projects on B. It cannot
hit on b on row 0. This excludes all witnesses.
The step that would fail without (E) is inferring
the lower callback test from an upper stop.
For example the two versions of row 0 both
succeed on `λf k.f p`, but only the first works
on `λf k.f b`.


## 7. Checks and limit

Run `python3 -B b_only.py`. The [program](b_only.py)
checks 96 typed rows using the local long normalizer,
observer and separate head test. Repeat the use of f
one to eight times in h, including the two copies
used when printing a placement and its selector.
Exactly the eight changed rows 0 of the last version
miss. Across all reduced callbacks and links it checks
100 inside comparisons and 12 endpoint tests. Only
the stated test fails. It also tests the word estimate
with two old guards and up to four letters. It checks
19,530 assignments with a successful lower test,
including 10,125 with a link marker. In 658 cases
keeping the suffix gives a strictly smaller answer.

These are small controls, not a general implementation.
The result permits B-only heads even below common
functional heads. The price here is (E). Its failure
does not decide an input. A general calculation would
have to keep track of the inside inputs that can
still need a continuation at such a stop. We also
still use the before root forms, two before inputs,
the main chain and comparison (1).
