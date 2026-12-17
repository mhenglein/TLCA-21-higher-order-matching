# Replaying an earlier test once its prerequisites pass

**Draft result at J.** With at most two different
erased before inputs and any finite number of
inside inputs, the finite condition in section 3
gives a computable sufficient bound on simultaneous
local returns. There is **no initial supply of
saved choices**. A test on the globals alone gives
a particularly simple family, stated just below.
The two sets in that test can overlap.

The main point is termination. A new test may
need several earlier tests. Some can run only
on the left and others only on the right. It
can matter in which order they ran. Store the
prerequisites and **repeat an old test whenever
we have learned enough to run it**. A short
well-quasi-order argument bounds the resulting
histories. We count neither the number of times
a saved choice is used nor the depth of its
original definition.

This is ordinary mathematics for [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9),
with [bounded checks](forest.py). It uses the
earlier drafts linked below. No Lean verification
or independent review of this result. Section 8
gives a limit. The general bound is open.

## 1. A condition on the inputs alone

Use one atom o of order one. Give an arrow the
maximum of one plus the domain order and the
range order. Use long forms, αβη conversion and
simultaneous substitution avoiding capture.
With `I = λx:o.x` and `g : (o → o) → o`, the
target `J = λg.g I` has order four. Allow unknown
order through five including repeated and nested
occurrences. Use [finite preparation](rows.md#3-removing-nesting-from-the-input)
and the [open and pure conventions](uniform.md#1-scope-and-the-spare).

At one prepared list seek a ground body in the
parameters (globals) and a spare b. It cannot
write g or p. Before inputs give the globals over
b,g and require g I. Inside inputs give them over
b,p and require p. Group before inputs by identical
long tuples up to α on erasing g to `λv.b`.
Call the two different erasures d_A,d_B. Use
[restart](retry.md) at fewer than two, and the
[union argument](union_probe.md) if no query
in the globals, b and two ground holes can select
opposite holes on the two erasures.

Let t range over the r initial inside indices.
Call two indices compatible here if **no** such
query selects opposite holes on their erased
tuples with p replaced by b. This is a pair
test. We use no transitivity.

For each i in A,B choose a set of indices Tᵢ
and a ground expression Θᵢ(z,E) using the globals,
b and two holes. Require the following.

* Indices in Tᵢ are pairwise compatible.
* At dᵢ with E at b, Θᵢ returns z.
* On each t with E at p, Θᵢ returns z or p.
  It must give p outside Tᵢ.

This test is sufficient. There is no condition on
Θᵢ at the other d. It is finite by [positive
query synthesis](cuts.md#1-a-fixed-finite-family-of-global-tests)
based on the projection decision using Padovani's
cellularization. Use p at z for transmission
allowing a hit, b there for a compulsory hit.
On the dark tuple with E at b the hit on setting
z to p can only come from z. One may also give
the two expressions for direct checking.

For example T_A and T_B can contain one different
index each, **and share a third**. At a shared
index a choice of A can require an earlier test
at B, which in turn can require a test at A.

## 2. Readings at one application

Here and below we use [comparison by preservation
of hits](rows.md#1-terms-and-levels), including
all shifts from before to inside. Descendants
of a t are ordinary rows. Shifts produce reserved
rows. A quiet assignment has no hits. The entries
at a slot `oᵏ → o` are D (miss), H (hit, constant
p inside) and the projections. The slot branches
when k ≥ 2. A global takes arguments called
callbacks binding such slots.

Use the [before alternatives](vectors.md#1-data-at-a-call)
with all available single-slot restarts. A loss
of a before class costs at most one full block
there. It includes a split into separate children,
completion at the head, or a direction used up to
g and missing on the other quiet assignment. An
older opposed branching name read in the parent
up to g already allows this last move. Use the
ordinary steps when there is no branching slot.

At the remaining head y both classes continue at
one callback. All branching slots are there.
Take the quiet tuples δ_A,δ_B trimmed to the
readings to g and to its bound name, keeping the
shifted tests. Each branching w has opposed
quiet arms, first needed under g. Name those
arms by their classes A,B. Both words Wᵢ up to
g consist of full unary slots, which transmit
on both δ's. Call a unary transmitting on just
one tuple restricted. Give it that direction.
Use first readings on each path.

Write `Y_s(c)` for the application with active
callback c and siblings s. Use the [preliminary
term K](prefix_cost.md#the-preliminary-term)
with an answer E to the current inside rows.
The written parent witnesses E, which can be
chosen by inside synthesis. After the hits of K
every remaining ordinary row names the empty
prefix, even with older branching variables
missed, unaries I and ground names b in s.

A path lists distinct slots of positive arity
with chosen projections. `Bν(z)` follows ν to
z with b off the path. `Tν(z)` uses p off it.
A named prefix ν has `Y_s(Bν(z)) = z`, equivalently
with T. For the [actual reading](short_save.md#the-path-for-one-row)
probe the next slot v with
`Y_s(Tν(v z₁ ... zₖ))`. Extend by the returned
name or finish before v on p. At a repeated
slot take its previous arm. A remaining endpoint
must be p. The path tests of ν, the minimal
positives of `Bν(p)`, are full passage or a
strict prefix passing then H at the next slot.
All unspecified entries are D.

Keep [the longest reading](vectors.md#at-a-head)
ρₜ at each present t and absence markers.
All its prefixes are named. At a named prefix
record the older branching names used in the
siblings, called tags. The sets grow by inclusion
along each path. A row naming a prefix projects
at all its tags.

On each compatible pair the readings are
prefixes of one list, the tags agree at every common
named prefix, and a projecting older name has
the same direction wherever both indices use
it. This is the [common reading proof](short_save.md#compatibility-across-inputs)
applied to just the pair. Give the older names
common nominal projections, keeping a free unary
mark on each. Actual entries cut the resulting
readings at constants. Different reached slots
or selected names, or a mark used on just one
named reading, would yield a separating query.
For the mark comparison set that mark to a
constant at the other hole. The direction
property for new names follows by allowing
projections only on their recorded paths, as
in section 5. This starts with no local names.

The head, position, δ's, W's and ρ's with
absence markers give a base record R. All
records can be overestimated effectively using
[denotable data](rows.md#2-computing-the-finite-data)
on the finite library including edited heads.
Allow paths named on some siblings at their
index. Require the pairwise prefix property
on compatible indices. R does not include
the older names or the tags.

## 3. A more general finite test

Use the before quantifiers of [the earlier
test](domains.md#1-finite-hypotheses). Take
the reductions above and check every possible
remaining record R. In particular a choice
of a sufficient before move must be available
for every successful before instance, and an
edit must pass at the subsequent tests.
No condition on older names occurs here.

An **event** is a restricted unary with its
direction i, or a branching slot w with **one**
of its quiet arms i. A branch can thus give
two events. For each event e choose a set Tₑ
and Θₑ as in section 1 for that i, **omitting**
the compatibility condition. We can take
the identity and all indices. The choices
may depend on R.

On each ρₜ stop just before an arm outside the
quiet pair, a unary missed on both tuples or an
event e with t outside Tₑ, whichever comes first.
Call the indices reaching e inclusive in these
shortened paths its support Sₑ. Ignore empty
supports. Full unary slots do not give events.

For each event e with slot v check both conditions.

1. Either Sₑ is pairwise compatible, **or** at
   every t in Sₑ the prefix π through e satisfies
   `Y_bottom(Bπ(p)) = p`, with every sibling a
   constant miss. In the second case no tag can
   be needed through e. Missing at a needed tag
   would lose that prefix even at endpoint p,
   yet its siblings would still dominate bottom.
2. Choose some events occurring strictly earlier
   on **all** these prefixes. Call them the local
   parents of e. Seek a word of diagonals of slots
   of the block. A diagonal applies its slot to
   copies of the same argument. Require transmission
   on δᵢ. At t in Sₑ use every path test of π on
   which all local parent slots have their recorded
   projections. Require the word to hit or transmit.
   On transmission require v to have its recorded
   projection.

Only first occurrences matter in the word. The
local parent graph is acyclic. Supports expand
when following parent edges back. On a cycle
all supports would be equal and nonempty, giving
a cycle of strict precedence at a single t.

**Why section 1 works.** Choose Tᵢ and Θᵢ for
every event of direction i. All members of Sₑ
then have the same prefix through e. If present,
use the preceding event of this prefix as sole
local parent. Use the diagonals of the following
full unaries, then of v. With no parent start
at the beginning. An earlier stop cannot precede
a projecting parent. Otherwise the word meets
the first remaining stop or passes at v.
This works even when the preceding event needs
the opposite quiet assignment.

## 4. The saved block and earlier names

Follow the successful written expression at
promised entries, implemented on physical names
by terms dominating those entries. Keep one
**label** at each older branching name x that
has ordinary projections. A label has

* a disjoint pair of supports (S_A,S_B),
* an expression P selecting by class on the two
  dark quiet assignments, and
* for each nonempty Sᵢ one earlier event of
  direction i and support Sᵢ, with a finite set
  of facts certified by it.

A fact asserts a specific projection at a
specific retained slot. Give every event its
own fact name, even if two assertions coincide.
All certificates use fixed retained entries.
On each t in Sᵢ the domain of the label is
the conjunction of that event's certified
facts. There P must select i. If x projects on
an ordinary row in direction i then t is in Sᵢ
and its row belongs to this domain. Restricting
or extending rows preserves these assertions.

Use [the joint placement](prefix_cost.md#joint-placement).
At each old x needed at any named prefix use
its label throughout the outer siblings, routing
the holes to x's quiet arms. Use a global dark
separator at the other branching names. Put I
for older unaries and b at ground. At each t
and prefix keep the set of labels chosen for
its tags. The joint key is R and this array.
Save a full block F on first use of the key.
On reuse, use its earlier F.

On each ordinary row pay for the path tests
through the longest prefix for which the label
domains through it hold there. The empty prefix
is available by K. Indeed give all unvisited
tags D on a row naming the prefix. It still
gives the name. At endpoint p, [substituting
the labels](vectors.md#substituting-in-the-siblings)
on the paying row therefore suffices. Where
a tag is used, the label has that direction.
Every actual reading is covered, since its tags
project. Payment continues to cover a possibly
longer reading on reuse. This uses domains
fixed by the key, rather than the length of
the actual reading at the first placement.

For e add **older parents** as follows. At
every tag through e take the event of its chosen
label in the tag's direction. This is one common
list on all of Sₑ. In the compatible case of
section 3 use the common reading proof, the
common prefix, the common tag set, the common
directions there and the single choice per x.
In the bottom case the list is empty. Every
parent's support includes Sₑ.

Assign e the fact that Fᵥ has its recorded
projection. Its primitive test is the word of
section 3 on F. The following implication is
the reason for using certificates.

> At **any** ordinary row over a t in Sₑ,
> if all parents' certificates hold, the
> primitive hits or transmits. On transmission
> the fact of e holds.

Indeed the older parents give the domains for
payment through e. On the full passage test of the prefix there
is no H and all other slots miss. Thus every
letter of the primitive lies on this prefix.
Restricting F to these prefix slots gives
exactly a path test, even if payment went
further. The local parents have the indicated
projections there. Apply section 3. In this
argument we use the prescribed tests as rows,
not arbitrary improvements in place of those
tests.

## 5. Which tests run together

Number the events of this call after the stored
history in any topological order. Use the pair
(direction, support) as a colour. Make the
following calculation for each event e, taking
sets of event numbers as certificates.

```text
Pₑ = union of Kᵤ over the parents u of e
C  = Pₑ
for h < e in increasing order:
    if h is not in C, has e's colour, and Pₕ is contained in C:
        append the primitive of h to the replay at e
        add h to C
append the primitive of e
Kₑ = C together with e
```

Here Kₑ is a certificate, distinct from the
preliminary term K. Every number in Kₑ has a
support containing Sₑ. The entire replay at e
transmits on δᵢ since its primitives do. At a
row with t in Sₑ and the facts Pₑ true, it hits
or transmits. On transmission it establishes
Kₑ. Indeed at each appended primitive the
implication of section 4 applies, by induction.
The primitive uses only the retained slots
of its own placement. It does not have to use
the same head as e.

### Putting the replay in the term

As in [the arm comparison](recheck.md#3-saving-the-choice-and-its-test)
write h for the fresh block at the real call.
The unary Jₑ first applies Θₑ with E the current
inside answer, then the replay if Sₑ is nonempty.
Here and below first means outermost, so a hit
does not demand the following computation.

```text
ground                       hᵥ
full unary                   hᵥ (Fᵥ z)
restricted unary             hᵥ (Fᵥ (Jₑ z))
unary missed on both         hᵥ E

d(z) = h_w z ... z
aⱼ(z) = h_w E ... z ... E                    (z at j)
X_w(z₁,...,zₖ) = d (F_w b₁ ... bₖ)
bⱼ = aⱼ (Jₑ zⱼ)                             at quiet arm j
bⱼ = E                                       otherwise .
```

On the quiet assignments the required entries
are recovered. The current E erases to b since
there is no other ground source. On ordinary
rows use [the fresh positives](vectors.md#on-ordinary-rows)
of `Tρ(p)` or `Tρ(v b ... b)` for an unextended
last v, with ρ the actual row's reading. A
fresh hit wins, then a joint hit wins. An
off-arm passage or disagreement gives E. On
agreement Θₑ hits or transmits, forcing a hit
at the prescribed cuts. If it transmits, t is
in Sₑ, since no preceding cut was crossed.

At this point earlier local parent events
already passed on this reading. The older
tags project on the row by naming, so their
label domains hold. Thus Pₑ holds, and the
replay can only hit or establish Kₑ. Promise
only the projections actually passed on this
comparison and its required first hit, giving
D elsewhere. This preserves the success of the
written callback. In particular **every** new
branching projection certifies Kₑ of its own
event. At a last unextended slot only a fresh
hit is needed.

On reserved rows and immediate shifts nothing
in Jₑ has to run. Only the full unaries of Wᵢ
are needed. Use [the W comparison](vectors.md#before-and-on-reserved-rows).
No older opposed variable was read up to g in
the parent. On replacing those variables by
misses and the surviving g by constant p the
reading still succeeds. The modified outer
siblings with old unaries I therefore allow
payment for Wᵢ on p. Earlier reserved rows use
the prefix of that word, with a stop or a
constant endpoint. At a new shift one of the
two blocks supplies a stop, earlier blocks
are quiet, and later ones allow the whole
word or a stop. Applying hᵥ before Fᵥ at each
letter meets the first hit before any miss.
On reuse no new shift at F is needed.

### Retaining or forgetting this batch

For each w with nonempty union of supports
use as shape its pair (S_A,S_B) of event
supports. For i with Sᵢ nonempty denote the
new event by eᵢ. Seek an earlier label of the
same shape whose event hᵢ belongs to K of
eᵢ for every such i. Then its **whole**
certificate is included, as proved just below.
Use that label on the new w. Otherwise issue
a label with these eᵢ and P given by F_w with
the two holes on the corresponding quiet arms
and b elsewhere. The fact of eᵢ itself gives
the domain assertion for this P. In both
cases the promised rows lie in the correct
domains. A name with no projections can also
be left without a label.

Make the comparisons against the history
preceding this batch. If any new label is
issued, store the batch and the new labels.
Otherwise forget these events after using the
replays. All older labels and **all placed
joint blocks** stay available. It is harmless
to compute new events even when F was placed
earlier. Its payment implication is unchanged.
No later argument requires a certificate
from a forgotten event.

## 6. Why only finitely many batches are stored

The following argument concerns even abstract
histories. Events have finitely many colours
and arbitrary finite sets of earlier parents.
Use exactly the chronological calculation of
section 5. Write h ≤ e when h belongs to Kₑ.

* This relation is reflexive and transitive.
  If h is inherited through a parent the whole
  Kₕ comes with it, by induction. If h was added
  by replay, Pₕ was already included. Every
  extra entry added while forming Kₕ was of the
  same colour. In increasing order each of those
  entries is inherited or passes the very same
  test in forming Kₑ, since its prerequisites
  are older than it. Thus Kₕ is included in Kₑ.
* For h earlier than e of the same colour it
  suffices that **each parent of h be ≤ some
  parent of e**. Indeed then Pₕ is contained
  in Pₑ. Therefore h is inherited or replayed.

**Lemma.** In any infinite history, ≤ is a
well-quasi-order. Every infinite sequence of
events has an earlier member ≤ a later one.

Here is a proof using the minimal bad sequence
method of [Nash-Williams](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/abs/on-wellquasiordering-finite-trees/F0EA9810607357E1FE47823CCFA79E00)
for [Kruskal's tree theorem](https://doi.org/10.1090/S0002-9947-1960-0111704-1).
Suppose otherwise. Choose a bad sequence,
each time taking the least event number still
allowing an infinite bad continuation. The set
of immediate parents of members of this
sequence is well-quasi-ordered. Otherwise
take a bad sequence of parents, choosing for
each an owner in the original sequence.
Pass to strictly increasing owner positions,
possible since finitely many owners have only
finitely many parents and no parent repeats.
Keep the original prefix strictly before the
first chosen owner and append these parents.
No prefix member can be ≤ one of them since
it would be ≤ its later owner. This contradicts
minimality at the first replacement.

Finite subsets of a well-quasi-order are
well-quasi-ordered by requiring every element
of the first to be ≤ some element of the
second. Otherwise the first set in a bad
sequence has a member escaped by infinitely
many later sets, since it is finite. Repeating
on that subsequence gives a bad sequence of
members. Now pass to one colour and increasing
event numbers in the original bad sequence.
Two parent sets compare in the required order,
contradicting the second observation above.

If infinitely many batches were stored, choose
one new label per batch. Pass to a single shape
and compare the tuples of one or two event
numbers attached to the labels. Finite products
preserve well-quasi-order. For instance in the
first coordinate pass to an infinite increasing
subsequence by the infinite two-colour Ramsey
theorem on pairs, excluding a bad subsequence,
then compare the second coordinate. So an earlier
label would have sufficed when issuing a later
one, a contradiction.

### An effective bound

Use m ≥ 1 bounding the number of slots at one
callback and N ≥ 1 bounding R. Enumerate the tree
of histories starting empty. At each extension

* add at most 2m events with colours from the
  two directions and nonempty subsets of r
  indices, with arbitrary earlier parents,
* compute the certificates, and
* choose from one to m new labels, with the
  appropriate events from this batch and
  disjoint supports, **each** failing the lookup
  against earlier batches.

A new label uses at least one event. This is a
finite branching rule. The lemma excludes every
infinite branch, so breadth-first enumeration
ends by the infinite path lemma for finitely
branching trees. Let D be the maximum batch
depth computed, and put

```text
L = m D
d = N 2^(r(m+1)L) + 2 .
```

The history is local to a path. There are at most
L issued labels there and r(m+1) prefix sets
per joint key. Count one promotion per first
joint key and allow for class losses. Replays
add no promotion, even on a call whose batch
is forgotten. All words are on the bounded
retained slots and can keep just first readings.
The Θ terms have fixed descriptions with E an
inside answer, and the fresh tests need only
unary parameters. Use [inside synthesis](cuts.md#2-a-finite-obstruction)
and the [operation library](colours.md#3-a-finite-list-of-operations-for-the-syntax)
for these and the siblings, with the earlier
unary word places. Apply [bounded promotion](promote.md#6-termination-and-scope)
as in [the vector proof](vectors.md#from-a-budget-to-simultaneous-returns).
The descent is by class count and original
global depth with finite edits and descent to
proper subterms at local heads. All comparisons
are on arbitrary arguments, so persist under
duplication and fresh binding.

On rejection use zero. On acceptance print a
witness or enumerate fairly to one. With q
before inputs, h the ground head height after
expansion, pure filling if needed and long
normalization, and B ≥ 1 bounding [tests per
child per row](tokens.md#2-a-smaller-kind-of-move),
use `(q+r) B^h`. Take maxima over preparations.
This bounds simultaneous local returns in
**some** solution. No practical size estimate
for the history tree is claimed.

## 7. A replay needed on the other arm

Use `P = o → o → o`, `S = o → o`,
`C = P → S → S → o`, L,R the two projections,
D a constant miss at the displayed type and
`K a = λz.a`. Let y and w be distinct globals
of type `C → o` with the same supplies. Use
e with arguments x,s,t,h,u,v of types P,S,S,P,S,S,
two unary globals a,d, one flag of type P
and the spare. Consider

```text
y (λx s t. w (λh u v. e x s t h u v)) .
```

The globals y,w have order four, e order three,
and the abstraction has order five. Supply

```text
       y c = w c                   e x s t h u v
A      c L I D                     g (λz.x (s (h (u z) b)) b)
B      c R D I                     g (λz.x b (t (h b (v z))))
U,V,Z  c D D (K (c L D I))         v (h (t (x p b)) b)

       a     d     flag
A      I     D     D
B      D     I     D
U      I     H     L
V      H     I     R
Z      I     I     D
```

Use a for Θ_A with T_A = {U,Z}, d for Θ_B with
T_B = {V,Z}. U,V are distinguished by the flag.
Each is compatible with Z. On erased pairs relate
two ground answers if they agree whenever both
differ from b. Lift at arrows by preserving related
inputs. The common y,w,e preserve the relation
by their expressions, and each other differing
entry has a constant miss on one side. Thus no
query yields opposite holes in either pair.

In fact **no single query over the globals** can
choose opposite holes on d_A,d_B and give a hole
or p at Z. On the triple d_A,d_B,Z require equality
of the first two ground answers whenever none of
the three is b. Lift as before. At a y or w call
the three first arguments passed to c are related
since the last is D, the next triple since the
middle is D, and the third since the first is D.
For e the dark answers miss. The remaining globals
and common ground names preserve the relation too.

In the displayed witness the longest ordinary paths
are t then x at L, and v then h at L. At Z the
event t at B precedes x at A, and similarly for
v,h. There are no sibling tags. The first saved
block has names X,S₀,T. A test of T can be
replayed at v. With this established the test
of X is safe at the left arm of h. Indeed the
first outer test on (T,X) is (H,D), the next
is (I,H), then (I,L). When stopping at T we
must reach that stop before testing X.

The [typed control](forest.py) compares both
copies at each application. It uses a at the
left arms, d at t,v, and the two extra diagonals
just described. Skipping the replay of T at v
but keeping X at h loses Z. Moving T also
into the left arm of h loses A since T misses
there. Omitting both extra tests works in this
small term without further users of the label.
It gives no reason to assume that X is available
when h projects.

## 8. Checks and limits

Run `python3 -B forest.py` here. The 25 typed
rows use long normalization, a finite observer
and head reduction. There are 5,216 prefix
tests and 21,760 four-event histories on two
indices. Among 5,472 replay scans with binary
outcomes and a miss on unavailable prerequisites,
168 miss in reverse order. The toy history tree
has batch depths zero through seven with counts
`1, 6, 40, 138, 384, 808, 944, 448`.
It uses one index, a single choice per batch
preceded by at most one restricted unary and
at most one old choice as common parent. The counts
are checks of these restricted rules only.

For a limit consider two distinguishable indices
on the same arm. On one the path takes a full
unary u then w. On the other it takes a different
full unary v then the same w. Assume no index
has been discharged. With just these slots,
no parent events and no tags, the first stops
on (u,v,w) are (H,D,D) and (D,H,D). No first
diagonal is safe on both. An empty word would
incorrectly certify w. Thus the local replay
test can fail even with no tags. There might
be a different before reduction or another
method for that input.

The termination proof uses that **all** parents
of a test can be certified on the same set of
inputs. It does not justify combining one
prerequisite known only on U with a second
known only on V. More general simultaneous
tests, and more before erasures, remain open.
