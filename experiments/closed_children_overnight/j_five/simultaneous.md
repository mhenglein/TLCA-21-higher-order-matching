# Replaying several tests in different orders

**Draft return bound for [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).**
At the identity child J, take at most two distinct erasures
of the before requests. Allow arbitrarily many inside requests,
callbacks and slots. The finite test in section 2 gives a
computable sufficient bound on simultaneous local returns.
It allows the two readings

```text
U      u  v  (f,left)
V      v  u  (f,left)
```

even when no test of a single old slot is safe to start at
the left arm. Replay the old u at the **new u**, the old v at
the **new v**, and the old f at the new left arm. Each reading
runs those checks in its own order. A reading can stop at
any of them. In [the example](#7-opposite-orders) one must
also check a third reading coming from a return before the
binder.

This changes the [earlier dependency argument](forest.md).
It drops the local word test there, adds full unary slots
to the comparison and uses a **directed graph with possible
cycles**. A comparison at one arm can require comparisons
at several other slots. Termination uses inclusion of finite
sets in several coordinates simultaneously. Section 8 states
what is still missing. This is ordinary mathematics with
[bounded checks](simultaneous.py), without independent review
or Lean verification.

## 1. Setting and reductions

Use one atom o of order one, with
`ord(A → B) = max(1+ord(A),ord(B))`. Use αβη equality, long
normal forms and simultaneous substitution avoiding capture.
Put `S = o → o`, `I = λx:o.x` and `g : S → o`. The target
`J = λg.g I` has order four. Unknowns have order at most five.
Use the [preparation](rows.md#3-removing-nesting-from-the-input)
for repeated and nested occurrences and the
[spare convention](uniform.md#1-scope-and-the-spare) for open
or closed pure witnesses.

A prepared list asks for a single ground term on its leading
parameters, called globals, and a spare b. The term cannot
write g or the inside pin p. On before requests the globals
are over b,g and the goal is g I. On inside requests they
are over b,p and the goal is p. Erase g to `λz.b` and p
to b. Group the q before requests by α-equality of the
erased long tuples. Write A,B for the two classes and dᵢ
for their erasures. Keep all r initial inside indices t.
With fewer classes use [restart](retry.md), and with no
ground query selecting opposite holes on d_A,d_B use
[the union proof](union_probe.md). For indices t,t′ call
them compatible if no such query selects opposite holes
on their erasures. This is a pair condition, decidable by
[inside synthesis](cuts.md#1-a-fixed-finite-family-of-global-tests)
using the project's projection decision based on Padovani's
cellularization.

Here are the facts used from the [setup for replay](forest.md#2-readings-at-one-application).

* At any cut keep track of a successful **written** term.
  Its older locals have promised values implemented by
  expressions on the actual variables, using comparison by
  [preservation of hits](rows.md#1-terms-and-levels) on
  denotable arguments, including on shifts. A slot of
  type `oᵏ → o` has a projection or a constant, D at b
  or H at p inside. A quiet tuple has no hits. A slot
  branches if k ≥ 2. Ordinary rows descend from an initial
  t. Reserved rows come from shifts of a before request.
* Use the [same preliminary alternatives](domains.md#1-finite-hypotheses)
  as for replay, with **no partition** of the inside indices.
  At a global y try all successful before cases with
  [sparse moves](sparse.md), using one quiet test per
  continuing class. Darken the head and the other arguments
  when the body of the active callback supplies g.
  Trim to all first readings on the way to g and to its
  bound x, taking the union within a class. Retain the
  shifted tests. Loss of a class, including a split,
  costs at most one full block per child. If an early
  direction is missing on the other quiet tuple, use
  [class removal](union_probe.md#3-removing-one-class).
  An earlier opposed name read before g in the parent
  permits the same reduction there.
* Use [single-slot edits](retry.md#5-what-remains-on-an-arbitrary-list)
  whenever possible, also in the other arguments. Test
  their resulting heads too. Thus at a remaining step
  keeping both classes, all branching slots are in one
  callback c. Each has two opposed quiet directions
  needed first **under g**. Name these arms by A,B.
  Write δᵢ for the quiet tuples. The words Wᵢ read in c
  up to g use only **full** unary slots, meaning I in
  both tuples. A unary missed on exactly one class will
  be named by the other class. With no branching slots
  one can use the usual unary operations.
* Write `Y_s(c)` for the supplied head with the other
  arguments, or siblings, set to s. Obtain E solving
  the current parent inside rows by inside synthesis.
  The written parent witnesses existence. Apply the
  [preliminary term K](prefix_cost.md#the-preliminary-term)
  before the new calls. It transmits on the quiet
  assignments. Keep only rows on which it transmits.
  On every surviving ordinary row the empty path is
  named even with older branching variables missed,
  unaries I and ground names b in the siblings.

Follow the successful answer using the alternatives
just described. In the finite test allow all possible
before data, requiring a successful alternative for
each case and the same requirement on the resulting
edited heads. There are finitely many edits by the
decreasing vector of callback counts in the restart
proof. Copies have fewer branching slots than the
callback being edited. The test below concerns just the remaining
steps with branching. No restriction on reuse of a
supplied function or an argument is imposed.

## 2. The finite test

A path π consists of distinct positive-arity slots with a
chosen arm of each. Write `Bπ(z)` for following the path
to z, with b elsewhere, and `Tπ(z)` for p elsewhere.
Include the slot binders. Say π is **named** at t on s
if `Y_s(Bπ(z)) = z` there with a fresh ground z. One can
equivalently use T. With all the other leaves replaced
by distinct holes, the answer could only be b, p or a
hole. Substituting b or p in the other holes can give
z only if the open result was already z. Shorter prefixes
are named too, by shortening with p in T and b in B.

Take a record R containing the head and active position,
the two δ's and W's and, per t, a path ρₜ named on some
denotable siblings there, or absence. Test all such
records. On a compatible pair it suffices to test
prefixes of one list. The justification is in section 3.

Make one vertex per unary transmitting on at least
one quiet tuple and one per quiet arm of each branching
slot. Thus the two arms of a slot give separate vertices.
The following optional filters can help. Fix their choices
per R. For a vertex a use a set Tₐ of indices and a
ground expression Θₐ(z,E) over the globals, b and
two holes. Require

* transmission of z with E at b on each dᵢ using
  this vertex, including both at a full unary,
* transmission or p at each t with E at p,
  requiring p outside Tₐ.

Use all indices and identity to omit a filter. This is
the [positive query test](forest.md#3-a-more-general-finite-test).
Only the sets matter in the finite record. Keep one
realization for each choice used.

Shorten ρₜ just **before** its first entry with no
vertex, or a vertex a with t outside Tₐ. Use the
empty list for absence in building the graph.
The support Sₐ is the set of indices retaining a.
For t in Sₐ let πₜₐ be the prefix through a inclusive.
Say a is free of older requirements if

```text
Y_bottom(Bπₜₐ(p)) = p                  for every t in Sₐ,             (1)
```

with all siblings constantly b. This holds for empty
support. Make directed edges a → v for successive
letters of each shortened path. Call these ordinary
edges. Also include the edges for successive letters
of both W's. **Allow cycles** in either graph.

Here are the two checks. Require choices passing them
on every record.

1. Each vertex has pairwise compatible support or
   satisfies (1).
2. For each edge a → v from a W, require ordinary
   reachability of v from a, or (1) at a.

There is **no condition on the order in which different
paths read these slots** in check 1. Check 2 is automatic
if every full unary satisfies (1). All checks are on
finite data by the [denotable tables](rows.md#2-computing-the-finite-data)
and the finite library. In particular, (1) does not
quantify over older variables.

## 3. Facts needed at a vertex

Here and below we use the following
[reading argument](short_save.md#the-path-for-one-row)
on an actual step.

On a surviving ordinary row, start with the empty named
prefix ν. For the next slot v in the reduced written
callback test `Y_s(Tν(v z₁ ... zₖ))` on separate names.
A name extends ν by that choice. On p finish before v.
A b is impossible at a reached slot by monotonicity and
success. The endpoint in the written callback, if
reached, must be p since `Y_s(Tν(b)) = b`. Read a slot
only once on each path. Constants end its first reading
and a repeated projection takes the same arm.

Maintain that projections of an older written branching
variable x agree at a fixed index and across each
compatible pair where both project. They select the
quiet arm of one of the two classes. This is initially
vacuous. As in [the common reading proof](short_save.md#compatibility-across-inputs),
the named readings at the same or compatible indices
are prefixes of one list. In brief, set earlier slots
to common nominal projections wherever possible, old
unaries to I and old ground variables to b. Actual
entries can cut the common readings at constants.
If different fresh heads were reached, assign them
opposite holes after the common prefix. This gives
a forbidden separating query. For a named probe put
unary tags around the older branching occurrences
in the siblings. The result is a word on the tags
ending in the name. Any visited x must project on
a row naming the probe. Deleting the tags and taking
nominal projections preserves that name. Different
names, or use of a tag on only one nominal reading,
would again separate the two erasures. For the last
claim make just that tag constant at a second hole.

Use the longest reading at t for ρₜ. Record as tags
of each named prefix the older branching variables
needed in this probe of the siblings. They persist
on extension. Missing at a visited tag loses the
shorter probe even at p. If unused on the longer
probe, missing there would preserve the longer hit,
contradicting the comparison with the shorter one.
At a vertex satisfying (1) the prefixes through
it need no such tags. Indeed even missing at one
tag still gives siblings dominating bottom.

### Data from earlier steps

An older x that has ordinary projections has an
associated label. It consists of a pair of disjoint
supports indexed by A,B, an expression P on two
holes and one earlier event per nonempty support.
A stored event is a pair (stored step, vertex) and has a
certificate, a finite set of event numbers. Its fact
is a particular projection of a particular retained
physical slot. All data are fixed when stored.

* P selects by class on the dark quiet assignments.
* On ordinary rows of t in the support of i, if all
  facts in the associated certificate hold, P selects
  i. This implication only concerns those rows.
* Every row projecting at x is in the indicated
  support for its direction and satisfies that
  certificate. We keep the one label of x even if
  the set of rows shrinks.

At a vertex v take the earlier event of each of its
tags, in the direction required there. These make
one set of **parents** of v. By check 1 this set
is common to all t in Sᵥ. Indeed in the compatible
case the whole prefix through v is the same there,
as are its tags and their directions. In the other
case the set is empty. Write Dᵥ for the union of
the parents' certificates, empty for no parents.
On each actual ordinary reading through v the
facts in Dᵥ hold. The tags had to project.

For every directed edge a → v we have

```text
parents(a) ⊆ parents(v),              Dₐ ⊆ Dᵥ .                        (2)
```

For an ordinary edge use a witnessing path. Its tags
persist and the direction of each persists. For a W
edge apply check 2. In particular the sets in (2)
are constant around a cycle. We do not claim that
each **row** reaching v also read a. Different rows
can reach v through different slot orders.

## 4. The comparison

Use i,j for step numbers in this section. A new step j
makes one event `(j,v)` per vertex v in R. It can use
events in earlier stored steps. Number the events in a
step in any order. They have no parents **within** it.

For v let Anc(v) contain v and every vertex from which
a directed path to v exists, using **both** kinds of
edge. Write `i ≤ᵥ j` if i is earlier and stored, its
record is R too, and

```text
Dᵢₐ ⊆ Dⱼₐ                 for every a in Anc(v).                      (3)
```

Thus `i ≤ᵥ j` implies `i ≤ₐ j` at every predecessor a.
Test **all** coordinates in (3), including costs at a unary read
by just one of the two before words. Define

```text
Kⱼᵥ = Dⱼᵥ ∪ {(j,v)} ∪ {(i,v) | i ≤ᵥ j} .                              (4)
```

This is the certificate of `(j,v)`. It requires just
the current slot fact and the corresponding older
ones in addition to the inherited requirements.
There is no dependence on a proposed K at another
vertex of this step.

**Transitivity.** If an event h belongs to Kⱼᵥ then
its entire certificate is included. For h in Dⱼᵥ use
induction on the older parents. For h = (i,v) in the
last set, (3) gives Dᵢᵥ ⊆ Dⱼᵥ. Transitivity of the
coordinate inclusions adds every event replayed by
h. The assertion for h = (j,v) holds directly.
All events in Kⱼᵥ have supports containing Sᵥ, by
induction on the parents and equality of records.

### Where the facts come from

Use [one joint call](prefix_cost.md#joint-placement)
per distinct key. The key consists of R and, per
ordinary index and **all** its original named prefixes,
the sets of labels used at their tags, with directions.
This array includes prefixes past any shortening.
At the first use of the key bind a full block Fⱼ
by an outer application of the head. At a reuse take
the already bound block. In the outer siblings put
each tag's P at its two quiet arms with b elsewhere.
At unused earlier branching variables use a separator
on the two dark tuples in the same way. Put I at
earlier unaries and b at ground. The replacements on
a given x are identical across the siblings.

On an ordinary row use for that block the path tests
of the longest prefix for which all recorded tag
certificates up to that point hold. A path test
passes a strict prefix then gives H at the next slot,
or passes the entire path. Give D elsewhere.
These are the minimal positives of `Bπ(p)` for the
paid prefix π. Even the empty prefix is affordable
by K of section 1. For a longer prefix take one
row naming it and give D to the unvisited branching
names. It still gives the name. The visited names
are given their directions by the labels on the
paying row. Unaries used on the probe were I and
no old ground variable could return the name.
Thus [substitution in the siblings](vectors.md#substituting-in-the-siblings)
pays for the path tests. On reuse the original
certificates and physical entries persist on
descendants. In particular this payment covers an
actual named reading even if the reading at placement
was shorter.

Here is the exact implication used below. For a
vertex v and any t in Sᵥ, if the facts Dⱼᵥ hold
on an ordinary row at t, then Fⱼ there restricts
to a path test of πₜᵥ. Indeed all tags through v
are paid, using persistence on extension. Restrict
a test paid farther to this prefix. On the
corresponding before shifts and reserved rows
of class a the full unaries of Fⱼ along Wₐ likewise
give the whole passage or a stop. This is the
[before payment](vectors.md#before-and-on-reserved-rows).
On a new outer shift require a stop. On older
reserved rows the outer siblings can pay for
`Wₐ p`. Replace g in the active callback by the
constant p, miss at all older opposed names and
then raise old unaries to I. No older opposed
name was visited in the parent before g. Restoring
their implementations can therefore only help.
Rows created by a later shift retain the earlier
quiet entries.

Take the **fact** of `(j,v)` to be that Fⱼ at the
slot of v has its recorded projection. On a test
we use the entries of the prescribed path tests,
including D at unused slots. One physical variable
can carry several event numbers.

## 5. Replaying the checks

At v let Lᵥ be the composition of the diagonals of
that slot of Fᵢ for every `i ≤ᵥ j`. Use increasing
order and identity for an empty list. A diagonal
gives the same argument in all positions. It
transmits on a projection and returns the constant
at a miss or hit. Put `Jᵥ(z) = Θᵥ(Lᵥ z,E)`, writing
Θ with the argument to transmit first.

Use a fresh call with the actual siblings and
fresh block h. Implement the written slots as
follows, omitting indices on Fⱼ where clear.

```text
ground                     hₛ
unary with vertex v        hₛ (Fₛ (Jᵥ z))
unary missed on both       hₛ E

diag(z)    = hₛ z ... z
trialₖ(z)  = hₛ E ... z ... E                      (z at k)
Xₛ(z₁,...,zₙ) = diag (Fₛ b₁ ... bₙ)
bₖ         = trialₖ (Jᵥ zₖ)       for the vertex v of arm k
bₖ         = E                     for every other arm.
```

Only unary functions of h need pass to the recursive
body, using a constant unary at ground. The retained
F's stay at their original arities. As usual the
promises for the written body can be lower than
these implementations.

**Ordinary rows.** Use the fresh positive tests of
`Tρ(p)`, or `Tρ(w b ... b)` at a last unextended w,
for the actual reading ρ. These suffice by the
definition of the reading. A fresh H wins first.
On a fresh projection the corresponding Fⱼ slot
is reached on the paid prefix. If an earlier paid
slot stopped, the comparison already hit. Otherwise
the slot hits or selects the intended arm. A fresh
disagreement or an arm with no vertex gives E,
which hits. A filter can end the comparison here
too, and it does so at every excluded index.
An unextended slot only needs its fresh H.

At a surviving agreement at v the facts Dⱼᵥ hold.
For each replay `i ≤ᵥ j`, Dᵢᵥ holds as well. The
older Fᵢ therefore pays the path through v. If any
slot a preceding v on **this** path had stopped
in Fᵢ, its diagonal was replayed at a by (3), so
we could not have reached v. Consequently at v
that diagonal hits or transmits. In the latter
case its projection is the recorded one. This
proves by induction along the actual reading
that all the replays are safe, and every written
projection promised at v establishes **all**
of Kⱼᵥ. There is no induction around a cycle.
Only events earlier in the path are used in the
induction.

Promise the projections passed and the first
required hit, with misses elsewhere. This suffices
for the original written callback. The projections
agree across compatible indices by the common path
property, as required in section 3.

**Quiet and reserved rows.** On both identical
quiet tests fresh and saved entries agree. A
replayed diagonal is from the same R, so it
transmits at every required projection. On a full
unary both classes can use it. At an opposed
slot only the chosen arm's check runs. The filters
preserve transmission there.

For the [comparison on a shift](recheck.md#4-shifts-and-the-bound)
only the full unaries of Wₐ matter. On older
reserved rows the written callback follows a
prefix of that word ending at b or p. Earlier
variables may stop the path. They cannot replace
the g erased to b at its end by further tests.
Use the minimal positives of that actual prefix
inside. At a fresh shift require a stop on Wₐ.
At an outer shift the fresh call can use the
whole word or a stop. Consequently a first hit
is available before any miss in the two current
blocks, with a stop required for a new shift.
For each extra replay at a letter of Wₐ, (3)
requires replay on all preceding letters of Wₐ.
Thus any stop in that old block before this
letter has already won. At this letter we get
a hit or transmission. This is exactly why the
graph must include the W edges. No order relating
W_A to W_B is used.

### Labels after this step

At each branching slot with nonempty support,
take the pair of supports of its two vertices.
If an older label has these same supports and
its event for each nonempty arm belongs to
the corresponding new K, use the older label.
Transitivity justifies its whole certificate.
Otherwise make a label with those new events.
Use the current F slot as P, placing the two
holes on its quiet arms and b elsewhere. Its
own event fact suffices to give the indicated
direction. With both supports empty no label
is needed.

Compare with the history preceding the step.
If any label was made, retain its entire step
and new labels. Otherwise omit the step from
the event history. Keep **all** placed joint
blocks available by key, even when no label
was made. All labels used in keys belong to
retained steps.

## 6. The bound

Order events by membership in the later certificate,
including equality. This is reflexive and transitive.
Every parent precedes its owner in this order.
Moreover every parent of **any** coordinate a in
Anc(v) precedes (j,v), by (2). This last fact is
essential for using a vector of comparisons.

**Lemma.** In any infinite history of retained steps
the event order is a well-quasi-order. Every infinite
sequence has an earlier member below a later one.

Use the [minimal bad sequence argument](forest.md#6-why-only-finitely-many-batches-are-stored)
following [Nash-Williams](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/abs/on-wellquasiordering-finite-trees/F0EA9810607357E1FE47823CCFA79E00)
for [Kruskal's tree theorem](https://doi.org/10.1090/S0002-9947-1960-0111704-1).
If the claim fails, choose a sequence without a good
pair, each time choosing the smallest event number
still admitting an infinite such continuation.
Collect the parents in all ancestor coordinates
of the chosen members. This collection must be
well-quasi-ordered. Otherwise take a bad sequence
from it, passing to increasing owner positions in
the original sequence. This is possible as each
owner has a finite list and members of a bad
sequence are distinct. Keep the original prefix
before the first such owner and append the new
sequence. No member of that prefix can precede
one of the new members, since it would precede
its owner. But the replacement at the first
changed position has a smaller event number.
This contradicts the choice.

Pass in the original sequence to increasing step
numbers and a fixed record R and vertex v. Order
finite sets of parents by requiring each member
of the first to be below some member of the
second. This is a well-quasi-order. Otherwise
some member of the first set is escaped by
infinitely many later sets, since it is finite.
Repeat on those sets to get a bad sequence of
members. Finite products also preserve the
property, by passing in each coordinate to an
infinite increasing subsequence using the infinite
Ramsey theorem on pairs.

Apply the product result to the tuple of parent
sets indexed by Anc(v). For a good pair i,j every
Dᵢₐ is included in Dⱼₐ on these coordinates by
transitivity of certificates. Thus (3) holds.
By (4) the original sequence has a good pair,
which proves the lemma.

If infinitely many steps were retained, choose
one new label from each, passing to equal support
pairs. The finite product argument on the one or
two events of each label gives a pair in which
the earlier label could have been used instead.
This is a contradiction.

**Computing a number.** Enumerate R with the
chosen filters, paths, vertices and graph, and
let N bound the number of records. Let m bound
the slots per callback, using N,m at least one.
Generate the following finitely branching tree
from empty history.

1. Choose R. Give each vertex any subset of the
   earlier events as parents, with each parent's
   support containing the vertex support. Require
   the parent inclusions of (2). Compute (3),(4).
2. Retain a nonempty set of at most m new labels,
   each given by the vertices of one branching
   slot with at least one nonempty support.
   Each must fail the lookup in section 5.
   Use one such extension for every possibility.

The proof applies to this abstract tree since no
semantic property beyond these rules entered the
lemma. It has no infinite path and so is finite.
Breadth-first enumeration returns its maximum
depth H. Let L = mH. A key has one set of
label-direction pairs per index and prefix.
A sufficient promotion budget is

```text
d = 2 + N · 2^(2r(m+1)L) .
```

Indeed only the interval keeping both classes
uses these keys. It has at most L labels, r(m+1)
array entries and one placement per key. The
two extra blocks allow losses of classes.
With fewer than two classes use restart.

Use the [bounded promotion calculation](promote.md#6-termination-and-scope)
as in [the earlier bound](forest.md#6-why-only-finitely-many-batches-are-stored).
For clarity, the number d is computed **before**
using that decision. The inside-only auxiliaries,
the preliminary operation and the siblings can
be synthesized with bounded shapes apart from
[words of older unary names](colours.md#3-a-finite-list-of-operations-for-the-syntax).
In each such synthesis the old full slots are
among the bounded globals. The availability of
the required positive tests follows from the
written implementations above. Replays have
bounded length on the retained slots. Descent
is by class count and original global depth
with the finite edits and passage to proper
subterms at local heads. No auxiliary requires
a recursive solution of the original problem.
The resulting finite operation library and
promotion budget cover some successful answer
whenever one existed. In the other direction
the decision checks expressions that print to
genuine terms. Restore any darkened occurrences
by monotonicity.

On rejection use zero. On acceptance take a
printed witness or enumerate after deciding yes.
Expand the definitions, fill the spare in the
pure convention and take long normal form.
With h its ground-head height and M ≥ 1 bounding
child tests from one row in the
[original single-source moves](tokens.md), use

```text
(q + r) M^h .
```

This bounds all rows and hence all simultaneous
local returns in some original derivation.
Use maxima across the finite preparation choices,
and sums if holding several lists at once.

## 7. Opposite orders

Use `P = o → o → o`, `C = P → S → S → o`. Let L,R
select the left and right argument. Use D at each
arity, `K a = λ_.a`. The globals are

```text
y : C → P → o
e : P → S → S → P → S → S → o
b : o .
```

They have orders four, three and one. The following
body, abstracted over the globals, has order five.

```text
y (λx s t. y (λh u v. e x s t h u v) x) R .
```

Use these two supply expressions.

```text
F(c)   = c D (K (c D I (K (c L I I)))) D
Gⱼ(c)  = c D D (K (c D (K (c j I I)) I)) .
```

The requests are as follows. A,B are before, the last
three inside. The spare has its usual value.

| Request | y c d | e x s t h u v |
|---|---|---|
| A | `c L I I` | `g (λz.u (v (s (t (h (x z b) b)))))` |
| B | `G_R(c)` | `v (u (t (s (g (λz.h b (x b z))))))` |
| U | `F(c)` | `u (v (h (s (t (x p b))) b))` |
| V | `G_L(c)` | `v (u (h (t (s (x p b))) b))` |
| T | `c (λl r.d b r) D D` | `h p p` |

In the two actual calls, naming the unaries by
position, the quiet tuples are (L,I,I) and (R,I,I).
The words up to g are empty and (v,u). At U the
named path is (u,v,L), at V it is (v,u,L), and
at T it is (R). In the second call, T needs the
old x in the sibling. The two earlier requirements
at the left arm are empty. Thus the first left
event compares with the second, including the
coordinates u,v. The earlier right event also
supplies its fact through the parent at T.

**The finite test applies to this list**, beyond
those two actual calls. A surviving branching slot
must be the first slot of c, since d binds only
ground variables. An edit removing that one slot
leaves no branching. When it remains opposed,
the only nonempty named paths at U,V are prefixes
of the displayed paths. At each restart the first
available letter is forced by misses. At T only R
can be named, depending on the sibling. Use identity
filters. Every slot except the right arm satisfies
(1). Every right-arm support has at most one member.
Every W edge starts at a unary, so check 2 holds.

**Why the earlier test on one arm can fail.**
On the actual paths U and V the only old events
before the left arm in [the previous rule](forest.md#3-a-more-general-finite-test)
would have been restricted unaries or other
branching positions. There are none. The first
stops on (u,v,f) are (H,D,D) and (D,H,D).
No first diagonal is safe on both. An empty word
would certify a projection of f at a miss.

Even the optional filters there cannot remove
either index from this arm. On this pair of
tests a query transmitting z on the dark A with
E at b cannot return p at U or V with E at p.
To see this, use the flat order on b,z,p with
b least, lifted at arrows by preserving the order
on denotable arguments. Both U and V have a
common upper bound with that A, separately.
Use y from A, e from the inside request and E
at p. The erased e of A is bottom. For any
denotable c we have

```text
F(c) ≤ c L I I                   G_L(c) ≤ c L I I .
```

Indeed writing w for `c L I I`, any call on
slots obtained from (L,I,I) by missing some
and replacing some by constants at w gives b
or w. Follow the ground tree of c until the
first such constant or the original leaf.
This also works with constants at b. Apply
this twice in each formula. The comparison
on ordered arguments follows by monotonicity
of the upper expression. The order used here
is preserved under substitution by induction
on terms. A query returning distinct maximal
ground names below one common answer is
impossible. Meanwhile U and V can be distinguished
from each other by e with u,v constant at opposite
holes. This is a limit of that earlier test at
the record, without ruling out other methods.

**Replay on the term.** For a short check keep
both outer calls. Use E = `e L I I L I I`. At
the first call let the saved block be X,S₀,T₀
and the fresh one x,s,t. Pass

```text
x′ l r = x w w             w = X (x l E) (x E r)
s′ z   = s (S₀ z)          t′ z = t (T₀ z).
```

At the second use X in the outer sibling, x′ in
the fresh one. With saved F,U₀,V₀ and fresh h,u,v
use

```text
h′ l r = h w w             w = F (h (X l l) E) (h E r)
u′ z   = u (U₀ (S₀ z))     v′ z = v (V₀ (T₀ z)).
```

Here the right fact is already inherited from x.
Omitting a further right replay is safe here.
Equivalently insert `X r r` in place of r in the
right trial, as in the full rule. All readings
of that trial requiring passage have X at R.
The first-order arguments of e are the primed
ones. With the left replay `X l l` present, omitting
either unary replay loses U and V. Keeping S₀
alone there also loses **B**. That is a check of
the reserved-row issue. Omitting all three happens
to work on this short term, without establishing
the required left certificate.

## 8. Checks and outstanding cases

Run `python3 -B simultaneous.py` here. The checks use
the local long normalizer, finite observation and
separate head reduction. There are 35 typed rows, including the full right replay.
The finite comparisons use 2,380 predecessor-closed
choices of replay, with 16,476 ordinary and 5,060
shift checks. In 2,856 four-step histories there
are 710 cases where looking at the final cost
alone would add a comparison disallowed by an
earlier coordinate. For example on u then f,
an older call may need x already at u, the new
one only at f. At equal final cost one would
replay f without u. A stop (H,D) of the older
block would miss at f. The small two-record
history tree has counts 1,2,7,9,5,1 by depth.
These are bounded checks of the local rules.

The argument uses **one common parent set per
vertex**. If x is needed only on U and another
older variable only on V at a shared arm, a fact
about x on U need not hold on V. Neither (2) nor
the well-quasi-order argument justifies taking
the union of those requirements. The same issue
arises on a W edge linking otherwise unrelated
prefixes with different costs. A sufficient bound
for all order-five inputs at J remains open here.
