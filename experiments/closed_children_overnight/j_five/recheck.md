# Rechecking an earlier choice on the selected arm

**Draft theorem at J.** In [the result with two
conditional choices](anchors.md) drop the condition
that a new mixed choice can be saved without a
shift. Allow **arbitrary other supplies**, including
all edited heads, callback arities, orders of tests
and dependencies of earlier variables. Keep only

1. at most two different before erasures and at
   most two groups of initial inside inputs, and
2. the [two initial choices](anchors.md#two-initial-calls)
   when both counts are two.

These give a computable sufficient bound on
simultaneous local returns. This is an ordinary
mathematical argument for [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).
It has [bounded checks](recheck.py), no independent
review or Lean verification. The general case
remains open.

The issue was that an extra saved call can itself
require a new return on the way to g. A test
delayed until a later branching arm need never
run on that return. Use the block already saved
for the joint comparison. To use its projection
again, first repeat the checks that used to be
guaranteed by older variables. Those checks
can run in just one arm. Build them once in
chronological order.

## 1. Setup and the stronger invariant

Use one atom o of order one, arrow order
`max(1 + domain order, range order)`, long forms,
αβη equality and simultaneous capture-free
substitution. Write `I = λx:o.x` and
`g : (o → o) → o`. The target `J = λg.g I`
has order four. Use [the two-level preparation](rows.md)
for unknown order through five including repeated
and nested occurrences, with [pure and open
conventions](uniform.md#1-scope-and-the-spare).
The sought ground body can use its parameters
(globals) and a spare b, never g or p. Before
requests give globals over b,g and require g I.
Inside requests give them over b,p and require p.

Group before requests by identical long tuples
up to α after erasing g to constant b. Call
the two erasures d_A,d_B. Within either inside
group require that no two tuples with p erased
to b can return opposite holes on any ground
query using the globals, b and the holes. Use
[the finite tests](anchors.md#1-conditions)
for the partition and the initial choices.
Two initial inside requests always satisfy the
partition condition. Use [restart](retry.md)
below two before classes and [the single-group
proof](short_save.md) with at most one group.

Use the [comparison by hits](rows.md#1-terms-and-levels),
including shifting before terms inside. Callbacks
are arguments of globals. Their slots have types
`oᵏ → o` with any k ≥ 0. Entries are D (miss),
H (hit, constant p inside) or projections. A
quiet assignment has no hits. A slot branches
for k ≥ 2. Descendants of an initial inside
index t are ordinary rows. Rows from shifts
are reserved.

Use the two initial calls as in [the earlier
proof](anchors.md#2-which-earlier-entries-suffice).
Write Pₐ for the binary entry of block a and
Uₐ for its unary entry. On dᵢ, Pₐ chooses i
and Uₐ transmits at least at i = a. On every
ordinary row Uₐ hits or transmits. Where it
transmits, Pₐ chooses a or hits.

### A label with a test for each arm

Keep the following data on retained entries.

* A support S of initial indices and a direction
  a(t) in A,B on S, constant within a group.
* An expression P on two holes selecting by
  class on the quiet before assignments.
* A unary test Gₐ for each used direction. At
  the quiet assignment of a it transmits. At
  **every** ordinary row of each t in S with
  a(t) = a it hits or transmits. If it transmits
  then P hits or selects a on that row.

No obligation is made on the opposite quiet
assignment of Gₐ. Its domain at t is transmission
of the indicated test. Tests use only the
retained variables. They keep these properties
on all descendants. They are actual unary
expressions, so a later use can check the
domain by applying the test. H ends the reading
successfully.

Use two fixed labels αₐ, with full support,
constant direction a, Pₐ and Gₐ = Uₐ.
All further labels will have different directions
in the two groups. Give them keys just (S,a).
Make at most **one** per such key along a path.

Follow a successful written expression on
promised entries, implemented by terms on the
physical variables dominating the promises.
As in [the earlier descent](anchors.md#2-which-earlier-entries-suffice)
every written branching variable x has two
opposed quiet arms. Ordinary projections of x
in one group agree and select one of these
arms. Preserve the following.

1. A projection in direction a has Uₐ transmitting.
2. If x projects in both groups in different
   directions, associate to it a label covering
   all the initial indices with such projections,
   agreeing there with those directions.
   Every projecting row passes that label's
   corresponding test.

A label can cover more indices than still
project. Restricting rows never introduces
new projections. There are no such x at
the start.

## 2. One placement per joint key

Use [the ordinary before alternatives](domains.md#1-finite-hypotheses)
without their additional inside tests. In
particular take class losses and single-slot
edits until a step retaining both classes at one
position has only opposed branching slots there
and none in the other arguments. A step with
no branching slot needs no new choice. We may
assume no older opposed variable is used in
the parent before reaching g. Otherwise remove
a class there. Use the quiet assignments δₐ
trimmed to the path to g and to its binder,
with all the shifted tests. Wₐ is the word of
first readings in the callback up to g. These
letters are unary and full, that is, they pass
at both quiet assignments. Otherwise an early
direction would allow a class loss.

At head y write `Y_s(c)` for the application
with c in the continuing position and siblings
s elsewhere. Use [the preliminary term](prefix_cost.md#the-preliminary-term)
with an inside answer E to the parent. It
transmits before and hits or transmits inside.
After discharging the hits it guarantees the
empty probe on every remaining ordinary row,
even with old branching entries set to D in
the siblings, old unaries I and old ground
names b.

Read the written callback by [named paths](anchors.md#at-a-remaining-head).
A path lists distinct slots of positive arity
and their directions. `Bν(z)` follows ν to z,
giving b off the path. `Tν(z)` uses p off it.
A probe is named if the application gives the
fresh endpoint z, equivalently with B or T.
At a fresh slot v after ν ask for
`Y_s(Tν(v z₁ ... zₖ))`. Extend by a returned
name or finish before v on p. Repeats take the
old direction. Otherwise finish at endpoint p.

For reference the consequences used below are
as follows.

* At one t take a longest path ρₜ with a marker
  for absence. Within a group all readings are
  prefixes of one list. At each common named
  prefix the same set of old branching names
  is needed in the siblings. Call these the
  tags of the prefix. Every naming row projects
  at every such tag.
* Indeed use the common older projections
  in a group and mark each old variable with
  its own free unary. Actual rows cut this
  reading at constants. A named answer needs
  all its tags to pass. Different names,
  different reached heads, or a tag occurring
  on only one of two named readings would give
  a separating query by assigning opposite
  holes. For the last case make that tag
  constant. See [the common reading proof](short_save.md#compatibility-across-inputs).

Take base record R of the head, position, δ and
W data and the ρₜ with markers. In outer siblings
make one substitution per older branching name x
for **all** probes at once. Use αₐ if one common
direction suffices on all prefixes needing x,
use its associated mixed label if both are
needed, and P_A if none. Route the holes to
the two quiet arms. Give the other old names I
at unaries and b at ground. The dark siblings
are preserved or improved.

Save this outer call's block F at the first
occurrence of a joint key. This key is R and
the array, per index and prefix, of the sets of
labels chosen for those tags. At each ordinary
row pay through the longest prefix ν for which
the indicated tests of all those labels on
all prefixes through ν pass. The empty prefix
is always available. Pay the minimal positives
of `Bν(p)`, namely stops at H after a strict
prefix, or full passage, with D elsewhere.

By [tag substitution](vectors.md#substituting-in-the-siblings)
the application hits at this callback. Indeed
give unvisited variables D on a row witnessing
the named probe. It still gives the name. On
the paying row the visited labels give the
required directions or H. Conversely every
actual reading is covered by the payment,
since projections imply domain membership.
At reuse all tests in the key keep their values
on descendants. So even a longer actual reading
is covered. This is the [joint placement](anchors.md#the-joint-placement)
with the new label convention.

## 3. Saving the choice and its test

Let h be the fresh block at the actual call.
Use [the arm formulas](anchors.md#3-the-tests-at-an-agreed-arm).
For clarity they are

```text
ground                        hᵥ
full unary                    hᵥ (Fᵥ z)
unary passing only on i       hᵥ (Fᵥ (Uᵢ z))
unary missed by both          hᵥ E

d(z) = h_w z ... z
vⱼ(z) = h_w E ... z ... E                 (z at j)
X_w(z₁,...,zₖ) = d (F_w b₁ ... bₖ)
bⱼ = vⱼ (Uᵢ (Jᵢ zⱼ))                    at quiet arm j of i
bⱼ = E                                    otherwise .
```

Set the further tests Jᵢ initially to I. They
will be placed separately for each opposed w.
On ordinary rows the actual fresh tests for path
ρ are the minimal positives of `Tρ(p)`, or
`Tρ(v b ... b)` when the last v is unextended.
On an extended letter h hits or projects.
A hit wins, then a joint hit wins. An unused
arm or fresh disagreement gives E. The test
in vⱼ after agreement therefore runs only
on its own arm. A unary missed on both classes
forces H, the U tests can only hit or pass,
and the unextended slot only needs a fresh hit.
This comparison is through the first hit.
Only promise those projections taken on the
reading and its needed first hit, with D
elsewhere.

### The support at a new w

Take S to consist of indices where ρₜ reaches w
through quiet arms and unaries transmitting on
at least one class. Include w in this requirement.
Its direction is a(t). Every potential projection
is covered. If the direction is constant or S is
empty, no mixed label is needed. Leave J at I.

Otherwise each arm occurring in S belongs to
one group only. Write σᵢ for its common prefix
through w in that group. Suppose on one such
prefix for i any of the following occurs with
j the opposite class.

* An earlier branch takes direction j.
* An earlier unary transmits only on j.
* A tag on a prefix through w needs direction j.

Put `Pⱼ` with z at i and E at j for Jᵢ.
It transmits on dᵢ. On actually reaching that
test, Uⱼ must have passed. In the first two
cases it was tested earlier, and in the third
the older variable projects on this row.
Hence Jᵢ hits. Leave the other arm unchanged.
At most one group can now project and the
initial labels suffice. In particular this
uses no assumption on the first **time** the
tag is read.

### The new test

In the remaining case, for each i every letter
strictly before w on σᵢ projects on δᵢ.
All tags on the prefixes through w there
need direction i. If a label (S,a) already
exists, use it. Otherwise make it as follows.

* Use F_w with holes on its two quiet arms
  and b on every other arm as its P.
* For each i, concatenate the **direction i
  tests of the earlier labels** in the joint
  key for all prefixes through w on σᵢ. Use a
  fixed enumeration without repetition. Then
  take the diagonals of the F slots strictly
  before w in σᵢ order. This word is Gᵢ. A
  diagonal applies its slot to copies of the
  same argument.

All the earlier tests in this word are required
on **every** t of S having direction i.
Indeed those indices name the very same prefixes
with the same tags, and there was one substitution
per x. If a label was used elsewhere too, its
support includes each t here with the right
direction. No test of the other group has been
inserted merely because its label occurred later
in the joint key.

Each earlier test transmits on dᵢ and passes or
hits on every such ordinary row, even a row not
naming w. On passage of this first part the joint
payment at F reaches w, by the very rule of
section 2. This implication also holds if F was
itself saved earlier. The diagonal part therefore
hits at a strict-prefix stop or passes. On passage
F_w hits or chooses the indicated direction.
Diagonals all transmit on dᵢ. These are exactly
the claimed properties of Gᵢ, P. No hypothesis
about the other quiet assignment of Gᵢ is needed.

Now set Jᵢ to this label's Gᵢ, also on reuse
of the label. It can be a label made at a
different head, with different slot arities or
quite different paths. It still transmits on
dᵢ and hits or transmits at every t of S with
that direction. It is only used at an agreement
on that arm. Thus every projection promised at
w passes the label's test. This reestablishes
both parts of the invariant.

This construction is acyclic. The new test
reads the F already supplied to this step, and
only invokes tests in its joint key. Those tests
existed before the joint placement. No label
for another slot of this call has to be cited.
When two new slots would have the same key, use
the first label for both. The test can be
expanded to a fixed unary word on the physical
retained blocks. On repetition of a diagonal
the earlier occurrence either stopped or
transmitted, so first occurrences suffice.

## 4. Shifts and the bound

No additional call is used to define P or G.
Put the preliminary term first. Inside it, if
the joint key is new, place the outer call
binding F around the fresh call. On reuse take
the fresh call directly. Siblings of the joint
call never need its bound variables.

On quiet tests the two copies have the same
prescribed projections. Only the selecting
class's U and J are read there, and both pass.
On the old reserved rows and all immediate
shifts the only letters needed are full unaries.
Exactly as in [the W comparison](vectors.md#before-and-on-reserved-rows),
a shift at F has a stop on Wᵢ. The fresh
call then has the stops or the full pass on Wᵢ.
At a fresh shift F is quiet or already covered
by the outer shift calculation. A later shift
retains quiet earlier blocks. On older reserved
rows F pays the word and the actual path is a
prefix ending in p or b. To see that payment,
give the surviving g constant p, miss at all
old opposed variables and raise old unaries to
I in the outer siblings. No opposed variable
was read up to g. Thus Wᵢ applied to p suffices
even allowing arbitrary entries at the old
opposed variables in these siblings. Reading
`hᵥ (Fᵥ z)` at each full unary, a first hit
precedes any miss. Neither E nor any G test
is needed here. On a new shift one of the
copies supplies the required stop. This is
why no extra quiet assumption is needed.

Let N ≥ 1 bound the base records R, m ≥ 1
bound the slots of a callback and r count the
initial inside indices. Use

```text
L = 2 + 3^r
d = 2 + N 2^(r(m+1)L) + 2 .
```

Each index can be absent or have either direction.
Thus L bounds the two initial labels and all
mixed ones. There are at most r(m+1) sets of
labels per joint key. Count the two initial
blocks, the joint keys and the class losses.
Fresh calls need only unary parameters in the
recursive expression. In particular G passes
just one ground argument and never receives
a recursive continuation as a functional argument.

Use [the finite calculation with d promotions](promote.md#6-termination-and-scope)
exactly as in [the vector count](vectors.md#from-a-budget-to-simultaneous-returns).
The old letter tests are fixed heads over the
retained blocks. The siblings and auxiliary
answers have bounded descriptions with earlier
unary words by [inside synthesis](cuts.md#2-a-finite-obstruction)
using the repository's projection decision
based on Padovani's cellularization. The actual
terms witness existence and the dark comparisons
transfer before by [erasure](sparse.md#1-inside-observations-of-an-erased-argument).
All replacements work under duplication and fresh
binding, at every supplied denotable assignment.
Induct on class count then original global depth,
with finite edits at a head and proper subterms at
a local head.

On rejection take zero. On acceptance print
a witness or enumerate fairly to one. For q before
requests, its ground head height h after expansion,
pure filling if required and long normalization,
and B ≥ 1 bounding [tests per child per row](tokens.md#2-a-smaller-kind-of-move),
use `(q+r) B^h`. Take maxima over preparations.
This gives a computable bound for some solution.


## 5. A shift that cannot be omitted

Use `P = o → o → o` and `S = o → o`. Take
the literal [initial calls](anchors.md#two-initial-calls),
L,R the binary projections and K constant
function formation. At y of type
`(P → S → o) → P → P → o` take

```text
A    y c d j = c (λl r.c D (K l)) I
B    y c d j = c (λl r.c D (K r)) I
U    y c d j = c D (K (d (c L I) b))
V    y c d j = c (λl r.j b r) D .
```

At e on x,s,r,t,f,u,h,v of alternating types
P,S take

```text
A    u (v (g (λz.x (s (r (f (h z b) b) b)) b)))
B    u (v (g (λz.x b (r b (t (f b (h b z)))))))
U    s (t (u (f (v (h p b)) b)))
V    s (t (f b (h b p))) .
```

Use

```text
Zᴬ (λx s.Zᴮ (λr t.
  y (λf u.y (λh v.e x s r t f u h v) f f) x r)) .
```

The first three globals have order four and e
order three. Abstraction over them has order
five. Both y calls need the unary before g
and the branch under g. For one such callback
c use δ = (L,I) at A and δ = (R,I) at B. Also
require c D H to hit inside. This makes the
function supplied to c agree with the required
projection. Indeed at the open name z the
erased `c D (K z)` must give z, by substituting
p. Restoring g preserves the needed comparison.
Thus these tests suffice.

The quiet test alone fails. At A use
`c = λf u.g (λz.f z b)`. This passes δ but
the inner call with f = D loses z. At B
use `λf u.g (λz.f b z)`. Putting u around
the outer g in each callback repairs both.
The active quiet projections in the written
example first need the binary slot under g.

For a direct implementation use the first two
source calls as the initial blocks. At the
first y use x,r as siblings of both copies.
Use its joint F to give the mixed binary choice.
The test at U includes s and F's unary. At V
there is no preceding unary. The first y's
two written slots are realized by section 3.
At the next y, use F's binary slot in **both**
sibling positions of the outer call and use
the first implemented branch f twice in the
real call. Reuse the first label. Repeated s,t
tests on the same arm can be suppressed. Use
the original answer for E. This is the same
order of arguments as in [the example without
shifts](anchors.md#6-disjoint-tags-followed-by-a-common-one).

Omitting the fresh or the joint unary in the
implementation of u loses A,B and U. Applying
the test of the first joint unary on the right
arm too loses V. Using x alone for the second
outer call loses V, and using r alone loses U.

Run `python3 -B recheck.py` here. The [program](recheck.py)
checks 28 typed rows plus eight tests of the
shift example, using long normalization, head
reduction and a finite observer. It checks 28,176
assignments in three successive tests. In 4,656
of them taking just the last diagonal word without
the earlier tests would miss. It checks 14,084
comparisons at reuse. These finite controls
do not implement the decision procedure.

## 6. What remains

The initial calls supply two tools. They give
a choice that can be used on **either group**
with the same direction. They also discharge
a conflicting dependency, even if it came from
a singly transmitting unary. The new tests for
mixed labels can have different orders on
different arms. If both groups take the same
arm, applying both tests there is not justified.
For instance on two inside tests the first
saved block can stop at u with v missed or
at v with u missed. No nonempty diagonal word
on just these two entries is safe on both.
That is a limit on this use of diagonals only.
Deriving suitable choices without the hypothesis,
and more general request counts, remain open.
