# Keeping a choice visible before g

**Draft mathematical result for [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).**
There is a computable sufficient bound on simultaneous local
returns in the following family at J and order five. The
number of requests is arbitrary. Use one branching parameter,
with a binary slot f and two unary slots r,t. Allow

* arbitrarily many copies of the supply A′ below,
* at most one request with supply T,
* arbitrarily many literal requests at L and R,
* arbitrarily many copies of B, B′ and N below.

The restrictions are on the erasures of the supplies.
[Section 6](#6-a-family-with-a-cycle) specifies the other
parameters allowed. Here K is unary constant formation,
I is identity, L,R are the two projections and D is
constant b at the appropriate arity.

```text
A′ c = c L (K (c R D (λx.c L I (K x)))) (K (c D D I))
T  c = c L (λx.c R D (K x)) D
B  c = c D (K (c L I D)) D
B′ c = c D (K (c R I D)) D
N  c = c D I D .
```

In the [earlier example](saved_test.md#6-an-extra-invocation-at-a-miss)
there was at most **one** A′. With two, a choice could
be lost in either direction, so that the earlier graph
has a cycle. A [three-call calculation](#7-three-calls)
shows a loss on actual terms and how to avoid it.

The older [unary prefix test](prefix_unaries.md#1-conventions-and-the-word-tests)
already handles the subfamily without B, B′ and N.
Adding B and N defeats that test. The distinction
is explained in section 6.

The general result here is a [finite test](#5-the-finite-test-and-the-bound)
for one branching slot and any number of unary slots.
It uses the **current** term to select the reply. A
variable read in that term before g can distinguish a pair
of requests. The same test is safe on **all** current
inside rows, even ones born after binding the variable.

This is an ordinary proof with [bounded checks](visible.py).
The unrestricted return bound remains open.

## 1. Setting

Use one atom o of order one and arrow order
`max(1+domain order, range order)`. Work up to αβη, using
long normal forms and simultaneous capture-free substitution.
All copies take fresh binders. Write

```text
S = o → o         I = λx.x       g : S → o        J = λg.g I
P = oⁿ → o        C = P → Sᵏ → o                  y : C → o .
```

Powers denote lists. The orders of P,C,y,J are 2,3,4,4.
Abstracting over y gives order five.

Use the [finite preparation](rows.md#3-removing-nesting-from-the-input)
with repeated and nested occurrences allowed and the
[spare convention](uniform.md#1-scope-and-the-spare).
Each list seeks one ground body over b and leading
parameters, called globals. It cannot name g or the pin p.
Convert initial inside requests to before by putting `g I`
for p, and denote the resulting count by q. Before we
require `g I` over b,g. Inside we require p over b,p.
The dark globals are obtained by putting `λw.b` for g.
Use [comparison by hits](rows.md#1-terms-and-levels)
including the shift inside on before data. A local slot
has a projection or constant miss D before, with also
constant hit H inside.

Use the [one branching slot setting](saved_test.md#1-setting-and-separate-hypothesis).
Each global binding a branching slot takes one callback C
as displayed, with its own n ≥ 2 and k ≥ 0, after making
ground slots unary by constant supply and reading at b.
Other globals may take several callbacks binding ground
or unary slots. Assume the **all-main condition of that
section**, using either of its two options. There is no
syntax condition on the supplied f arguments here.

Follow a successful original term with the
[sparse moves](sparse.md). Q denotes the before requests
that still continue. When some request loses its before
test at a head, or when the requests go to separate
children, allow full blocks and start again with a smaller
Q on each continuing branch. In particular use this case
if a global itself supplies the surviving g. If Q stays
unchanged at a global, use its dark supply Y. This is
justified by keeping the source in the continuing child
and erasing the other g's in the head.

For one callback c at such a step take the trimmed quiet
vector δ. Its path has two parts. Write ρ for the list
of slots with their projections up to g, and τ for the
further slots down to x in its argument. Reduce repeats
even across g. A constant stops at the first use and a
projection must choose the same branch again. The
[endpoints](retry.md#2-the-projection-is-intrinsic-to-the-call)
are intrinsic to the successful application. In particular
the early slots, those in ρ, are unambiguous.

We use the [three cases](first_exit.md#2-the-path-test).
Cut c down to ρ then g then τ to x, with b on all other
branches. Call the result C*. Write Bρ(z) for just
the path ρ to z, with b elsewhere.

| Case | Test |
|---|---|
| Path | `Y C* = g I` |
| Exit | `Y (Bρ(p)) = b` |
| Late | Neither of these |

If f is not early the case is Path, since the erasure
only has stops on a unary prefix. Otherwise the path
starts with a unary word U and then f at direction j.
Let h be the first arm, given on free ground names by

```text
Y (λf r. U (f z₁ ... zₙ)) = zₕ .
```

Here r denotes the whole unary block. This follows by
[tagging the arms](arm_tags.md#2-an-arm-and-its-word-of-positions).
Call j ≠ h a switch. It implies Exit. Cutting all but j
would lose the first arm. The converse can fail.
An Exit with j=h is possible.

## 2. Which older variables remain visible?

At a cut use the [written variables and their implementations](ray.md#4-the-invariant-at-a-cut).
A written variable is a local of the original body.
It has a promised entry on each row, implemented by a
term on the physical variables which dominates that entry.
Do the following calculation on **written** entries.

For a before request a, give every older variable v its
own fresh unary tag around its result. That is, supply
`λz₁ ... zₛ. eᵥ (vₐ z₁ ... zₛ)` with vₐ its promised
value. The long ground result is a word of tags around
g applied to a lambda with a word around its bound x.
Indeed putting I for every tag gives `g I`, and doing so
in a long form deletes only unary nodes. Call v visible
on a if its tag occurs **above** g. It must project there.
Count visibility once however often a tag occurs.

**Descent lemma.** Take a global step with one callback,
using the original body on its quiet δ in the child.
For each before request a the following statements hold.

1. Every older variable visible in the child was visible
   in the parent.
2. Unless the case was Exit, all older variables visible
   in the parent remain visible.
3. The visible new slots with their directions are exactly
   the letters of ρ.

For (1), normalize c with the slots free and the old tags
still present. Give each g in this tree a separate name.
In the parent result there is just one surviving g.
Its position is the one reached on the quiet vector.
This is the [tag argument for the endpoints](retry.md#2-the-projection-is-intrinsic-to-the-call)
after deleting the old tags, which cannot change the
surviving name. Every old tag on the path to this g
in the child lies above this position in the tree of c.
The same tag survives in the parent. Indeed in any copy
yielding that g, an intervening application may copy
or discard the whole argument containing the tagged g.
It cannot remove its rigid unary ancestor while keeping
that g from that copy. Formally one can first replace
each tagged subtree at the chosen ancestor by a fresh
rigid unary applied to its body. Normalizing a substituted
instance of this ground subtree still leaves that unary
at its head. For (3) put separate tags on the new slots
at δ and follow the quiet path itself.

For (2) fix an old variable visible in the parent.
Delete other tags. Assume this tag is absent above g
in the child. Replace g by `λw.p` and the tag by the
constant at b. In the parent the answer is b. But in c
the path ρ still leads to p since the tag was absent
on that path. This new callback dominates Bρ(p) on all
inside assignments, by following projections up to
the first constant or p. Path and Late both give
`Y (Bρ(p)) = p`. This contradicts the b answer.

In this proof we can use the dark Y at the parent even
with tags. Give distinct labels to the g's of the head.
None survives, since deleting the tags would leave it.
Erasing those g's therefore does not change the tagged
result.

### A finite set of ordered pairs

Keep a set E of pairs of distinct requests in Q.
An edge (a,b′) certifies that some older variable v
is visible on a, and either

* v is invisible on b′, or
* it projects differently there.

Start with E empty. At a one-callback step with Q
unchanged form

```text
E′ = {(a,b′) ∈ E | a is not Exit}
     ∪ {(a,b′) | ρₐ has a letter absent from ρ_b′} .
```

A letter includes both the slot and the direction.
The lemma proves this update, including the case where
a variable invisible on b′ has a projection on b′.
At a local head with Q unchanged retain E. The head
projects the same way on everyone and so was no
witness to an edge. All other witnesses persist on
that child. For globals with multiple callbacks we
allow the conservative update to the empty set.
A tag seen in another callback could disappear.
We reset on strict loss of Q, **not** on keeping a
new raw block while Q stays unchanged.

## 3. A selector from the current body

Consider the current original ground body M, successful
on the written assignments. For a subset S₀ of Q require
a binary answer, either outer or fresh. Give disjoint
sets of compulsory outer and compulsory fresh requests
within S₀. The others in S₀ allow either answer.
We want one binary term O with these properties.

* On the dark data of every request in S₀ it projects
  to an allowed answer.
* On every current inside row it is a projection or H.

No requirement is made on the other before requests.
Here and below a projection is on the two ground
arguments of O.

**Criterion.** In every subset S of S₀ containing a
compulsory request of each kind require that every
a in S has an edge to some b′ in S. Equivalently,
check every compulsory opposite pair in both directions,
and for each optional request require an edge to at
least one member of each such pair.

**Proof.** Recurse on S. If a single answer suffices,
use it. Otherwise choose for each a a witnessing older
variable as above. Let V be the union of the variables
chosen. For each v in V and direction i form the sublist
of S on which v is visible and projects to i. This is
proper, since v witnessed an edge. By induction there
is a term for each such list, using the same inside
rows throughout. Write `Dᵥᵢ` for its result on the
two free ground holes.

Make a copy of M replacing, simultaneously, each v
in V by

```text
λz₁ ... zₛ. v Dᵥ₁ ... Dᵥₛ .
```

The v on the right is the original variable. Do not
repeat the substitution inside the inserted terms.
On a before request in S this takes the indicated
answer at the **first visible** chosen variable, by
the tag calculation. In detail, at a projection i
one is setting the corresponding tag to the constant
`Dᵥᵢ`. At a miss there can be no visible visit to it.
Every request in S sees at least one chosen variable.
Erasing g does not change the projected hole.
We do not need to know the order of visits in advance.

Inside give both holes p. Each inserted D then gives p.
Replacing a projection by a hit improves it, and a
constant is unchanged. Thus the whole modified term
still hits on every inside row. Its normal form with
the holes free is p or one of them, proving the second
requirement. This also explains why a later shift
where a chosen variable is D causes no problem.
No successful inside reading depended on getting
past that D.

Use the older implementations for written variables.
The comparisons used in the proof persist. In particular,
on dark before data a projection demand is preserved
by testing its chosen hole at p with the other at b.
No other source of p is available there. Restoring
before data preserves the projection as well, since
erasure cannot expose a ground hole at the head.
All substitutions use fresh names, even if the original
M duplicated an argument or captured an older variable.

This construction only proves existence of the selector.
Use [inside synthesis](cuts.md#2-a-finite-obstruction)
on its required tests with two extra ground arguments.
To specify the optional answers take those produced
in the proof, or try the finite choices. For the inside
bullet give both holes p. Thus we can obtain the
needed answer without knowing M or repeating the
search for the same before requests.

## 4. When a selector gives a strict loss

Use the [double call with a previous choice](previous_arm.md#4-splitting-with-o),
now with a separate binary selector Oᵢ for each first
arm i. For reference here are all the expressions.
Use an outer block F,R and a fresh block f,r.
The holes main, test and sideᵢ all take one full
block. Πᵢ is projection and Kₙ forms an n-ary constant.

```text
y (λF R. y (λf r. main X s))

sₐ z          = Rₐ (rₐ z)
X z₁ ... zₙ   = F (v₁ z₁) ... (vₙ zₙ)
vᵢ z          = f Gᵢ₁ ... Gᵢ,ᵢ₋₁ z Gᵢ,ᵢ₊₁ ... Gᵢₙ

P(a₁,...,aₙ) = y (λu w. test (Kₙ (u a₁ ... aₙ)) w)
Sᵢ           = sideᵢ Πᵢ R
Wₗ           = sideₗ Πₗ r
Gᵢₗ          = P (Sᵢ,..., Oᵢ Sᵢ Wₗ at i,..., Sᵢ)     i ≠ l .
```

The label on each before request specifies which one
hole may keep g. Put c there and its erasure c⁻ in all
other callback holes. Use dark y and dark selectors.
Inside put c in every callback hole.

For Oᵢ take S₀ to consist just of the **non-Path**
requests with h=i. Use the following prescription.

| Case | Selection | Hole keeping g |
|---|---|---|
| Path | Unrestricted | main |
| Switch | Outer | sideⱼ |
| Exit with j=h | Either | sideⱼ if outer, main if fresh |
| Late | Fresh | main |

A switch is always Exit. In particular the middle
two lines cover every Exit.

**Verification.** When f is early the probe P selects
h. A disagreement of the two copies on an outer i
and a different fresh l therefore uses Sᵢ unless i=h
and the fresh answer was chosen. In the latter case
it uses Wₗ.

* Outer at h gives just the [first departure rule](first_exit.md#4-a-double-call-with-an-outer-reply).
  At a disagreement Sᵢ is the whole outer reply
  since F projects to i. On Exit the only branching
  slot of ρ is f, so its label selects sideⱼ.
* Fresh at h is used only for j=h. This is exactly
  the [previous proof at O=j](previous_arm.md#at-the-outer-quiet-test),
  including its shifted tests. At a saved h stop the
  fresh reading cuts the chosen arm to p. The other
  arms are restored with Wₗ. At a saved off-arm stop
  Sᵢ already hits. At δ the fresh reading has all
  original erasure positives and the quiet hit.
* Path needs neither reply. Use its quiet vector
  twice, and only stops on ρ for the shifts.
  Under the two quiet vectors the assigned projections
  agree, even under g. At each outer stop use the
  fresh stops and the path to p cut just before
  this slot. That callback succeeds since it
  dominates Bρ(p). With a quiet outer vector and
  fresh shift the agreed prefix leads to the fresh
  hit. There is no disagreement on any of these
  tests.
* Inside, a projection at Oₕ gives either the
  [outer comparison](first_exit.md#4-a-double-call-with-an-outer-reply)
  or the [fresh comparison](previous_arm.md#taking-the-fresh-answer-at-an-outer-inside-test).
  Both work on every inside success. The latter changes
  only the h arm at an outer h stop, cutting to p,
  and the outer reply handles every other saved arm.
  H only improves a projection. If the callback ends
  at p before f, the common unary prefix suffices.

Consequently if at least one switch and one Late
occur, and the edge criterion succeeds at each h,
we can split. Indeed main and a side are both
designated. With y supplied, this operation has order
at most four on its holes. Apply the sparse rule.
The dark selectors and all erased callback holes
cannot produce g. The only before obligation on any
one request therefore goes to the designated hole.
Use the inside answers of section 3 for the selectors.
For the remaining holes keep a full block and descend
to copies of the proper original body, each with
strictly fewer before requests.

## 5. The finite test and the bound

For a constant Q interval, if the [agreement test](retry.md#1-the-finite-test)
holds on Q throughout the list of globals, use that
construction until Q decreases. More explicitly this
means that no two members of Q can first need different
projections of one slot under g. Ordinary restart then
needs no promotion in the interval.

Otherwise start with E empty on Q. Enumerate the
possible steps independently at the before requests
using the [finite tables](rows.md#2-computing-the-finite-data)
and [reduced paths](first_exit.md#2-the-path-test).
Do not include strict losses as transitions on Q.
A dark b supply on a request, for example, cannot
give a continuing success. Keep local descent and
steps with no branching slots as in section 2.
For one branching slot use the following priority.

1. With no Late and at least one Exit use first
   departure if its labels differ. Its labels are
   main for Path and sideⱼ for Exit. This is a
   strict loss. Otherwise all are Exit with the
   same j, so [restart at j](retry.md#3-restarting-on-a-mismatch).
   In this case all quiet tests agree at f, the
   continuing state uses j and the alternatives
   need only inside answers.
2. With no switch left in the remaining cases,
   use the [all-main construction](previous_arm.md#5-when-the-labels-agree).
   Every early choice satisfies j=h, so its first
   test is vacuous.
3. Otherwise both a switch and a Late occur. If
   section 4 permits a split, use it for a strict
   loss. If it does not, keep the **raw** original
   call on this step. Give this transition cost one.

Each transition keeping Q uses the update of section 2.
Transitions other than the raw one have cost zero.
In particular the all-main placement of a saved
block has its own separate count below. The update
is on the actual **original written** continuation
in every case. At restart use the proxy for j on
that continuation. At all main the quiet vector
needed is δ, including its directions under g.
At a raw call take the original quiet vector and
sufficient shifted and inside tests met by the
original argument. Hence in each case the hypotheses
of the descent lemma apply. All these decisions can
be made in the existence proof following the witness.
The finite test may overestimate the possible steps.

**Test.** Require no reachable cycle of positive
cost in any of these finite graphs. Let P₀ bound
the total cost from the initial state, taking
the maximum over Q. One can contract the components
with mutual reachability and compute the longest
weighted path. Take zero for the agreement cases.
For a fixed list the remaining count is as in
[the saved test proof](saved_test.md#5-counting-the-changes).

```text
L  = q + (q+1) P₀
c₀ = 0                 cᵢ₊₁ = B₀ (cᵢ + 2q)
d  = L + (L+1) N .
```

Here L counts strict losses and raw placements on
a path. B₀ ≥ 1 bounds the number of inside assignments
to a full new block, using the fixed operations too.
Use products of (arity plus two). Between changes
group the inside rows by one dark input and compatible
written projections. Keep q reserved groups for
shifts, one per surviving request on its erasure and
compatible with it. After a change retain the
previous groups and at most q sets of additional
shifts, refining each by its new block. This gives
the c count and also preserves exact raw assignments
if the common-tree option is used.

N counts the [all-main records](arm_tags.md#6-reuse-and-termination)
on at most c_L ordinary groups and q reserved groups.
Such records store before shapes and quiet vectors,
and common shapes and test choices per group. Each
record needs a full saved block only once between
changes. A repeated record uses the retained outer
variables and unary data from the fresh block.
The selector of section 3 is needed only for a
strict loss. Its inside synthesis is independent of
the number of written variables.

It follows by descent on the before count and
original body size that d promotions suffice on
every branch. Apply [bounded promotion](promote.md#6-termination-and-scope)
and the [finite unary calculation](colours.md#6-the-finite-calculation),
including the bounded inside answers, which use the
projection decision based on Padovani's cellularization.
The search checks actual terms in the resulting
syntax. On acceptance expand the printed answer,
undo padding and normalize. In the pure case test
inhabitation of each original unknown type even on
empty lists. Use a long inhabitant body to replace
the spare under fresh binders, preserving hits.
This gives soundness as well as the completeness
argument above.

On rejection use zero. On acceptance let e be
the final long ground-head height and M₀ ≥ 1 bound
the total children per row of the [original moves](tokens.md).
Then

```text
q M₀ᵉ
```

bounds simultaneous local returns. Take maxima over
alternatives and add bounds for simultaneous lists.

## 6. A family with a cycle

Use one branching y with f binary and two unaries
r,t. Call the m requests with A′ in the introduction
the A requests. Use at most one T and any numbers
of B, B′, N and the literals `c L D D` and `c R D D`.
Other globals can take a single callback with only ground and
unary slots. Also allow globals with multiple such
callbacks provided their erasure is constant b on
every R literal request and every B′ request.

The [all-main test](saved_test.md#6-an-extra-invocation-at-a-miss)
holds. For both A′ and T an arm can be reached
only with empty unary prefix, and the first arm
is L. To see this for A′, a first r repeats with
r at D. A first t invokes the callback at f=D.
For T, t is D and a first r again repeats at
r=D. On R only t can take the reading back to
L, so the common off-arm reply is the saved t
applied to b. B and B′ can read only L and only
R respectively at f. N cannot read either arm.
All three have Path only and none needs an
off-arm reply.

To compare with the unary prefix test, take its
set of retained unary indices empty on A′, T
and the two literals alone. The empty-word
probe always selects an arm, and any possible
first use of f under g selects exactly that arm
as shown below. With N present the test
excludes retaining r since N succeeds on
`λf r t.g r`. But B selects L on the probe
with prefix r, and misses on the empty prefix.
Thus B requires retaining r, an incompatible
condition. This is a failure of that sufficient
test only.

Here are the needed facts about the before paths.

* Only T can be Late. For A′ every entry from
  L to R is by r ignoring its argument. It
  cannot first fire under the surviving g and
  transmit x. Returning to L gives r identity
  and t constant, with no further R.
* At both supplies a switch has direction R.
  An Exit at L must read r on ρ. Otherwise
  the L arm would reach g immediately or start
  with t, which cannot succeed. In the former
  case Bρ(p) succeeds.
* At T a Late has just f at L in ρ. Indeed
  an r before g needs the R arm and so makes
  Bρ(p) fail. The only way to first use f
  **under** g at these supplies is in direction
  L. For a unary prefix before g, r first
  restarts with a miss at r. The t restart
  in A′ has f=D. With g first a slot
  restarting the callback cannot transmit x
  through another g. These observations use
  the long form with repeated queries reduced.

If Q contains neither an R literal nor B′ the
agreement test therefore suffices. Otherwise
one of these requests is always Path, and a multiple-callback global as
above cannot keep Q. Thus when Q stays unchanged
an Exit at y requires a simultaneous Late by
rule 1. T itself can never be Exit on such a
transition. If T is absent there are no raw
placements to count.

### Counting without a graph search

For each A request i keep the two facts

```text
uᵢ = (i,T) ∈ E          vᵢ = (T,i) ∈ E .
```

Both persist. T cannot lose an outgoing edge.
If i could lose one by Exit, T is Late there.
In a switch i has f at R against L. In an Exit
at L it has r early while T does not. Either
way uᵢ holds after the step. A switch gives
**both** facts.

Every raw transition makes both facts true for
at least one more i. For a switch lacking either
fact this follows immediately. Otherwise every
switch already has both. For the criterion to
fail there must be an optional Exit k at L and
a switch i such that k has neither an edge to T
nor an edge to i. Thus k has never had an Exit.
Consider a step that gave T its edge to i.
Some early letter at T was absent on i. If k
had it, k would still have its edge to i. If
k lacked it, T gained its persistent edge to k.
So vₖ was already true. The new Exit gives uₖ.
This proves the claim. At most m raw placements
are needed in an interval.

With m ≥ 2 and T and both literals present,
there is a two-cycle in the earlier
[saved test graph](saved_test.md#4-later-shifts-and-a-graph).
With T Late, take one A switching and the other
blank, then exchange the two. Each blank has
a bad inside table at that y. Opposed first
uses of f under g can occur on the two literals.
The present count allows the two steps to
alternate without continuing to spend raw blocks.

## 7. Three calls

Write the three bound blocks as `(F,a,s)`, `(H,d,v)`
and `(f,r,t)`. H is a slot name only in this display.
Use one body calling y three times in order and then
a further parameter e on those nine arguments. The
type of e has order three. Supply e as follows.

```text
T      F (H (f (g (λx.a (d (r x)))) (t b)) (v b)) (s b)
A₁     F (a (s b)) (f (r (t b)) (g (λx.s (t x))))
A₂     H (d (f (r (v b)) (t b))) (g v)
L      g (λx.F (H (f x b) b) b)
R      g (λx.F b (H b (f b x)))
B      a (d (r (g (λx.F (H (f x b) b) b))))
N      g (λx.a (d (r x)))
B′     g I
```

The erasure of e at R and B′ is b. Each row gives `g I`.
In B each prefix unary calls back at L with
that unary identity. N uses all three identities
for the first time under g. B′ ignores the slots.
For example at T each active layer reads L and
transmits through t on R under g. With the A′
supply the active switch reads L through r,
goes to R and transmits through t by another
visit to L. A₁ uses the first and third calls.
At A₂ the second call switches. At its shifted
test `(L,I,H)` the third callback is

```text
λf r t. f (r p) (t b) .
```

The third call gives p here. On the quiet
continuation of that second call the third
callback ignores its slots.

Now use section 4 on just the third call. For
its selector at L, with outer hole u and fresh
hole w, take a copy of the **third call** in
which F has become `K₂ (F w u)`. This chooses
fresh on T and outer on A₁. The two literals,
B, B′ and N need neither answer. At the A₂ shifted test the
selector returns p, since F is absent and the
current call already gives p. This is the
construction of section 3 on one visible slot.

By comparison, using the [test from the first
call](saved_test.md#first-occurrence-of-a-key)
gives a miss after erasure on A₂. That copy
binds its **own** second block and so does not
see the later shift. Substitution in the whole
three-call body loses x on A₂. Reversing the
two answers of the current selector instead
fails on T and A₁. This is a comparison between
specific witnesses for the selector. It gives
no lower bound on the least solution.

## 8. Reproduction

From the repository root run

```sh
python3 -B experiments/closed_children_overnight/j_five/visible.py
```

The [program](visible.py) uses the [earlier tables](saved_test.md#7-checks)
for 23 supplies with one binary slot and two unaries.

* It puts separate unary tags around every position
  of each successful before callback. Of 2,590
  distinct parent tags counted across applications,
  75 disappear, all on Exit. The samples include
  166 applications with a repeated tag. They cover
  991 Path, 69 Exit and five Late successes.
* It checks 9,201 before and 3,987 inside mode
  choices by long normalization, the three-value
  observer and head reduction, including both
  replies at an optional Exit and misses on Path.
* For one, two and three A requests with T, it
  explores the edge updates of section 6. It
  omits the Path-only coordinates, using the R
  literal only to force a loss with Exit and no
  Late. It checks respectively 4, 33 and 601
  reachable states and maximum costs 1, 2 and 3.
* It checks the conflicting prefix requirements
  and the 32 typed rows of section 7 in four
  versions, and normalizes their four products at
  J. In the two positive versions all eight rows
  pass. The two negative controls pass seven and
  six respectively.

The program tests the mechanisms. It does not
implement the general decision procedure or
give a Lean proof. In particular the counting
argument for arbitrary m is mathematical.
