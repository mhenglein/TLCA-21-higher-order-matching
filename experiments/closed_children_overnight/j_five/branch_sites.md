# First reads in a tree of arguments at order five

**Draft for [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).**
For the family in section 1 there is a computable
sufficient bound on simultaneous local returns.
The final test and **all** auxiliary arguments can now
take functions. The final test can use a single argument
at several different inputs. An auxiliary argument can
be called inside an argument to itself. The graph still
counts subsets of a fixed finite set.

A position in [the preceding graph](slot_graph.md)
was an argument number. Here a position is a node
within the argument. Two details matter.

* A link can need a different choice on the two inputs
  **below** a common test. Keep the first node where
  the two required trees differ. Charge just the uses
  that reach that node on the comparison input.
* In a final argument test the slots read from the
  root **through** each visited node. Some of these
  tests are redundant. Keeping them makes the same
  prefix usable even when the input calls the argument
  several times.

The result allows unrestricted witnesses within this
input family. For a non-free T under the main-chain
hypothesis below it also gives the least number of calls to the first final
test. This is ordinary mathematics for review, with
[bounded checks](branch_sites.py). The general problem
at J remains open here. No Lean or independent review.

## 1. Supplies and a finite test

Use [prepared lists](rows.md#1-terms-and-levels) on one
atom o of order one, with arrow order the maximum of
one plus domain order and range order. Take long forms
up to α, β and η. Substitutions are simultaneous and
avoid capture. The fixed target is `J = λg.g I` with
`I = λv.v` at `o → o`. Its order is four. Two before
inputs A,B require `g I` and a finite nonempty set T
of inside inputs t requires p. The answer uses its
leading parameters and a spare b. It cannot write g
or p. As in [the preparation](uniform.md#1-scope-and-the-spare)
one can specialize extra atoms to o and extra names
to functions ending in b. With b as one leading
parameter the answer can be closed. More generally
for pure answers test inhabitation and replace the
spare by the long body of an inhabitant at the end.

Use the types

```text
Bₙ = oⁿ → o                       n ≥ 0
C  = Bₙ₁ → … → Bₙₕ → o             h ≥ 0 .
```

Each C may have its own list. One slot has type Bₙ,
including o for n = 0. Each parameter apart from the
spare is of one of the following kinds. Include at
least one of each.

* A final F takes any list of C's and returns o. Each
  before body starts with `g (λv.…)`. Under that binder
  allow arbitrary terms over b, v and the arguments.
  Other g heads there can just be replaced by b since
  they cannot return v. Inside take arbitrary terms
  over b, p and the arguments.
* A continuing Y takes a distinguished c of type C
  and any list of links d, also of C types. Before,
  both supplies have the displayed long forms, with
  no g. Use s for a slot of c.

```text
Y_A(c,d) = c (W₁(c,d)) … (Wₕ(c,d))
Y_B(c,d) = c (V₁(c,d)) … (Vₕ(c,d)) .
```

The W,V terms of the slot types may themselves use c
and the links, including nested uses. Their only other
free name is b. Parameter orders are at most four.
If one takes an argument of order three the unknown
has order five.

Write D and H for constant b and constant p at the
indicated types. At first order also use the projections.
For a slot s of arity n write

```text
Aₛ(d) = Wₛ(D,d)        Bₛ(d) = Vₛ(D,d) .
```

Divide the slots of each Y into two groups.

* For x in the first group X require a fixed
  projection aₓ on A, already at `Aₓ(D,…,D)`.
  Then Wₓ is that projection even with its arguments
  and b left free. Indeed a head c, link or b would
  have missed on the bottom tuple. On B the choice
  can depend on the links. It can **agree** with aₓ.
* For u in the other group U require `Bᵤ(d) = D`
  on all dark d, meaning over b alone. On A the
  directions of these slots can depend on the links.
  This group can include slots of arbitrary arities.

At t allow any supply over b,p with

```text
Yₜ(c,d) hits    implies    Y_A⁺(c,d) hits.                         (1)
```

Here ⁺ changes just the b's of the supplied Y_A to p.
Test every denotable inside tuple. At any C the trees
over its slots and b,p suffice. Remove repeated slots on
each path by taking the arm used earlier. A constant
would already have ended the reading. This proves
finiteness and preserves all applications by the
[substitution order](rows.md#1-terms-and-levels).
Use dark trees for the preceding test on U.

Require an expression P₀ answering all t alone,
using just the globals and b. This is necessary. As
in [the previous proof](slot_graph.md#3-separating-before-inputs-and-filtering-inside-inputs)
use [inside synthesis](cuts.md#1-a-fixed-finite-family-of-global-tests)
based on the project's projection decision with
Padovani's cellularization. Write A⁰,B⁰ for the
erased inputs with g replaced by constant b. A subset
of T is **free** if there is a global query on two
ground holes selecting the first on A⁰ and that subset,
and the second on B⁰. A global query has no local slots.
Condition (1) implies the same disjointness as in
[the comparison proof](slot_graph.md#2-a-single-comparison).
At ground exclude the pair of hits and at arrows use
related denotable arguments. The A⁰ supplies relate to
those at t, by comparison first with the ⁺ version
on Y and by the constant miss at F. So no t can
select another hole or give p when A⁰ selects a hole.
This justifies testing freeness by positive tests.

If T is free use the [one-erasure decision](common.md)
on A with T and on B alone. Combine by the separator.
Below let T be non-free. Use the following additional
**main-chain hypothesis** per slot of each Y. Either

1. the supplied Vₛ itself is constant b, or
2. there is a t such that every hit of `Yₜ(c,d)` has
   a passing test of c with D at s.

Condition 2 is finite. For a slot x it follows already
if some dark d gives a different projection on B.
For suppose 2 fails. Then on every t there is a
successful application with c forced to start at x.
Indeed the other slots could all be set to H. Section
2 below then gives the test of just x at aₓ with every
link D. Increase the links to the chosen dark tuple,
and give x the two holes at the two indicated arms
and b elsewhere. At t one gets the first hole by
(1) and that test, at A⁰ and B⁰ the required two
holes. In this argument a nested c in V must also
be considered. Its value with all holes b is D.
An observed projection using `Vₓ(D,d)` persists on
putting back that nested c, by the inside order
with the selected hole set to p. Equivalently tag
the selected hole while keeping all other holes b.
This would make T free.

**Consequence.** Every solution has a main chain
of Y's down the c bodies to a first F. Follow it
from the root. On B each Y follows c at its actual
slot arguments. At t a hit always gives
a hit of c on some tuple by (1). Thus a D obtained
at any earlier slot in case 1 or 2 persists along
some such reading. It excludes that slot as a head,
even for slots that could otherwise give a constant
hit. The spare also fails. This proves the assertion
for the original syntax with no restriction on the
links or on the arguments of F.

On either erased before input each main callback is
constant b on all its slots. This follows backwards
from the F head since each Y starts with c. Hence
its actual erased assignments, from the outside in,
are exactly Aₛ(d) or Bₛ(d). To recover the before
tests under the final g one needs precisely these
erasures. A slot that gives a projection after
erasure still gives it on restoration. No constant
before the binder can supply the fresh v.

## 2. A test through a part of a link

For upper calculations at t replace the main calls by

```text
Y*(c,d) = c (W₁⁺(H,d)) … (Wₕ⁺(H,d)) .
```

This only increases hits, first by (1), then by raising
the nested c to H. Use the actual globals in the links
and final arguments. The resulting assignments to older
slots on A⁰ and t are disjoint in the sense of section
1. For the next block compare D on A⁰ with H in the
upper calculation and apply the relation to the W's.
The links themselves respect disjointness by substitution.

**Addresses.** A reduced link tree is a tree of formal
slot heads, each with its ground children, and leaves b
or, inside, p. A ground slot is a head with no children.
An address is the list of arms from the root. A dark
tree a and an inside tree e related by disjointness have
the following property. Wherever a has a head, e must
have that same head or cut to b there, provided earlier
heads match on the way. To see this set the preceding
formal slots to the path projections. Give the new
heads opposite constants on the two sides, with D
as counterpart. A p against a head is impossible for
the same reason. No head now tested is already fixed
on that path. Thus e lies below the tree obtained
from a by putting p at its b leaves.

For a dark tuple a of reduced link trees and a slot s
with `Aₛ(a)` a projection, record the nodes of the links
read in producing this projection. Denote the set,
including the link numbers, by Nₛ. This set can be
computed without a bound on the length of a reduction
sequence. Put a distinct unary guard **above** each
node, with the ground holes of the projection free.
Normalize. The result is a word of these guards
ending at the selected hole. Indeed giving them I
has just this effect. Keep the guards which occur,
even at a node of arity zero. Equivalently, replacing
just that subtree by b loses the hole. The set is
closed under taking ancestors within a link.

One may vary all unvisited subtrees freely without
losing the hole. Put the guards for maximal unvisited
subtrees constantly b. The word still ends at the
hole, hence even these simultaneous cuts work.
Restoring any subtrees preserves the hole. More
precisely, give those subtrees fresh ground names
instead. The result with all the names b was the
hole, so the open result is already the hole. This
also covers replacement by expressions using formal
arguments. The same reasoning works for the b's
of W and the erased inner c, using a fresh constant
in place of D. Alternatively substitute a free c
in the term that transmits the hole at D. Any use
of c as the open head would lose the hole at D.
In particular all these changes preserve the
projection when raised to p or H.

Conversely in the upper tree a cut at a visited
node still loses the hole. With the guards free one
gets the **same guard word** on replacing all the
b's and the inner D by fresh constants. Identifying
these with b could not remove a guard. Thus when
e is disjoint from a and `Wₛ⁺(H,e)` projects, it
projects the same way and e retains every node in
Nₛ. A first b cut there would give a miss even
with everything else raised to the upper tree.
All arguments here allow several visits to one
node from distinct calls to a link.

**Prefix test.** Start with a hit `Yₜ(c,e)`. Read c
on the tuple of `Wₛ⁺(H,e)`. Stop before a constant
slot and keep first projecting reads. Take a prefix
π on which every slot also projects on A with
the dark tuple a, disjoint from e. Let Pπ be the
callback following these projections to p with b
off the path. Let a|π keep just

```text
N(π) = union of Nₛ for s in π
```

and cut all other parts of a to b. Then

```text
Yₜ(Pπ,a|π) hits.                                               (2)
```

Raise c to the path with p on all side arms and
p at its end. It dominates c on every assignment
by considering the first departure or constant.
Also replace the links by the common restriction
to N(π) with p at all cuts. This dominates e by
the node comparison. The application still hits.
Now change only the p at the end of the path to b.
The upper call Y* misses because all prescribed
projections persist. By (1) the actual call must
miss too. Give the p sources in the successful
application separate ground names. Its result
must be the endpoint, since changing that one
name lost the hit. Put b at the other names
in the arguments. This gives (2). This proof
does not assume that the supplied Y visits a
link only where the before supply does.

## 3. Finite choices at the final call

Guess F and reduced dark trees for all its arguments,
one tuple on A and one on B. Require that under the
respective g these return v. An unneeded part of a
tree can be b. Construct the following common plan
at each argument root, descending only through
formal slot nodes. Call each place at which we
write a head or a stop a **position** j. If a tree
is b it makes no requirement on that side.

* With no requirement use P₀, with no position.
* On A alone put the prescribed head and proceed
  on A alone. This is a plain position.
* With two required heads either keep their common
  head and continue on each child with both trees,
  or split. Keeping requires the same head. At a
  split put the entire B tree on the second arm.
  Use the A head here and continue on its children
  on A alone. This head is the split position.
* At B alone use a filter as below. On transmission
  either keep the B head and continue with the B
  children, or stop. At a stop put P₀ on the first
  arm and the whole B tree on the second. A stop
  also counts as a split position.

Use only data from these shapes and actual
implementations of the following filters. At B
alone designate any set I of inside indices and
any subset of I to discharge. Require a global
query on one hole transmitting on B⁰, giving
p on those discharged and transmitting or
giving p on the rest of I. This is effective by
inside synthesis. No promise is needed on T ∖ I.

For each t form a tree with unary tags as follows.
One can cut whole subtrees to b for this calculation.
At B alone, cut to b outside I and use p with
no tag where discharged. Otherwise follow the
plan, using the **first** arm at each split, p
at P₀ and no filters. Put a distinct unary tag
around each position, including a stop around p.
Apply the actual Fₜ to these trees. Normalize
with the tags free. Require a word on p. Write
wₜ for this word of positions, repetitions allowed.
This finite evaluation replaces the walk in
[the first-order version](slot_graph.md#4-finite-terminal-data).
A tag can occur several times through substitution.
Write T(S) for the t with at least one letter in S.
Let m be the number of positions.

There are three kinds of position.

1. Plain, requiring just the chosen A head.
2. Kept, requiring the same head on both sides
   or a literal B head on B alone.
3. Split, including stops. These use a global
   selector when T({j}) is free and otherwise
   need a paying block.

The rules permit a split even at identical heads.
In that case the two branches can still have
different tests above or below the head.

## 4. The graph

Begin with the set of non-free split positions as
terminal demands. A second kind of demand is a
subset S of positions with T(S) non-free, initially
none. It asks for **one** selector for a link,
available at all letters of S. Process one Y per
edge, innermost first. At this edge choose two
tuples a,b′ of reduced dark trees for its links.
Compute the projections Aₛ(a), Bₛ(b′) and the
sets Nₛ of section 2 where defined. Say x is
neutral if it projects the same way on both
and divergent if it projects differently. Only
X slots can have either property.

1. Choose for each position j a list Lⱼ of
   distinct slots projecting on A. At kept
   positions allow only neutral x's. At all
   other positions there is no such restriction.
2. For t concatenate the lists along wₜ,
   retaining first occurrences only. Require
   (2) on every prefix at this t. These are
   tests directly on the given inside supply.
3. Pay a nonempty selection of pending demands.
   For terminal j use a divergent x in Lⱼ
   preceded there only by neutral x's.
   For a link set S use a divergent x occurring
   in every Lⱼ with j in S, with no order
   requirement. Remove the paid demands.
4. Let N be the union of Nₛ over all listed
   slots. Compare the restriction of a to N
   with b′, at each link separately. A b leaf
   on either side imposes no condition there.
   At equal heads compare children. At the
   first unequal heads on a path make a split
   and do not descend further there. For each
   such split address e, including its link
   number, form

```text
S(e) = {j | e belongs to Nₛ for some s in Lⱼ} .
```

   Use a global selector if T(S(e)) is free.
   Otherwise add S(e) to the link demands.
   Keep identical pending sets once, including
   when a payment has just been made.

Accept at an empty state. There are at most
`2^(m + 2^m)` states. The finite choice of trees,
including b leaves, ensures termination even
when the original syntax can use arbitrarily
many earlier variables in a link. Take the
shortest accepting distance over final plans.

## 5. Extraction from any answer

The chain was proved in section 1. Take its actual
erased assignments on both sides. Use the normalized
reduced link and final trees at these assignments.
A before hit forces the final trees to transmit v.
An outside constant cannot supply v. Inside use
the upper main calls of section 2 all the way to F.
This calculation hits.

### Reading a position

At an address in one of the trees fix the formal
slots above it to the path projections. Put a
different fresh constant name at every remaining
formal slot, including the ground ones. A reduced
tree with a head here gives its name. A t tree
can also give b or p. This is a test of the whole
argument, called the address test below.

For a position with an A head use each t with a
head there. By disjointness it is the same head.
If the t tree has b, cut to b. Now vary one main
block i, leaving its slots free in the address
test. Keep earlier blocks assigned. Recompute
all later assignments, using Aₛ on the first side
and the upper W's on the t side. This still gives
related results on related choices, by section 2.

At the actual assignments the test reaches the
same name. Every slot of i read on the way
projects. The lists of first reads with directions
are identical on A and t. Indeed where both
project the directions agree by disjointness.
For a slot read on just one side put constant 1
there and D on the other. Put 0 at the names of
the reading side and 1 on the other. For an
order reversal put constant 1 at the earlier
of the two on each side and D at the later,
with names 0. The two hits are impossible in
both cases. This argument uses free slots of
**one** block. Later links do change with them.

Use the A list as Lⱼ for block i. It includes
the reads of the ancestors of j. These reads
may already have occurred on the way to j.
The duplication is intentional.

### Matching the two before trees

We specify when to keep or split a node with
two heads. Use the address test with **all**
older slots free. On A and B it reads a path
of older slots to the required name. All t
with a head there follow the A path up to
first repetitions, by the same argument as
above with the slots varied independently.
Compare the raw first heads on A and B. If
both read the same neutral x, give it its
projection on all sides and repeat. This is
valid also on every t with a head here.
For a common formal name keep that head.
Only neutral x's have been read and they are
literal on A, so each Lⱼ is neutral. If the
heads differ, split. Replacing the remaining
older slots by constants at distinct names
gives a global separator by sending the B
name to the second hole and all others to
the first. The t results select the A name
by disjointness. In the last case the next
head is a common older slot, necessarily a
divergent x since it projects on both sides.
Split here with this x available if needed.
Its predecessors in its own Lⱼ are neutral,
since those earlier x's were literal on A.
If an ancestor was split there is already
no B requirement below it on the A arm.

On B alone take I to be the t with non-b
result of this address test, under the full
assignments, among the t still following this
tree. Choose a filter discharging the largest
possible subset of I. Such a subset exists
because composition combines two filters.
For the remaining t the first head with all
old slots free must be common with B. Indeed
replace all slots by distinct constant names,
keeping separate names for the formal test.
No result can be b on I. Map the B name to
a hole and the others to P₀. A p result stays
p. This filter would discharge every t with
a different first head.

If the common head is a neutral x, its A
projection is literal even on the upper t
assignments. Fix it to that projection and
continue. In using the filter argument after
these fixings, work just on the remaining
indices. Compose the resulting filter **inside**
the original one. Thus discharges cannot be
lost. At a formal name keep the B head with
these neutral lists. At a divergent x stop
with these lists through x. With no remaining
t one may simply keep the B tree with empty
lists where no longer needed. A B projection
of any older slot must belong to X. These
rules apply at every child of a kept head.
Where no side requires a head use P₀.

### Why the final word gives the right prefixes

Here are details for nesting and copying. Fix an
input t and a block i. Take the upper calculation
of the final arguments. At every slot of block i
put one distinct unary guard around the result
of its actual value. Compute the later assignments
again. The guarded final result is a word on p.
It records exactly the projecting reads of c
at the current block, with later main calls
upper and the current tuple given by the upper
W's. If a constant slot is reached it can only
be a hit. For the moment retain a guard there
as well.

Normalize each guarded final argument with its
formal slots free. Its tree has guard words above
nodes and leaves. Prune repeated formal slots
as before. This is valid for all assignments
I,D,H of the guards, since after assigning them
each formal slot is tested on a fixed first-order
value. A ground result over unary guards is a
word and an endpoint. Values on I,D,H determine
its order of first occurrences and endpoint,
by testing a single constant and then opposite
constants at pairs, as in
[the word lemma](insertion.md#1-input-and-meaning-of-a-state).

The address test now reads just the concatenation
of the guard words down to the given head. One
can put that whole list there in place of the
last word. Under a fixed guard assignment reaching
this point all earlier guards on that path have
transmitted. Repetitions are harmless. Where
a B-only node is kept the corresponding reads
were only the neutral ones. At a stop use the
reads through the divergent x, ending at p.
At a discharge or P₀ drop the rest starting
here and use p. At a t cut to b we need no
further tests. Before the shortenings the all-I
hit could not have reached a b endpoint.

These replacements keep a prefix of the full
list of first reads at Fₜ. To see this, put
a fresh unary marker just above each discarded
continuation, before making the replacements.
Changing these markers from I to constant p
ends the normalized word at its first such
marker. This works even when one marker is
copied into an argument to the same callback.
Any path to a b cut was unused or has already
been cut off. All retained reads project, by
the address tests and the literal X values at
a B-only stop. In particular the retained list
ends before any constant slot of block i.
This proves the prefix assertion, including
when there are no retained reads. Substituting
the Lⱼ for the tags in wₜ computes exactly
this shortened list up to first occurrences.

Now leave the **actual** Yₜ at block i and use
upper calls elsewhere. The result still hits
by monotonicity. The computation down to this
block is just the earlier assigned tuples.
Its links e are disjoint from its A links a,
and the current c contains the later upper calls.
The prefix assertion and section 2 give step 2
of the graph on all its prefixes.

### Paying for earlier choices in links

Take a split address e from step 4 in a block i.
Its address test at A and B reaches different
formal names. For any t in T(S(e)) the corresponding
position reads an s requiring this node. Its
upper W projects. Thus the link at t retains
this node by section 2, and the test returns the
A name. Repeat the first-head argument for the
two before trees, peeling off neutral x's as
necessary. Either the set is free or there is
a single divergent older x read on the A address
test. It belongs to a strictly earlier block h.

This x occurs in the list for h at **every**
position in S(e). Indeed set just x of h to D
on A and recompute all later assignments. All
values decrease. The selected formal name at
the link address is lost. The new link trees
give at most the old ones. Concretely each test
of a path to a formal head now gives that head
or b. Apply the address test with distinct
names, or set the desired head to p and the
others to b. A different head cannot appear.
Hence a cut has occurred at or above e. At
Aₛ the indicated projection is lost by the
guard characterization of Nₛ. The position's
address test using s therefore loses its name
as well. Decreasing other slots cannot restore
it. Thus the test with h free had to read x.
Only A positions can use such an s, since the
X values need no link nodes.

Carry out the graph payments in reverse order
of blocks. Each outstanding demand has a payer
still to come by the two first-head arguments.
For equal pending link sets one such payer
suffices. Skip blocks paying nothing. This
gives an accepting path no longer than the
original chain. All these arguments concern
the original syntax of the answer, even if
an old variable was used at several different
nodes or in several arguments.

## 6. Reconstruction

Put one block per edge around the final F,
first edge innermost. A payment x selects on
its A and B projections. Put b at other arms.
A free set uses its global query instead.
The selector for a link is always in scope.

Build each link by the comparison in step 4.
Use a single required tree where the other
has b. At the first disagreement put the
selector on the entire two subtrees. With
both parts b use b. The A result dominates the
restriction to N. The B result dominates b′.
In particular A gives all required projections
and B gives the neutral and divergent ones
where used. This holds successively from the
outside in, by the definition of Nₛ, erasure
of the nested c and monotonicity. Extra heads
at b leaves do no harm.

At a plain final position wrap the chosen head
in the lists Lⱼ of all blocks, outermost block
read first and each list in its prescribed order.
A listed slot tests its A arm by taking the
continuation there and b elsewhere. Do the
same at kept positions. Their tests are neutral.
At a split use its selector first, with the B
tree on the B arm. The A arm has the lists as
at a plain position around the A head, or P₀
at a stop. If a block pays for this split,
move **its prefix through the paying x** from
its list to the front of the whole position.
Use the preceding neutral tests and the x as
selector, omitting those tests from the list
on the A arm. This preserves the order within
every block. Use the specified B-only filters
outside these expressions, and P₀ at unused
leaves. The resulting trees on A and B dominate
the guessed trees. They return v under g.
The projections and filters established at
erasure still transmit on restoring g.

**Inside.** As a lower bound at the final call
take wₜ on p with each tag replaced by the
ordered tests just printed. Use the A arm of
every required selector. Indeed the unused t
cuts give lower bounds, the applicable global
selectors transmit and the filters transmit
or hit. The unused arms of a tested slot can
be decreased to b. This proves the lower
bound on slot assignments consisting of their
prescribed A projections, misses or hits.
If a global selector was prescribed only on
T(S), ignore its unvisited nodes on t. This
is legitimate because setting their tags to
D in the word does not change it. Equivalently
cut them first in the t calculation.

Eliminating a block deletes all its tests
from the lower word. Suppose the shorter word
hits on some assignment to earlier blocks.
In it stop at the first H or at the endpoint.
Take the slots of this block strictly before
that stop in the longer word, retaining first
reads. They give a prefix π of step 2. All
earlier blocks' tests up to the stop transmitted.

The actual link tuple now dominates a|π. A
split needed there lies on the path of a
listed slot s of π at some position j read
before the stop. If a global selector is used,
t is in T(S(e)). Otherwise its paying x is
tested at this same j in a strictly outer
block. This happens **before** s. Indeed
s must be in U since X is literal on A.
Moving a terminal prefix can move only X
slots, and cannot move an outer x after s.
Consequently this selector transmitted in the
required direction. The rest of the link
comparison follows by induction on the tree.

The actual callback dominates Pπ. For a
minimal positive test of that path pass a
strict prefix and give H at the next slot,
or pass the whole path. Give D elsewhere.
The longer word hits on each such assignment
at that H or by the indicated old stop or
endpoint. All the tests are among the slot
assignments for the lower bound. Every hit
of Pπ extends one of these, so monotonicity
covers the other slots too. Equation (2) as
checked on the edge now proves the block's
hit. This proves the shorter lower word.
Induct outwards until the word is empty.

Thus the graph decides these inputs and
computes the stated minimum. To obtain a
return bound print a solution, expanding all
auxiliaries and normalizing. One can also use
enumeration after the positive decision. For
ground-head height h and M ≥ 1 bounding tests
in a move per row across all children, use
`(2 + |T|) M^h` by the [single-source rules](tokens.md).
Use zero on rejection. This counts all rows,
so in particular bounds local returns.

## 7. A link used inside a link

Here is a four-input example. Use `P = o → o → o`,
`Q = o → o → o → o` and `S = o → o`. All three
main parameters have order four.

```text
Z : (P → S → o) → o
Y : (P → S → o) → (Q → o → o → o) → o
F : (P → P → o → o → o) → o
```

Let L,R select left and right, π₂ the middle
of three, K a constant function, D the miss.
Write these abbreviations for the arguments
d of Y and e of F.

```text
[d] l r = d (λa b′ w. d π₂ a b′) l r
X l r   = e L L l r
U v     = e L R v b
H₀ v    = e R D v b
```

Use the following supplies, with D at the
appropriate slot types.

| Row | Z c | Y c d | F e |
|---|---|---|---|
| A | `c L I` | `c L (λv.[d] v (c D D))` | `g (λv.U (H₀ (X v b)))` |
| B | `c R D` | `c (λl r.[d] (c D D) r) D` | `g (λv.X b v)` |
| 0 | `c L D` | `c D (K ([d] (c L I) b))` | `U (X p b)` |
| 1 | `c D (K (c L I))` | `c (K (K (c L (λv.[d] v b)))) D` | `X (H₀ (U p)) b` |

For example, take

```text
Z (λj h.
  Y (λx u. F (λf q l r. f (q (x l r) (u l)) (h l)))
    (λf l r. f (j l r) (j l r) b)) .
```

In [d] the two copies of the argument choose
different nodes. For j = L the inner d uses
the middle arm and directs the outer test to
the first. For j = R both use the middle.
The last arm is immaterial. The final argument
has two internal nodes and three ground slots
in its reduced trees, counting occurrences.
One cannot just count one position for e.

There is an independent check on the minimum.
At the two before supplies the nested `c D D`
can be changed to b without changing the result
on any closed test. With the slots free a callback
either starts with a slot and then `c D D` misses,
or ignores both. This works also on shifting.
Inside, (1) follows from the previous
[mask calls](mask_graph.md#1-inputs) with the
binary argument [d]. Replacing b by p in the
upper supply only increases it. The D test
for the binary slot holds at 0 for Y and at
1 for Z. The other slot is D on B.

Replace these globals in any solution by their
definitions via the [distance family](distance.md#1-parameter-family),
using the binary [d] and the three expressions
X,U,H₀. This preserves the main length. Indeed
each Y still follows its first argument to the
same F, and the inserted expressions are only
in links or final arguments. The two words are
`1 0` and `0 2 1` with mask {1} for Z and {0}
for Y. The distance to a missing letter is two,
via `0 → 1 → 2`. Even the larger family with
both masks for Y needs two. The displayed
answer attains this since [d] acts like j.
This verifies the minimum independently of
the new graph, using the earlier draft theorem.

## 8. Scope of the checks

Run `python3 -B branch_sites.py` here. The
[program](branch_sites.py) tests both Y supplies
inside on all 24 reduced callback trees and
68 reduced link trees. Of 3,264 combinations
737 hit. Comparing with all compatible dark
links and the allowed prefixes gives 8,831
checks of (2). Of the 81 with an actual link
use, 36 trim a nonempty part of the tree.

For the final callback the program checks all
486 choices of a row and five unary tags, both
with ordinary and repeated ancestor tests.
Sorting the tags instead changes eight answers.
It checks another 1,024 typed rows on 256 edits
including the original example. Twelve variants
pass all four rows. The typed checks use long
normalization, the finite observer and a
separate head calculation. They test the
example and local lemmas, without implementing
the full decision or the global query oracle.

The comparison with A, the before root forms
and the main-chain hypothesis are restrictions.
There is another specific limit. A slot which
can project on B must have a fixed projection
on A. Otherwise it might itself need an older
selector in its link. Putting it at the front
of a split could then put it **before** the
test paying that link. Section 6 would no
longer justify that payment.
