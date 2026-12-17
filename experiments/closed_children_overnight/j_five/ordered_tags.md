# Comparing the older variables needed by one unary slot

**Ordinary theorem for review at J.** Allow two
erased before inputs and two inside inputs, or
two groups of inside inputs as in section 1.
At the heads left after the usual edits, allow
one unary slot, any number of branching slots
and any number of ground slots at the continuing
argument. Other arguments can have any number
of unary and ground slots. Two finite conditions
in section 1 give a computable bound on simultaneous
local returns.

For example take a parameter with one callback
binding a single branching slot f, one unary u
and any number of ground slots. Give the other
callbacks any numbers of unary and ground slots.
Allow any number of such parameters and any
others without branching slots. Suppose on both
inside inputs it is impossible to transmit a
name by reading f and then u. This alone suffices
for the whole family. The other order can have
arbitrary dependencies, including the
[shared unary](prefix_cost.md#5-a-worked-example-and-the-shared-unary)
that defeated the preceding scan. There is no
requirement on the before supplies in this family.

We also allow a change in order between the
two inputs. One input can read u and then f
while the other reads f and then u. We control
which changes can occur together by a priority
on the two groups. This is a sufficient test.
The unrestricted bound remains open.

The central step uses the other arguments of the
head twice. A tag marks each older variable with
a choice of arms. A new unary expression can
detect both a **missing** tag and an **extra**
tag at a successful probe, by comparing it with
the before input which needs the unary slot.
A disagreement can finish one group early.
Agreement can provide a choice usable across
both groups.

This is work for [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).
It depends on the linked arguments. See the
[bounded checks](ordered_tags.py). There is
no independent review or Lean verification here.

## 1. Finite hypotheses

Use the [two-level conventions](rows.md#1-terms-and-levels),
one atom o of order one and arrow order
`max(1 + domain order, range order)`. Use
long normal forms, αβη conversion and
simultaneous capture-free substitution. With
`S = o → o`, `I = λx:o.x` and `g : S → o` the
target `J = λg.g I` has order four. At unknown
order through five use the [finite preparation](rows.md#3-removing-nesting-from-the-input)
allowing nesting, duplication and erasure, with
[closing and pure conventions](uniform.md#1-scope-and-the-spare).
In one prepared list seek a ground body over
the formal parameters (globals) and the spare b.
Before, supplies over b,g must give g I. Inside,
supplies over b,p must give p. The body has
no direct access to g or p. Use the positive
comparisons, including erasure of g to `λz.b`
on shifting before to inside.

Group before requests by identical componentwise
erasures in long form up to α. Use at most two
classes, with erasures d₁,d₂. Partition the r
initial inside indices t into at most two groups.
Require that within a group no two **erased**
inside inputs (put b at p) can return opposite
holes on any expression over the globals, b and
two ground holes. Two arbitrary indices can be
kept separate. As in [the earlier two-group proof](domains.md#1-finite-hypotheses),
these are finite tests using the repository's
projection decision based on Padovani's
cellularization. Enumerate partitions if needed.

At a global y its arguments are callbacks which
bind slots of types `oᵏ → o`, including k = 0.
Inside, D denotes constant b, H constant p, and
all other slot entries project. A quiet tuple
has no hits. A slot branches for k ≥ 2. Use
[the preliminary before reductions](domains.md#1-finite-hypotheses)
including the finite library of [single-slot edits](retry.md#5-what-remains-on-an-arbitrary-list).
Group the before moves by class, trim quiet
projections to the readings through g and down
to its bound x, and keep the shifted positives.
Use a class loss when possible, including the
[move on an exclusive early direction](union_probe.md#3-removing-one-class).
If all branches can be edited away take that
option immediately. With fewer than two classes
use restart and if d₁,d₂ cannot be separated by
a query use [the union argument](union_probe.md).

Only at an unresolved head keeping both classes
in the same argument i with a branching slot
do we impose the following requirements. All
branching slots are now at i, have opposed
directions in the two quiet tuples δ₁,δ₂ and
are first used under g. Allow **at most one
unary slot u at i**. A missing unary needs
no tests referring to it. Take first readings.
The words W₁,W₂ up to g are each empty or u.
If u is in either, both quiet tuples transmit
on u. Call u full when both transmit on it
and restricted otherwise.

### Paths

Let `Y_s(c)` be the supply of y with c at i
and the other callbacks (siblings) fixed at s.
A path σ lists distinct positive-arity slots
and their directions. Write `Tσ(z)` for the
callback taking that path to a fresh z and
giving p off the path, `Bσ(z)` with b off it.
A named path at t on s has `Y_s(Tσ(z)) = z`
there. This is equivalent with B in place of
T. The empty path is allowed. Every prefix
is named on the same s. See [the proof with
free holes](vectors.md#named-paths).

Test simultaneously any choice of one path
ρₜ per inside index, named on some denotable
siblings there, or absence. Within either group
restrict to paths which are prefixes of a
single list. This is justified in section 2.
The data R consisting of these paths, the head,
position, quiet tuples and W words are the base
record. Test the following.

1. **Tags after the first branch.** Use [the
   later probe test](individual.md#inside-does-the-first-probe-suffice-for-later-tags).
   If σ is named at t and begins with unary
   word U followed by f at arm j, require
   `Y_s′(Tσ(p)) = p` for every denotable s′ at
   t for which `Y_s′(λslots.U (f z₁ ... zₖ))`
   gives zⱼ. Use distinct fresh holes. There
   is no condition on the tags added at f
   itself, even when U is nonempty.
2. **Priority.** Fix one strict order on the
   two groups for the whole list. Only when
   u transmits at **exactly one** quiet tuple
   make the following test. In a group G take
   a longest path. If u precedes a branching
   slot on it, require G to be higher than
   the other present group whenever
   * u is itself preceded by any branch on
     that longest path, or
   * on a path of the other group u follows
     a branch.

It suffices to test these implications for
both possible orders and use one which works
throughout. All the data and probes are finite
by the [denotable tables](rows.md#2-computing-the-finite-data)
and the [finite callback trees](first_difference.md#1-the-finite-test).
Neither condition requires a successful witness.
With just the one f and u at the active position
in the example of the introduction, test 1 adds
nothing unless a named path can have f then u,
and both reasons for a priority are absent under
the stated hypothesis. If another argument
carries both before classes, the slot f is
removable by restart.

## 2. A word of tags on the way to u

Follow a successful expression at the written
entries, to be implemented by dominating terms
on the physical variables. Use [the two-group
invariant](domains.md#2-rows-and-directions).
Each older written branching x has two opposed
quiet directions. Its ordinary projections,
where present, agree within each group and
give one of those directions. A shift creates
a reserved row agreeing with its before class
where it projects. Older unary and ground
entries may also be constants. Assume no
older branching variable is read up to g in
the parent. Otherwise move a class already
at that parent.

For a group with projections at x keep a list
of labels. Each one selects the two corresponding
holes on the dark quiet assignments. It gives
a specified one of the holes or H on its domain
at each index t of the group where x currently
has some projection. Every projecting row there
lies in all the listed domains and at least one
label has x's direction. The domains refer only
to retained entries and t. These statements
persist on descendants and restriction of rows.
No list is required at the root.

First apply [the preliminary term](prefix_cost.md#1-clearing-the-way-to-the-callback)
with an answer E to the existing inside rows.
E is available by the original successful
parent. In particular no remaining ordinary
row is idle, and no older branching tag is
consulted in the empty probe. The empty path
can be paid even putting every older branching
variable at D in the siblings, old unaries at
I and old ground names at b.

On each ordinary row read the [named path](short_save.md#the-path-for-one-row)
of the written callback with its slots free.
After a named prefix ν take the next slot v,
asking `Y_s(Tν(v z₁ ... zₖ))`. On a name,
continue by that direction. On p finish
before v. A further endpoint can only be p.
At a repeated slot take the earlier direction.
Use the longest reading at each t for ρₜ.

All readings in one group are prefixes of
one list, with the same older branching tags
on every common named probe. This is [the
common reading argument](short_save.md#compatibility-across-inputs).
In brief, take the common directions of older
variables where available, arbitrary ones if
absent. Actual rows cut the resulting trees by
constants. Different reached fresh heads would
give a query with opposite holes on the erasures.
For the sibling probes put an independent unary
tag around the result of each old variable.
A named reading gives a word of tags ending at
that name. All visited tags must transmit on
that row. Different final names, or a tag used
on only one of two named readings, again give
a separating query by putting distinct holes
at the ends or at the extra tag.

For a group with some branching reading write Z
for the older branching tags on its **first**
branching probe. Every row reaching a named
branch in the group projects at all x in Z.
Every older branching tag on every named prefix
in the group belongs to Z. Earlier tags persist
on extending a named prefix, since otherwise
putting the missing tag at D loses the earlier
probe but keeps the later one named. Common
tags transfer this observation between indices.
For a later extra tag put just that tag at D
on the common data. The first branching probe
would still select its hole but the later
one would fail even with endpoint p. This
contradicts test 1. This uses the tag word
at the longer named probe itself. At a group
with only a named u and no branch, take Z
from u. With only the empty path use empty Z.


## 3. Shortening at u

Write h for the fresh block in the real call.
At a unary u use the outside of the expression

```text
Xᵤ(z) = hᵤ (A (... z ...)) .
```

The dots below A may consult other blocks, or
just transmit. A is an expression in one ground
hole. Initially take the identity.

If u misses on both quiet assignments, take A
constant E and shorten every path at its first
u, excluding u itself. On a row naming u at
prefix ν, the actual siblings meet the probe
`Y_s(Tν(u p)) = p`. Use this for the fresh tests
when comparing with a retained block. After the
earlier letters this requires hᵤ to hit or pass,
either of which implements a hit. If u was
unextended and must hit, use the original test
with b instead of p, requiring the fresh hit
after that prefix. No use of the dots is needed.

There is a second opportunity. Suppose that u
passes in **exactly one** quiet tuple, of class a,
and that the longest paths of both groups begin
with u. Let

```text
Q(z) = Y_s(λslots.u z)
```

using the actual written siblings over the older
variables. On the dark quiet assignment of a
it gives z. Indeed the word Wₐ is empty. The
callback returning `u (g I)` passes the sufficient
before test. There are no shifted positives of
the written argument, since its erased body is
b when no slot is read before g. Thus substituting
g I for the hole gives g I through the dark
application. Only the hole could supply it.

Compare the older branching tags in Q on this
assignment and on the named initial u of either
group. In a group the set does not depend on the
choice of this row. If the two groups have
different sets there is a difference from a at
one of them. Choose **one** differing x. Put
Kₓ(t) for the constant function of x's arity
returning t. Use one of the following expressions
for A. The replacement concerns the written x in
the siblings of Q only, leaving E unchanged.

| Difference | A(z) |
| --- | --- |
| x on a, absent in that group | `Q(E)` with x replaced by Kₓ(z) |
| x absent on a, in that group | `Q(z)` with x replaced by Kₓ(E) |

In both cases A transmits on the dark assignment
of a. At every row naming u initially it transmits
or hits. It hits throughout the group used for
the difference, on all rows naming u. These facts
come from the tag word. A first encounter with
the chosen tag returns the replacement and its
absence leaves the endpoint unchanged. A has no
obligation on the other quiet assignment, since
u misses there. When the two sets agree leave A
at the identity. One may also use a difference
with a when the two sets agree.

On each group so discharged shorten all its
initial-u paths to empty. Use `λslots.u p` for
the fresh positives on the shortened rows. If
the group is not discharged keep the original
paths, allowing A to hit instead of transmitting.
No other row reads through A. In particular a
last unextended u has a fresh hit when reached.
There is no u to check on W₁,W₂ for either of
these shortenings. Both before words are empty.
No tag comparison with an unobserved ordinary
row has been made.

Recompute R, Z and participation with the retained
prefixes. A participant names a branching slot on
the shortened path. Prefix compatibility and the
tag conclusions of section 2 persist. In particular
truncation after an earlier branch leaves its Z
unchanged. Record also the initial-u tag set Z⁰
in each group, empty unless u starts its remaining
longest path. It is a subset of Z.

### Direct use of an older choice

If there are no participants, use the global
separator of d₁,d₂. If some x is in Z in every
group with participants, use that variable as
the separator, routing its quiet arms to the
corresponding holes. In both cases use no retained
block. This is the [direct comparison](short_save.md#the-first-use-of-an-older-choice).
For a branching slot w with its two quiet arms
j₁,j₂ use

```text
d_w(z) = h_w z ... z
vⱼ(z)  = h_w E ... z ... E                 (z at j)
X_w(z₁,...,zₖ) = d_w (separator(vⱼ₁(zⱼ₁),vⱼ₂(zⱼ₂))) .
```

At a participant take **all** fresh positives of
the actual written callback. In particular do
not treat an off-path projection on a test with
p on the other arms as evidence of a hit of that
callback. The chosen x projects on every such
row. Each fresh projection on a branching slot
is preserved if it is the selected one and gives
H otherwise, by E. Use the ordinary fresh unary
and ground entries, with A inserted as above.
For A constant E this preserves or improves
every fresh unary. For A comparing tags **every**
participant named u initially, so there too it
transmits or hits. Promise the improved entries.
Every promised branching projection is in x's
direction in that group and inherits its entire
list of labels. If x is used at more than one
fresh slot each such placement can use the
same labels.

On a nonparticipant use just the fresh positives
along its unary path as in [the single-row
argument](short_save.md#the-path-for-one-row),
including the indicated shorter test if shortened.
They need no branching projections. Any required
branching hit uses d_w alone. Before, and on
reserved rows, use section 5 omitting the saved
calls. On the latter only unaries in Wₐ are
needed and A is the identity there.

We are left with a participant but **disjoint
Z sets**. Indeed if just one group participates
its Z must be empty. If both now start with u
and u is restricted, it passes on exactly one
quiet tuple, and both initial-u sets Z⁰ must
be empty. They agree by the comparison and are
disjoint.


## 4. How much of a block to keep

For each group G let L_G be the union of the
**whole lists** of labels at x in Z for G.
Let U_G be the corresponding union at x in Z⁰.
Take empty sets for absent groups. Write
`ok(S)` when all labels in S have their domain
conditions on the current row. Use the joint key

```text
(R, L₁, U₁, L₂, U₂) .
```

Here 1 and 2 name inside groups. A group which has
only an initial u still supplies its lists. Place
one full block F at the first use of this key. Use

```text
Y⁺(λF. Y_s(λh. M with its new slots replaced by X))
```

inside the preliminary term. On reuse omit the
outside call, keeping the same F. M is the real
continuing body. Y⁺ uses modified siblings.

* At an older branching variable x in Z for G
  use one of its labels in G of x's direction.
  Route the two holes to the two quiet arms of x.
  There is no conflict by disjointness of the
  two sets Z.
* At every other older branching variable use
  the global separator routed to its arms.
  Replace old unaries by I and old ground names
  by b.

On a surviving ordinary row at t in G choose π
by taking the first applicable line.

| Condition | π |
| --- | --- |
| `ok(L_G)` | ρₜ |
| ρₜ starts with u and `ok(U_G)` | just u |
| Otherwise | empty |

Then `Y⁺(Bπ(p)) = p`. For the full path use
a witness row naming it. Each x read on its
probe has a projection on that row. At the
present row of t every required label has the
same direction or hits. Thus the result follows
by applying the free tags and improving to H.
Old ground names were not read and old unaries
read on the witness row passed. For the second
line use the witness for the initial u alone with
its smaller set of tags. The last line follows
from the preliminary term. Conversely, π always
covers the path of the actual row. A row naming
a branch projects at every x in Z. A row naming
only u projects at every x in Z⁰.

Pay the minimal positives of `Bπ(p)`. A test
passes by the prescribed projections through
a strict prefix and has H at the next slot,
or passes the whole path. Unspecified entries
are D. There is no off-path arm. The selected
line of the table is unchanged on descendants
whenever the same key is used, since all
domains refer only to earlier entries. Thus F
always passes the required path or hits along it.

### One block for the labels of a group

For each group G with a participant choose a
second key. Its block C is **the F of the first
placement with this second key**. No new call is
needed. We will insert diagonal applications
of some of its slots in X, called monitors.
Use the following three cases, in order.

1. If no restricted u precedes a branching
   slot on the longest path of G use the key
   `(R,G,L_G,U_G)`. Use no monitors for C.
2. If a restricted u precedes a branch in G,
   starts the longest path there and follows
   no branch on the other group's paths, use
   the same short key. Monitor the single slot
   Cᵤ at u.
3. In the remaining case use the entire joint
   key with G. Monitor **all** positive-arity
   slots of C, each at its own position.
   Here C is F on every use. By priority any
   other present group has strictly lower rank.

The cases are determined by R,G. A group
with a branching path may have other indices
with only short paths. When the whole group is
present at the first placement with these keys,
all the paths in R apply, including the short
ones. Descendants cannot create new rows of
an initial input once it is absent.

In case 2, whenever an actual path names u,
the slot Cᵤ passes or hits. Indeed u is first
on that path. At t in G the same U_G was used
at first placement and it is available on this
row. At t in the other group **both groups
start with u**, so section 3 gives empty Z⁰
on both. At this earlier placement that same
conclusion held, even if the other group's
lists were different. Thus u was paid there
as well. In case 3 we pay through the entire
needed path. An earlier H can leave a later
monitor missing, but we will already use the
earlier H in the path's own order.

## 5. The simultaneous comparison

Use `Jᵥ` for the composition of the diagonal
monitors at v in group order. Use I if none.
Take all the following expressions at once,
using section 3's d and vⱼ, with quiet arms
j₁,j₂ at each branching w.

```text
ground         Xᵥ = hᵥ
unary          Xᵤ(z) = hᵤ (A (Jᵤ (Fᵤ z)))
branch         X_w(z₁,...,zₖ) = d_w (J_w (F_w b₁ ... bₖ))
               bⱼ = vⱼ(zⱼ)    for j in {j₁,j₂}
               bⱼ = E          otherwise .
```

### Ordinary rows

Use the fresh positives from section 3 when
the path was truncated, those of `Tρ(p)` on
reaching a p endpoint on path ρ, and those of
`Tρ(w b ... b)` on stopping before an unextended
slot w. The **actual** siblings suffice with
these tests. In the last case the probe itself
gave p with the arms free. A ground w just
requires a fresh hit there.

Read along the actual path. A fresh hit is
used first. An inserted A at a named u passes
or hits. Next take the monitors. For case 2
the single entry passes or hits. For case 3
no miss can be first, by the last paragraph
of section 4. The same holds for F. At a
branch a fresh projection different from
F's named arm gives H, using E in the unary
test. A saved arm outside the two quiet ones
also gives H. Thus an off-path projection
in the fresh tests is covered. If all pass
we reach the stated endpoint, or the final
fresh hit, or a u forced to hit by section 3.
No test needs a ground projection.

Promise only projections followed before
stopping and the required hit if any, with D
elsewhere. Applying the written body on these
entries indeed reaches p. Repeats have their
first direction. In particular a promised
branching projection is in one of the quiet
directions and is common on its group. Every
monitor through such a projection has passed.

### Before and reserved rows

On a required quiet projection all copies from
the same R have that projection. All diagonals
at it pass and A transmits if u is required.
Each routed older variable in the outer siblings
has both its dark quiet projections. This proves
the quiet comparison.

For the other rows use [the unary comparison](domains.md#before-and-reserved-rows).
In detail, on a reserved row of class a take for
F the stops of Wₐ and the test passing Wₐ. The
outer call at `λslots.Wₐ p` succeeds. Give all
older branching variables D on the dark parent
and change the surviving g to a constant p.
It still reaches p by absence of any such early
older read. The active body is bounded above by
Wₐ on p, and raising the old unaries to I and
restoring any branching values in the siblings
then suffices. The actual inner positives use a
prefix of Wₐ ending in p or b by the reserved
invariant. At an immediate outer shift F has
a stop and the inner call uses stops or passes
through Wₐ. At an immediate inner shift with
quiet F take just stops. On reuse there is no
immediate outer shift. Any nonempty Wₐ here
is just a full unary. There is no monitor or
nontrivial A at it. Its fresh hit works first,
then any saved hit. Passing both is required
only for a p endpoint. At a new shift there
is a stop. No earlier labels need a promise
on reserved rows.


## 6. Counting saved choices

Suppose a new w projects in G with direction a.
Every such row is participating. Pass to w the
whole of L_G. Each listed domain holds on the
projecting rows. Each expression works on its
domain at every relevant t since some such row
there projects at its original x. If the set
already contains direction a stop here.

Otherwise add the label consisting of the second
key of G, w and a. Use its C from section 4. On
each t in G with w on ρₜ, the prefix through w
is the same. Use the domain

* `ok(L_G)`, and
* if restricted u occurs before w in that prefix,
  Cᵤ passes.

A projecting row lies in this domain by section 5.
To make the label apply C_w to the two holes in
its quiet arms and b elsewhere. Surround it by
the diagonals of **all preceding letters** of the
prefix in order, omitting restricted u. All
included diagonals transmit before. On any row
of this domain the payment at C covered the
whole prefix. The one omitted letter, if any,
passes. The first H is therefore returned, or
the saved w gives the required hole. The same
label always means this expression, regardless
of when its direction was first needed.

The inclusion `U_G ⊆ L_G` is important. Every
citation of a label for G in a new label for G
is inherited, with its whole previous list of
same-group citations. A new direction is added
only in its absence. With two directions, a
chain for one group can therefore have at most
two labels. All remaining citations go to a
strictly lower group. The second key of case 3
is the only source of those citations.

Let N bound the finite number of base records R
and m bound the number of branching slots per
callback. Take both at least one. Start n at zero.
For each group in **increasing** priority use

```text
s₀ = 0
sᵢ₊₁ = 4 N m 2^(2(n+sᵢ))        for i = 0,1
n ← n + s₂ .
```

Indeed each earlier label already names its group.
Only its membership in the two lists of that group
needs to be specified. Here n counts possible
labels for all lower groups together, and sᵢ
bounds the current group through generation i.
The extra factor allows two directions and a
choice of short or long key. Including the two
class losses gives a bound on full blocks on
one path of

```text
d = N 2^(2n) + 2 .
```

Use [bounded promotion](promote.md#6-termination-and-scope).
The assertions on K, E, A, the direct selector
and the siblings use [positive inside synthesis](cuts.md#2-a-finite-obstruction).
An expression in one hole needs only positive
tests with that hole at b or p. Transmission
only demands the test at p when H is also
acceptable. On dark data a hit of that test
implies actual transmission. Use the [unary
factorization](outer_siblings.md#2-a-projection-with-a-unary-guard)
for a direct selector and the [usual word
places](colours.md#3-a-finite-list-of-operations-for-the-syntax)
for earlier unary names. Thus A, for example,
is one unary parameter in the recursive operation.
None of the tag sets, lists attached to written
variables or domain conditions needs to be read
by this operation. Only the bounded blocks,
unary arguments and finitely many routing choices
enter the syntax. The existence induction is
[as before](domains.md#6-the-bound), by class
count and descent into original callbacks,
using the finite edits at each global.

On rejection use zero. On acceptance print a
witness or enumerate fairly to the first one.
After expansion, any pure substitution and
long normalization, let h be its ground-head
height. For q before and r initial inside
requests take

```text
(q+r) B^h
```

with B at least one bounding the [original tests
for one child of one row](tokens.md#2-a-smaller-kind-of-move).
Take finite maxima across the prepared lists.
This is a computable sufficient bound on
simultaneous local returns for **some** solution.


## 7. Examples and limits

Take `P = o → o → o`, write L,R for its
projections and K for making a unary constant.
Use

```text
w : (P → o) → o
y : (P → S → o) → P → o
e : P → S → o

w (λx. y e x) .
```

These orders are 4,4,3. The abstraction over
the three globals has order five. Use

```text
       w c    y c d                     e f u
A      c L    c L I                     g (λz.f (u z) b)
B      c R    c R D                     g (λz.f b z)
U      c L    c D (K (d (c L I) b))     u (f p b)
V      c R    c D (K (c R I))           u (f b p) .
```

A,B give g I and U,V give p. At A one can
also take `y c d = c L (λz.d z b)`. In either
case q given by `q l r = w (λx.x l r)` gives
the separation of the erasures in each pair.
Take `E = e q I`. At y the two paths are
u followed by f in the indicated directions.
An initial f cannot be named on U or V.
In the first version u's probe reads x on U
but neither on A nor on V. Use

```text
A(z) = y (λf u.u z) (λl r.E)
```

as the unary expression of section 3. It
transmits on A,V and hits on U. After this
change no tag is needed for V. Even a constant
miss at the outer sibling suffices in this
example. In the second version the tag occurs
on A,U but is absent on V. Use instead

```text
A(z) = y (λf u.u E) (λl r.z) .
```

It transmits on A,U and hits on V. Now x
alone provides the direct choice on U. Using
the latter expression in the **first** version
loses the bound variable of g on A.

### A reversal of priority

For example with quiet tuples (L,I) and (R,D)
and the same callback type, take one parameter
using

```text
U     c D (K (c L I))
V     c R I
```

and another exchanging the two inside supplies.
At the first parameter U can name u then f,
never f then u. V can name f then u. The
second parameter has exactly the reverse
demand on a priority. This is just a failure
of the test, even with no older variables
needed in the supplies. There are other bounds
for [two slots alone](diagonal.md). The point
of the order test is to bound the number of
**different dependencies on older labels**.
No assertion is made that these two simple
heads need any such labels.

With the first parameter, on V the stop (H,D)
of a saved test through f then u gives b if
only its u is consulted in `f b (u p)` and f's
current test is R. Using its f monitor first
returns p. This is why a changed key with no
payment for that earlier slot can be dangerous.

Run `python3 -B ordered_tags.py` here. The
[controls](ordered_tags.py) check 24 typed rows
by long normalization, the finite observer and
head reduction, plus eight open terms. They test
the two directions of the unary comparison on
all triples of words of length at most three
over three older tags. With one binary, one
unary and one ternary they check 3,673 ordered
pairs of paths, 844,466 comparisons of actual
and stored tests, 16,164 choices on their domains
and 300 comparisons at truncation. They include
the reverse priority and the earlier hit. These
are bounded checks. They do not implement the
decision construction or verify the general
proof.

A next step is to control a dependence in both
directions without counting the names of all
earlier choices alternately. Later tags first
seen after the first branch, several restricted
unaries at a head and more before erasures also
remain to be handled in general.
