# When an earlier choice is available on only some returns

**Ordinary theorem for review at J.** Two erased before
inputs and **any two** initial inside inputs have a computable
bound on simultaneous local returns under the inside tests
in section 1. The result also works for two sets of initial
inside inputs as in [the preceding argument](individual.md).
There is **no requirement to add any identities to a quiet
before test**. In particular, the unary stops leading to a
choice on the inside can all be at slots that miss before.

The idea is to keep a choice only on a specified set of
returns, called its domain. It must still make the two
before choices on the two dark assignments. On its domain
one knows which of these **two** choices it makes, allowing
a hit as well. If a later probe needs it, the rows using
that probe lie in its domain. This gives a smaller domain
for the new choice. A chain of new choices cannot simply
continue. Both directions are available on the smaller
domain after one change in direction.

There is a second issue. A call can depend on a previous
choice on one input and be independent on the other.
Even if every chain is short, changing the earlier choice
on one input might force a new one on the other, over
and over. Section 5 ties the new choices to the **first**
placement for the relevant input separately. This requires
a check on where certain unary slots are read.

Here is a simple family with no test on the before supplies.
Put `P = o → o → o` and `S = o → o`. At each parameter
with branching slots, one callback c takes a P and a list
of unary slots. All other callbacks may take any numbers
of unary and ground slots. At each inside input allow

* `c d D ... D` with d arbitrary, possibly computed
  from the other callbacks, or
* `c D ... (K (c d ... I ...)) ...`, with the displayed
  unary positions the same and all other slots D.

K forms a unary constant. D is a constant miss. There
is no use of c in d in this family. In the second case
the initial unary is needed to reach the branching slot.
Thus no named path has a unary after a branching slot,
and the only transmitting unary probe works with
the other arguments missed. There can be many such
parameters. Parameters binding no branching slot have
no restriction. Section 7 gives an example where
a choice needed on just one input **cannot** be made
on that input's entire set of returns.

This is work on [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).
It uses ordinary lemmas from the linked notes and has
[local checks](domains.py). It has no independent review
or Lean verification. The general bound remains open.

## 1. Finite hypotheses

Use one atom o of order one and arrow order
`max(1 + domain order, range order)`, long αβη forms and
simultaneous capture-free substitution. Take `g : S → o`,
`I = λx:o.x` and `J = λg.g I` of order four. Use the
[finite preparation](rows.md#3-removing-nesting-from-the-input)
at unknown order at most five, allowing nesting and repeated
occurrences, with the [open and pure conventions](uniform.md#1-scope-and-the-spare).
Seek one ground body using its formal parameters (globals)
and the spare b. Before, give these parameters supplies over
b,g and require g I. Inside, give supplies over b,p and
require p. The body has no direct access to g or p.

As in [the two-set argument](individual.md#1-setting-and-tests),
keep the initial inside requests inside. Erase g to
`λv.b` or p to b. Group before requests by identical
erased global tuples in long form up to α. Allow at most
two such classes, with erased tuples d₁,d₂. Partition
the initial inside indices t into at most two sets.
Within each set no two erasures can select opposite
holes by a ground query over the globals and b. The
[query calculation](cuts.md#1-a-fixed-finite-family-of-global-tests)
uses the repository's projection result based on
Padovani's cellularization. We test the sets, even
if supplied, and can enumerate partitions.

Use the [positive comparisons](rows.md#1-terms-and-levels)
on denotable values. At a parameter y, its arguments
are callbacks binding slots of types `oᵏ → o`. The
arity k is variable, including zero. A slot can
project, miss (D), or hit (H, constant p inside).
A quiet tuple has just misses and projections. A
slot branches when k ≥ 2. At a chosen argument i
write `Y_s(c)` for the supplied y with c at i and
the other callbacks, the siblings, set to s.

Use the [before quantifiers and preliminary alternatives](individual.md#before-can-every-unary-slot-transmit)
through the last single-slot restart or class removal.
We recall what remains. On a step keeping both classes
in one position i take a common met sparse move per
class, using dark head and siblings. Keep all shifted
positives and trim the quiet tuple to the directions
used up to g and then to its bound x, taking the union
within a class. Apply [one-slot edits](retry.md#5-what-remains-on-an-arbitrary-list)
where possible, including to the siblings. The head
library is finite. Test the edited heads as well.
If a direction used on the way to g is missing on
the other class use [class removal](union_probe.md#3-removing-one-class).

We apply our tests only when branching slots remain
and neither alternative applies. All branching slots
are then at i. Each of them is first needed under g
with opposed directions in the two quiet tuples
δ₁,δ₂. Write Wₐ for the word of unary slots read
before g at class a, keeping first readings only.
Every letter of either word transmits at both tuples.
Call any unary slot transmitting at both **full**.
Call every other unary slot **restricted**, including
a miss at both.

### Inside tests

A path σ lists distinct slots with a direction at
each, including the unique direction of a unary.
Write `Tσ(z)` for the callback following σ to z
and giving p off the path. Write `Bσ(z)` for the
same callback with b off the path. Call a path named
at t if `Y_s(Tσ(z)) = z` for some denotable s there,
with z fresh. This includes paths of length zero.
Every prefix is named on the same siblings. At
endpoint p it still hits by shortening. At b it
misses since the longer path with b misses and
shortening to b gives a lower bound.
At each of the remaining heads and positions require
the following tests.

1. **Unary paths.** At every t require
   `Y_bottom(λslots.p) = p`, with every sibling
   constantly b. For every named unary word U
   require `Y_bottom(λslots.U p) = p` too.
2. **Later probes.** Use [the earlier test](individual.md#inside-does-the-first-probe-suffice-for-later-tags).
   For a named σ starting with unaries U then a
   branching slot f at arm j, require
   `Y_s′(Tσ(p)) = p` whenever the first branching
   probe `Y_s′(λslots.U (f z₁ ... zₖ))` gives zⱼ,
   on any denotable s′.
3. **Order of unary slots.** For any simultaneous
   selection of one named path at each of any subset
   of the t, include also the two before words W₁,W₂.
   There must be a set V of unary letters satisfying
   the following conditions. Include in V
   every restricted unary letter occurring before a
   branching slot on any selected path. Every occurrence
   of any member of V on a selected path must be
   preceded only by other members of V. In particular
   it cannot follow a branching slot. A restricted
   unary between two branching slots is thus excluded.

For test 3 one need only start with the required letters
and close under predecessors, failing if a branching
slot is needed. Take the least such V. One can omit
selections which do not give prefix-compatible paths
within each set of inputs. These are finite tests using the
[small trees for the before choices](first_difference.md#1-the-finite-test)
and the [denotable tables](rows.md#2-computing-the-finite-data).
Section 6 gives a finite count even with arbitrary
numbers of branching slots.

## 2. Rows and directions

Use [common moves](probes.md#1-erasure-and-common-before-tests)
within a class. At fewer than two classes use
[restart](retry.md). If no query separates d₁,d₂ use
[the union argument](union_probe.md). We may assume
a separator is available.

Keep the [distinction between written and physical variables](ray.md#4-the-invariant-at-a-cut).
Follow a written successful expression with promised
assignments to its variables. Every implementation must
dominate its promised entries. Keep the original inside
rows and their descendants as ordinary rows of index t.
A shift from before creates a reserved row of its class.
During a descent without loss of a class maintain the
following invariant.

* Every written branching x has two different quiet
  projections before, one in each class. On reserved
  rows of that class projections of x agree with that
  class. On ordinary rows in one set of indices all
  projections of x, where present, are to **one of
  its two before arms**. They agree within the set.
  Constants may vary. We call the class a of that arm
  the direction of x on this set.
* At a branching x with an ordinary projection in a
  set keep a finite nonempty list of labels for that
  set. Each label has a direction a, a domain, and
  an expression `P(l,r)`. On the dark quiet assignments
  this expression selects l on class 1 and r on class 2.
  On rows in its domain at the required indices it
  selects the hole for a or hits at p.

For x require **all** its listed expressions to work
on the indicated domains at **every** index of the
set where x has some current projection. A domain
is a predicate on the physical entries already present.
Every row projecting at x must lie in **all** its
listed domains. At least one listed label has the
direction of x. Other labels can have the opposite
direction. They have no obligation to give the
projection of x.

These requirements apply only to ordinary rows and
the dark before assignments. For example at an index
t some row can miss at x, lie inside a label's domain,
and need the labelled choice because another row of t
projects. Other misses can be outside that domain.
A domain test need never be made by the printed
expression. It concerns the proof of which tests
are sufficient, just as one can choose different
tests at different rows.

Initially there are no branching variables. Reducing
the old rows and extending the remaining ones with new
entries cannot break this invariant. Within an ordinary
index the parent assignments are unchanged. Losing a
projection at some index weakens the condition. New
shifts are reserved.

### A current step

Use the [ordinary descent](short_save.md#at-a-global-step).
At a class loss retain the fresh block if needed.
If no branching slots remain, use just unary parameters
and the usual inside-only siblings. Otherwise use
section 1. If an old branching variable occurs on
the way to g in the parent, its two prescriptions
are opposed, so use class removal at the parent.
Thus as in [the earlier proof](individual.md#paths-and-older-tags)
such a use can be excluded. In particular we have the
[reserved comparison](short_save.md#before-and-reserved-rows).

At each ordinary row i of index t take its actual
siblings and active callback c. If `Y_s(λslots.b)=p`
call it idle. Otherwise read c by [the named probes](short_save.md#the-path-for-one-row).
Beginning at the empty path ν, at each new slot h
evaluate `Y_s(Tν(h z₁ ... zₖ))`. A name zⱼ extends
ν by the slot at j. At p finish **before** h.
A b result would contradict the original success.
A terminal p also finishes the path. Remove repeated
reads by their earlier directions. Denote this list
by ρᵢ. Call the row participating when the list
contains a branching slot.

Take ρₜ longest at t, with separate markers for
absent and entirely idle indices. By the [common
reading and tag argument](individual.md#paths-and-older-tags),
within either set all the paths are prefixes of
one list. In particular all participating rows of
one set have the same first branching probe, including
its initial unaries U and its answer j.

Mark each older written branching variable in the
siblings by its own unary tag. For a set with a
participant let Z be the set of such variables read
on this first probe. Every participating row in
that set projects at **every** x in Z. All older
branching tags needed on any participant's longer
named probes belong to Z by test 2. In brief, one
can put common older projections at their uses and
then change just an extra tag to constant b. This
would lose the longer probe even at p with no
change in the first probe. Equality of the sets Z
on different participating rows follows by using
the altered tag as a second hole on the erasures
if they differed. Put Z empty in a set with no
participants.

If no set has a participant use the global separator
as a choice. If one x occurs in Z in **every** set
with participants, use that x. Use [the direct
implementation](individual.md#3-choosing-the-other-arguments)
with no retained block. On a fresh branching h put
its diagonal outside the choice of its two unary
arm tests. They use an inside answer E to the
ordinary and reserved rows of the parent on the
other arms. A projection can be promised only
when the older choice selects the same arm as the
fresh direction. It has one of the two directions
and inherits the full list of x on that set.
Indeed every participating row projects at x,
and any new projection at h has that same direction
after mapping the before arms. Nonparticipants can
use tests with no branching projection as in
[the direct comparison](common_need.md#2-which-rows-can-need-a-projection).
With a global choice and no participants there is
nothing to inherit.

## 3. A retained block on a specified domain

In the remaining case each older x belongs to Z in
**at most one set**. For a set G collect the union
L_G of the lists of labels of all its x in Z.
An empty Z gives the empty set. Write D_G for the
intersection of the domains in L_G, taking the whole
set of rows for the empty intersection. Every current
participating row in G belongs to D_G. Moreover at
any t of G with a participant, every expression
listed in L_G has its promised answer on **all**
rows of t in D_G. This follows from the invariant
applied to a participating row of t.

Form outer siblings in the written expression.

* Replace each x in Z by the expression of one of
  its labels having the direction of x, routed to
  x's two before arms. This instruction is unambiguous
  between the two sets. Replace other older branching
  variables by the global separator so routed.
* Give older unary variables I and ground variables b.

Write Y⁺ for this outer application and Y for the
application with actual siblings. At every ordinary
row use one of the following paths π for the outer
test. Let Uₜ be the unary prefix of ρₜ up to the
first branching slot. Use ρₜ itself for a unary-only
path and the empty prefix at wholly idle t.

| Row at t in G | π |
| --- | --- |
| t has a participant and the row is in D_G | ρₜ |
| Otherwise | Uₜ |

We have `Y⁺(Bπ(p)) = p`. For the second line this
follows from test 1. For the first line choose a
row witnessing ρₜ. In the named probe every consulted
tag transmits there. All off-path p's can be changed
to b in a named probe. Give these endpoints separate
fresh names. An answer z after setting them to p was
already z since the ground normal answer can only be
a name, p or b. With tags still free it has the very
same leading tag word. Thus all consulted older
branching variables occur in Z. On the row in
question the replacements give exactly their directions
or H. Other changes are off the reading. First keep
these projections, then improve some of them to H.
This gives the first line by the positive order.

Take as outer tests the minimal positives of
`Bπ(p)`. These are especially simple. Write D in
all blank places.

* Pass a strict prefix with the named projections,
  then hit H at the next letter.
* Pass the entire path.

There are **no** off-path projections. The test with
all the projections of the empty path is the all-D
assignment. For each nonidle row i the selected π
extends ρᵢ. In particular a row outside D_G with
a participant elsewhere at its t still has its
own path covered.

### Records

Take a finite base record R of the head and active
position, the two quiet tuples and W words, and
the paths ρₜ with absence and idle markers.
Use a **joint record**

```text
(R, L₁, L₂)
```

where 1,2 here index the sets of ordinary inputs.
Pad by an empty set when needed. Put one retained
block F at the first placement of each joint record.

```text
Y⁺(λF. Y(λh. M with the block h implemented using F,h))
```

M is the active body under its binders. F and h
denote entire blocks. We give the implementation
in section 4. At later uses of this record use
only the inner Y and that same retained F. All the
earlier tests needed in section 3 persist. In fact
for any t now with participants the recorded path
is the same. A current row in D_G was in D_G at
the earlier placement, since these domains use
earlier entries only. A row outside D_G has the
test through Uₜ, sufficient for its own shorter
reading. All current rows of every ordinary input
still have at least this unary test.

For each set G with participants also keep the
first F at the **separate record**

```text
(R, G, L_G) .
```

Write C_G for that block. It can be the F of a
different joint record. The same reasoning proves
that on its own set G, at t with participants,

* on D_G it has the test all the way through ρₜ,
* elsewhere it has at least the test through Uₜ.

On every other t it still has at least the test
through Uₜ, regardless of changes to the **other**
list of labels. More precisely a test through Uₜ
allows an H within Uₜ or projections through it.
It makes no demands after those projections.

## 4. Simultaneous implementation

Use test 3 for W₁,W₂ and the paths in R, omitting
absent and wholly idle t. For each unary v in V
take Aᵥ to be the composition of the corresponding retained
unaries `(C_G)ᵥ` for **all** sets G with participants,
in set order. At all other unaries put Aᵥ equal to I.

Use the following expressions, with separate fresh
names for each slot. E solves the parent inside
rows. At a branch w write a₁,a₂ for its two quiet
arm indices.

```text
unary v      Xᵥ z = hᵥ (Aᵥ (Fᵥ z))
ground       Xᵥ   = hᵥ
branch w     u z = h_w z ... z
             vⱼ z = h_w E ... z ... E           (z at j)
             X_w(z₁,...,zₖ) = u (F_w b₁ ... bₖ)
             bⱼ = vⱼ zⱼ     for j in {a₁,a₂}
             bⱼ = E          otherwise .
```

Only unary names are needed from the fresh h under
the recursive hole. A ground argument goes by a
constant unary on b. Repeated retained unaries do
no harm. A hit in a branching arm outside the two
quiet directions costs no before requirement.

### Ordinary rows

At each nonidle i take the **fresh** minimal positive
tests of the ending callback on its path ρᵢ. Use
`Tρᵢ(p)` if it ends in p, and `Tρᵢ(w b ... b)` if the
last slot w did not give a name. Both lists suffice
by the actual probes. At an idle row take no fresh
tests. For each such fresh test the original active
body on the written variables hits as follows.

First ignore Aᵥ. The retained F passes ρᵢ or stops
by H no later. Follow the path while the fresh
entries pass as well. At a fresh H, including a
required final H at an unextended slot, that hit
comes first. At a fresh off-path projection of a
branching slot, the retained F there is H or the
named projection. This yields H by the displayed
operation, since an alternative arm in a unary
test gives E. A retained H against a fresh
projection also gives H. If both pass at an
extra arm, E supplies H. If the comparison never
stops, the original endpoint is p. Ground entries
need only the fresh hit.

Now include Aᵥ. If a queried component
`(C_G)ᵥ` were the first new miss, then v lies
in V. By test 3 this occurrence of v and its
entire prefix are in V and Uₜ. The retained
unary test of C_G would have had an earlier H
on that very prefix in **this row's order**.
We consulted C_G at that earlier slot too. A
fresh H or the first such retained H would have
ended the reading successfully. Thus there is
no new miss. This uses prefix closure across
both sets of inputs.

Promise just the projections followed before the
first hit, the required hit if any and D elsewhere.
In particular, whenever a branching w is promised
a projection on a row at t of G, the projection is
one of the two quiet directions, and **every entry
of C_G on V before w in ρₜ passed**. This applies
even if a different F was used for the current
joint record. The nominal direction is common in
the set since all its paths are compatible.

### Before and reserved rows

Use the quiet tuples on their before classes. A
slot required to transmit has the same quiet value
at F and every C_G from the same R. Any unary
composition used at that slot therefore transmits.
At the first placement Y⁺ has the same or better
siblings on the dark assignment. Use the original
sufficient before move.

For clarity use [the previous unary comparison](short_save.md#before-and-reserved-rows).
The shifts of class a need just the stops on Wₐ,
with earlier identities, H at the stop and D
elsewhere. At the new outer F on an earlier reserved
row take these stops and the whole word of passes.
Indeed `Y⁺(λslots.Wₐ p)=p` there. Giving every
older branching name D in the parent still leaves
the route to its surviving head, since none occurs
before g. Put p for that head, bound the active
argument above by Wₐ applied to p, raise older
unaries to I in the siblings and allow arbitrary
older branching values there. This proves the
displayed comparison. No label needs to have a
promise on reserved rows.

At the actual inner call on such a row take the
minimal positives of the actual prefix of Wₐ ending
in p or b. At an immediate outer shift take the
stops and whole word of passes at the inner call.
For an immediate inner shift with quiet F take
the stops. Each earlier retained C_G was either
quiet on shifting or has the comparison through
Wₐ. All orders in this comparison are Wₐ itself,
and every v where we consult C_G has its entire
preceding Wₐ prefix in V. This is why test 3
includes W₁,W₂. Any earlier H that could leave
a consulted miss is used. The first H settles the comparison,
or every required letter passes to a p endpoint.
On new shifts there is always a stop. No E is
needed on these readings.

## 5. Why two generations of labels suffice

Work on a set G at the current step. Suppose a
projection is promised at a new w on at least one
row in G. Its direction is a. Pass to w **all** the
labels in L_G. This is legitimate. A row projecting
at w is participating and therefore lies in D_G.
Every index t with such a row has a participant
and so is covered by the expressions in L_G on
their respective domains. If some inherited label
has direction a, nothing else is needed.

Otherwise use the label

```text
(R, G, L_G, w, a) .
```

The meaning of a label is fixed at the **first**
placement of its separate record, even if not
requested until later. Use C_G from that placement.
All t in G with w on ρₜ have the same prefix σ
through w. The label applies on this set of
indices. Its domain is D_G restricted by the
following condition on the old retained assignment.

> On all the letters of V in σ, C_G passes.

All rows currently projecting at w lie in this
domain by section 4. For every indicated t, on
every row of this domain, C_G has the comparison
through ρₜ, because that row was in D_G at first
placement. On that comparison only H can interrupt
the indicated projections. Make the expression
`P(l,r)` as follows.

1. At the saved w in C_G insert l,r on its two
   before arms. Put b on all other arms.
2. Surround this term, in σ order, by the diagonals
   of the preceding saved slots **outside V**.
   A diagonal applies the slot to copies of the
   same expression. For a unary it is the slot
   itself.

Every selected preceding slot projects on **both**
before assignments. A unary preceding w and
outside V must be full, by test 3. All branching
slots have both quiet projections. Thus P selects
the two holes correctly. At an indicated ordinary
row in the domain, the omitted V letters pass.
All preceding saved slots pass or one of their
diagonals hits first. If w is reached it hits
or projects in direction a. This proves the
label's obligation. In particular one must pay
for `Bρₜ(p)` in section 3. A saved projection
off the indicated path could give the **wrong**
hole here.

The notation in this definition involves no
unbounded names in the label itself. At the first
placement the expressions are just terms over
the fixed blocks then retained. Later the meaning
of any earlier label is unchanged. The list passed
to a fresh variable contains the earlier labels
themselves, rather than copies reinterpreted on
a later retained block.

### Counting the generations

A label with empty L_G is of generation one.
A label made with nonempty L_G must have **all**
its predecessors of the other direction. Each
predecessor list includes every earlier label it
inherited. If a predecessor were itself of generation
two or later, that list would contain both directions.
We would have found direction a already. Hence the
only other labels are of generation two and cite
only first-generation labels. Inductively every
list is closed under these citations, including
when inherited by a direct choice. An unused
label need never be made.

There are two finiteness arguments here. The
generation bound limits dependence **within** a
set. Indexing the separate record without the other
list prevents a succession of new names for the
same choice just because the other set has changed
its witnesses. Section 4 establishes the needed
domain test even after such a change. Taking all
ancestral labels without this separate record
would not by itself give the count.

## 6. The bound

Let N be the finite count of base records and m at
least one bounding the number of branching slots
in each callback in the finite library. Take

```text
k = 4 N m
L = k + k 2^k
d = N 2^(2L) + 2 .
```

There are at most k first-generation labels, at
most L labels altogether and at most `N 2^(2L)`
joint records. No separate record needs its own
additional block, since its first F comes from
a first joint placement. There is only one sequence
of full-class steps on a given path. Class losses
require at most two further retained blocks.
Thus d bounds the number of promotions per path.

Use the [bounded promotion calculation](promote.md#6-termination-and-scope).
All implementations in section 4 have bounded
shapes over the globals and retained variables,
allowing the [older unary word places](colours.md#3-a-finite-list-of-operations-for-the-syntax).
The sibling values of Y⁺ and the real siblings of Y
can be supplied separately by [inside synthesis](cuts.md#2-a-finite-obstruction)
on their positive tests at the ordinary and reserved
physical rows and at the dark quiet assignments.
At a dark assignment use all positive tests of the
erased argument. Its [before comparison](sparse.md#1-inside-observations-of-an-erased-argument)
then transfers as well. The actual values of
retained slots give a fixed finite enlargement
of the input list. The expressions for the labels
and the written siblings show existence, including
on the possibly many rows of one domain. None of
their row predicates is an operation of the search
language. For a direct choice involving earlier
unary parameters use the [unary factorization](outer_siblings.md#2-a-projection-with-a-unary-guard).

For the existence induction use first class
count, then depth in original global applications
of the written solution. The one-slot edits at
one head terminate by their finite measure,
and substitute first-order expressions in the
written children. The depth decreases at descent
into an original callback. Between these steps
local heads use proper subterms. When the before
classes split there is no need for another
estimate on the depth of the same witness.

This gives a decision on the covered lists.
On rejection take return bound zero. On success
print an answer, or use fair enumeration after
that decision. Expand, make any pure substitution
and normalize. For h the resulting ground-head
height and K ≥ 1 bounding [tests per child per row](tokens.md#2-a-smaller-kind-of-move)
in the original rule, use `(q+r) K^h` with q,r the
original counts of before and inside requests.
This counts all simultaneous returns for some
solution, without claiming that the diagram
search bounds the depth of every solution.
Use finite maxima over the prepared alternatives.


## 7. A change of direction on a smaller domain

Put `P = o → o → o`. Use L,R for binary projections,
D for a miss at the appropriate type and K for making
a unary constant. Take

```text
w : (P → S → S → o) → o
y : (P → S → o) → P → o
e : P → S → S → P → S → o

w (λx s v. y (λf u.e x s v f u) x) .
```

These globals have orders 4,4,3. The abstraction over
them has order five. Use the following supplies.

```text
      w c                         y c d
A     c L I I                     c d I
B     c D D (K (c R D I))         c D (K (c d I))
T     c D (K (c L I D)) D         c (λl r.d r l) D
T′    c R D D                     c L D

      e x s v f u
A     g (λz.f (s (v (u z))) b)
B     v (u (g (λz.f b z)))
T     s (f b p)
T′    x b (f p b) .
```

The first two results are g I. On B the use of v
returns to w's argument with x at R but s missing.
In the active invocation of y its u in turn gives
the call on x and I. On T the use of s gives the
call with x at L and y reverses that choice. On
T′ the two choices are R,L. Both give p. One
inside answer E is `e R I I q I` for
`q l r = y (λf u.f l r) L`. This q distinguishes
the erasures of T and T′. Use separate sets.

The inside tests hold. For w on T the only possible
named path with a branching slot uses s first,
then x at L. On T′ the only such path uses x
alone. At y both inside u's miss. Empty probes
and the named unary prefix s pass with the siblings
missed, and there is no later probe to check.
Test 3 holds even including the before words.
If an edit removes the only branching slot at
either head no further test applies there.

At w the quiet data are `(L,I,I)` and `(R,D,I)`.
The latter **cannot be enlarged** to `(R,I,I)`.
The callback

```text
λx s v. v (g (λz.x b (s z)))
```

passes that proposed quiet test and still has the
same erasure `v b`. Yet w on B misses on it. This
is the failure of [the earlier before test](individual.md#before-can-every-unary-slot-transmit).

On T the saved tests for w are

```text
       X    S    V
       D    H    D
       H    I    D
       L    I    D .
```

The choice `X(l,r)` works for direction A on the
domain `S = I`. Where the written x projects on T
this test holds. At y, use this X at the **outer**
sibling. T needs the older x to transmit a name
and T′ does not. Outside the domain on T pay for
just the empty path. This suffices even on a miss
of X. Inside the domain the saved test at f can
hit or take R. Thus f now has both a direction-A
label from X and a direction-B label from the new
block on this domain. Substituting X directly
as a direction-B answer could select the wrong
hole.

**No choice on the whole T group.** At the first
saved test of w on T one of the fresh tests is
also `(D,H,D)`. On this row there is no expression
choosing the two prescribed holes at the dark
before assignments and a nonmiss here, even in
the context of both of those blocks. Use the
[relation on triples](first_difference.md#5-a-limit-to-the-choice)
requiring equality of the first two ground
answers if none of the three is b. Interpret the
holes and p by distinct non-b elements. Lift
the relation at arrows.

On the erasures of A,B and on T every column
of each retained and fresh tuple is related.
At x it misses on T, at s on B, and at v on T.
For w on related callbacks, the outer x and s
arguments miss on B and v on T. For y the outer
branching argument misses on B and the unary on
T. The erasure of e on A constantly misses.
These checks work for arbitrary related argument
values, since the all-miss value at any type
suffices at one coordinate. The spare and shared
holes are related. The term induction excludes
the three proposed outputs. This concerns the
row actually included in this proof. It does
not assert a lower bound on other solutions.

## 8. Crossing orders and checks

Consider one restricted unary u and one binary f.
At one input the path reads u and then f. At another
it reads f and then u. Test 3 fails. The second input
can genuinely lose an answer under the proposed
reuse. For example at it use

```text
y c d = c d I
e f u h v = h (v (f (u p) b)) b
y (λf u. y (λh v. e f u h v) L) L .
```

Here f,h have type P and u,v have type S. The two
globals have orders four and three. The result is p.
The first callback reduces to `f (u p) b`. A saved
test is `(H,D)`. At those entries the second callback
has path `h (v p) b`. With joint and fresh tests
`(L,I)` it still hits. Making v consult the earlier
saved unary changes the inner result to b, since
the old f hit **before** its unary was available.
This refutes just this step of the row comparison
if that earlier block is used for the unary check.
The example does not claim such a choice is forced
or that every other comparison fails.

Run `python3 -B domains.py` here. The [checks](domains.py)
include the following.

* Both forms of the four-request example, using the
  typed normalizer, the finite observer and head
  reduction. Also two inside answers, rejection of
  the changed quiet tuple as a sufficient test and
  five open probes.
* The two independent earlier blocks, the joint
  block and the fresh tuple at 1,152 successful
  binary-unary pairs, giving 29,408 comparisons.
  The test of sufficiency at each pair uses all
  24 callback replies.
* All 16,900 pairs of paths and full-letter choices
  with two unaries and two branching slots. Compare
  prefix closure with checking all subsets. There
  are 6,616 failures of this monitor test. Also
  27,505 comparisons with only the earlier unary
  prefix paid and 2,692 checks of label outputs.
* Four typed controls on the crossing, a change
  of joint record with and without the earlier
  unary, 12,470 reserved prefix checks and closure
  of the label lists for one abstract slot and
  one abstract record.

The programs do not implement the unbounded
decision calculation. An unrestricted proof would
still need to cover the changes in the order test,
new dependencies first read on later probes, and
other numbers of inputs.
