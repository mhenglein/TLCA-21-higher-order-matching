# Separating readers by copying a letter

**Ordinary proof for review.** At the order-four target
`J = λg.g (λx.x)` with unknowns through order five, the
[previous comparison](turns.md#5-a-limit-on-the-comparison)
can fail when a stop and a pass see a pair in opposite
orders. Here is a way to remove that obstruction on a
class of inputs. It handles the entire displayed family
of histories with reversed limits, and a second family
with repeated calls to a continuation within a single
supply. It does not settle every mixed order.

The idea is to change **where** a name comes from
without changing the words. Suppose a stop sees aw
and a pass sees wa. Both still follow w at the same
site. Give a the word aw and leave w alone. The words
become aww and waw. Keeping first occurrences returns
aw and wa. Now the reading of w on the first track
comes from a and that on the second comes from w.
These are distinct sites. This is an allowed change
of one shared filling. It requires checking the
**other readers of a** too.

## 1. The finite test

Use [the prepared list of the previous proof](turns.md#1-the-two-tests),
with one atom of order one and arrow order
`max(1+domain order, range order)`. Use long forms,
αβη equality and capture-free simultaneous substitution.
There are q ≥ 1 before requests for `g I` with the same
tuple d after erasing g to `λu.b`, and r inside requests
for a fresh ground p. Use the spare b and the auxiliary
h with the [same implementation conditions](source.md#1-setting-and-route).
Allow repeated uses of the unknown and its arguments.

Apply the following test to each ordinary interval on
n tracks after any justified reductions. Keep the pass
test. We **replace** the mixed test of the previous proof.
Only the noninitial new names are in question. A step
with k indices uses at most nk placements. Each is
one old copy, with a single index used at all readings
of that copy. A layout chooses their orders and supports,
and partitions the readers of each placement into its
tied sites. A site denotes one number on one line.
Different sites of one placement can lie in different
parts of the diagram. A test at one site does not compare
lists at different sites.

Run these finite checks.

1. On the readers passing at each site require one common
   order extending their lists of first emissions. It
   suffices as before to check this per index over all
   possible passing lists.
2. At a choice of sites called consumed centres, mark
   some nonempty subset Lₑ of the readers Sₑ of each
   site e. Mark a track this way at most once. The site
   must be its last placement. Require that every stop
   is on a marked track at its marked site. On each
   marked track choose a first emission there as successor
   and clip its list immediately after that emission.
   Keep the other lists. Check **all** choices of this
   form. These are finite clipped layouts. The tracks
   marked in this test correspond only to marks that
   move in the operation. A track whose mark stays on
   an old surviving name just passes in the layout.
3. If at some centre different marked readers choose
   different successors or a chosen successor fails
   to be read at e by every reader in Sₑ, there is
   already a change. Use the original bounded change
   construction. Otherwise call the common successor
   wₑ. Put in Bₑ all the names occurring strictly
   before it in a clipped list at e, taking the union.
   Put in Dₑ those occurring strictly after it at e,
   again taking the union. If `Bₑ ∩ Dₑ` is empty for
   every e, use the stable construction. The order on
   the blocks within a record may differ by reader.
4. In all remaining cases require a successful copying
   test below. This will count as a change.

The letters in step 3 must occur **at that site**.
A reading at another placement on the same track,
even of the same index, does not put a letter into
these sets. Distinct first emissions at e have
distinct child sites. Keep the children of the same
name tied for the readers seeing it at that site.

### Copying test

Let V consist of the noninitial new names in the
clipped layout. Choose one reduced word σ(v) on V
for each v in V, possibly empty. Use the same word
on all tracks. Replace the occurrences in the clipped
output lists and take **first** occurrences over the
whole track, not separately at each site. Record the
origin of each retained occurrence. It is the pair
of its old site e and the letter v whose word printed
it. Within a single v word a given letter occurs at
most once.

Require the original lists on each track, with each
letter at the original **placement**. On a marked
track take just the prefix through the requested
successor, ignoring later letters. Use endpoint b
there. The prefix condition is important even when
the original stop ended at b. No unselected old
pieces are edited. Equivalently, keep a different
formal separator between successive placement lists
on each track and require the same separators in
the same order. This covers all possible old
intervals, even with shared names. Do not move
the successor off its original site e.

Group the marked tracks by the new origin of
their successor **and its name**. For a particular
marked track, its new tied readers are precisely
the tracks first printing that name from the same
origin in the retained lists. Require a strict
loss of tied readers on at least one marked track
or a strict split of an old marked group. No
reader set may increase by inclusion and no old
marked groups may merge. In fact those last two
conditions follow from the placement requirement
and the site convention. A reading at the same
placement on a different old site does not acquire
a tie with this one.

There are only finitely many partitions, bounded
comparisons and words on V. Trying all reduced
words is enough for this test. In a repeated
σ(v) letter only the first copy could contribute.
No search through solutions or implementations
is needed in the test.

## 2. Why an extra change is legitimate

We prove the computable-bound assertion with the
modified test. Use the [trace and count](turns.md#2-count-splits-of-the-marks-as-well-as-losses).
Take an actual successful history without optional
identifications, and trace its final positions
backwards on the tracks that stop. Keep their
prefixes through the traced marks. The other
tracks keep their full words. Use a common first
reserve throughout. In the following argument the
marks are **occurrences in these words**. We
choose numerical sites for them as we go forwards.

When a step has no conflict in part 3, the proof
of [the stable append](turns.md#3-record-one-list-per-reader)
only needed the mixed test to show that a name
strictly before wₑ on one reader at e is not
strictly after it on another. The disjointness
test gives exactly this. Suppressing a whole
region on the continuing readers still uses the
pass test. At a change with ordinary losses or
splits use the same bounded comparison, allowing
any orders on the stopping lists.

Suppose instead that part 4 applies. Use **the
same bounded comparison as for a change**, even
though there is no loss or split yet. We recall
what that comparison supplies to check the use
of different copies.

* Separate the chosen numbers, use upper copies
  to hide the consumed sites on continuing
  readers, and omit them on the ending marked
  tracks. Use the passing closure on this base.
  The hidden selection passes. Its surviving
  lists have a common subdivision at each tied
  site by the pass test.
* For each consumed e activate a separate
  selection showing just e. Insert one fixed
  block line for every name first emitted there
  on a retained reader. Use its actual order on
  each reader, including at a stop. The outside
  readings of its block point are supplied by
  copies from the hidden selection. The
  [change proof](lists.md#5-handling-a-change-of-readers)
  gives the simultaneous promise. In particular
  it makes no use of a loss of readers to justify
  any of the activations. The loss was used only
  for the count.
* Recover the actual clipped points by minima as
  there. On each reader an occurrence comes from
  its own site and block, or from the corresponding
  ordinary position if outside the designated sites.
  Copies can be made in a single order on **all**
  readers of each recovered name. Different generating
  sites remain distinct, including if the operation
  emitted the same name at both.

Now split each v into the copies for σ(v), using
arbitrarily small disjoint subintervals in order.
Identify the copies printing each one new letter.
This takes the first of their positions on every
reader. These are precisely the allowed minima in
the diagram. All the new points are available
together. Indeed the constituent copies used for
different letters are disjoint, even on the
different readers of an old point. The change
to one filling is just simultaneous composition
of unary terms, all identity on d. No test on
future fillings is implicit here.

If the copying test ignores letters after the
requested successor on a marked track, make an
actual prefix cut there. Take the boundary just
after its position and before the next unwanted
one, retaining endpoint b. There are no unselected
old pieces beyond this mark in the required
prefix. As in [the calculus of cuts](lists.md#finite-changes-of-lists),
the whole operation including the extra cuts uses
boundedly many selected coordinates. Any record
touched by a new cut is made fixed. On other
tracks the old intervals stay in place. Hidden
coordinates of cut points are restored by the
usual dense-order extension. One can equally
check the copied comparison in the output diagram
after closing under minima, then impose these
cuts.

The result represents **the same** clipped words,
endpoints and marks. Only the tie pattern may
have changed. Thus no choice of later syntax,
including a split or a duplicate use, needs to
change. Choose the sites for subsequent steps
using these new ones. A mark that did not move
has not changed its site or acquired any reader.
For a moving mark the copying test required its
new origin at its own old site. This is why the
trace can be fixed backwards before the new
choices are made forwards.

There are still at most `n(n−1)+max(0,n−1)` changes.
At most n−1 of the charges need be for splitting
groups, since the marked partition only refines.
The other charges are strict reader losses. In
particular a conflict can recur unboundedly at a
**physical placement** while the readers now see
it at different sites. It costs nothing to keep
those sites separate in a stable part.

Use the [finite calculation with earlier limits](lists.md#8-all-predicates-used-are-positive).
All comparisons added at a change are among finite
selections. They need only orders, coincidences of
chosen coordinates and the old positive point
predicates. A successor in a record still uses
the final block. No reversed inequality is added.
Soundness follows by the same simultaneous
constructions, including for any extra changes
allowed up to the stated budget. For completeness
the preceding assignment of sites to a successful
history uses only changes within budget. Apply the
[decision and printing proof](lists.md#9-matching-and-the-return-bound).
On failure use zero. On success print one long
answer, expand the auxiliary operations and use
`(q+r) M^D` for ground head depth D and the maximum
number M ≥ 1 of tests sent from one row to one child.
This bounds simultaneous local returns in a
successful derivation of the original rules. Use
the same closing and pure inhabitation tests.

## 3. The family with reversed limits

First take [the histories with parents pᵢ](turns.md#5-a-limit-on-the-comparison).
At every call t sees f,a,w at slot 2 and stops.
Each of r,s sees w,a at that slot, possibly followed
by f, and passes. At slot 1 a reader can see just f
or nothing. The pair a,w always comes together in
the indicated orders at slot 2, before any clipping.

Follow the last w on t. Apply `σ(a) = aw` at the
first call and keep all other names unchanged.
On t the new w is just after a. On the other two
tracks w comes from the old w occurrence. Thus t
loses both these readers at its marked site.
The numerical change at the first call suffices
for the whole sequence. On t, r and s the words
are the same after reduction, so each slot 1 can
still be put at its chosen earlier A. After the
separation no later replacement of that w line
requires a reversed order **on a reader tied to
the mark on t**. The other two occurrences are
at a different site. This applies to every parent
choice, including adjacent parents at every length.
It does not change the antichain statement, which
was about the original record comparison.

## 4. A family with repeated calls and arbitrary many tracks

For a second application take `S = o → o`,
`C = S → S → o`, `Y = S → S → S → C → o`,
`K z = λx.z` with x fresh, and `Z = K b`.
Allow any number of parameters of type Y.
The following are the readings of `y a f w c`.
For each parameter on each inside row choose a
reading independently. In t the h′ can be b or p.
In the dark table it is b.

```text
d    c I (λx.f (a (w x)))
t    c (λx.c I (K (f (a (w h′))))) Z
s    c Z (λx.c f (λz.w (a z)))
l    c I Z
```

Allow other globals through order three and globals
through order four constantly b on d. Before the
source, on the path into c retain the three side
arguments as separate fresh gaps if they all give
I on d. This is [the reduction for several side
arguments](shadows.md#8-input-family-and-return-bound).
Slot 2 uses all three on d. If any is a unary
constant there, slot 2 is replaced by `K h` and
the callback need only bind slot 1. Its probes
then produce no new names on t,s,l. In detail
with that slot ignored the only nonempty probe
uses the first argument of c on z, giving z,b,z
respectively. A continuation into a side
argument has no new unary slot. Use the same
finite enumeration for a possible source, with
no restriction on its later calls or on direct
uses of the parameters elsewhere.

With the three gaps free the dark probes are

| Row | empty | 1 | 2 | 12 | 21 |
|---|---|---|---|---|---|
| d | z | z | f a w z | f a w z | f a w z |
| t | z | z | b | f a w b | b |
| s | z | b | w a z | b | w a f z |
| l | z | z | b | b | b |

For example 12 on t takes the first argument
applied to the result of the second. The outer
argument ignores that result and calls c again
on I and the constant at f a w b. On s the
second argument similarly calls c again. This
gives w a z at 2 and w a f z at 21.

**Test for every layout.** The pass test holds.
At any 1 the only possible new letter is f.
At any 2 the only nonempty passing list is wa.
A stop with no first emissions cannot be a
consumed mark in the clipped history. At a site
where part 3 is stable, the only way to have
overlap of Bₑ and Dₑ is for t and s to read
faw and wa with chosen successor w. Indeed a
choice of f would not be read by s there. For
a choice of a, f occurs on its left only on t,
and s has no f at this placement. On t the
list is clipped at a. Tracks of kind l do not
emit any letters.

For every such simultaneous conflict choose

```text
σ(a) = aw,     σ(w) = w,     σ(f) = f .
```

Every t retains a prefix of faw and every s
retains wa, a prefix of wa or no such list.
On t clipped at a, ignore the extra w after the
mark. In all other cases the first readings already
give the required display. A possible f at a
different placement on s is untouched. At every
conflicting site a marked stopping t sees w from
the a copy. A continuing s there sees w from w.
Thus the stopping mark strictly loses a reader.
The argument also applies when there are other
sites for the same placement or other placements
with the very same index. In particular the test
succeeds for arbitrarily many readers of each kind.
This proves the bound of section 2 for this family.

## 5. One higher call really is needed in an example

We give explicit closed tests, and check two simpler
ways of avoiding the issue. In section 4 take one y
with `h′ = p` on t and add `e : C` as follows.

```text
      e k m
q     g (λx.k (m x))
t     k (m b)
s     m (k p)
l     k p
```

Use the d reading of y before. The orders of S,C,Y
are 2,3,4 and the unknown binding y,e has order five.
The target remains J of order four. There is a solution
`λy e.y I I I e`. On t the renewed application inside
the first argument gives p. The s row reads the second
argument first. Its renewed application returns p.
The l and before rows follow directly. Inside rows
are under `g (λp. ...)` and all rows can be packed
[at J](../../../research/fixed_target/child.md#many-tests-one-equation).

### No solution starting with the source

Use the [ground relation excluding three hits](joint.md#3-a-relation-excluding-every-first-order-split)
on the inside evaluations of (d,t,s) and separately
of (d,t,l). At each arrow require preservation on
related triples of denotable arguments. All terms
preserve these relations on related environments,
by substitution. At unary type the related triples
have a Z in some position or are all I. A triple
with a Z always preserves the relation. If there is
no Z but a constant hit, use b for its argument
and p elsewhere to violate the relation.

The e triples preserve it since the d entry is
constantly b. For y with (d,t,s) the triples
passed to related callbacks have Z on s at
slot 1 and Z on t at slot 2. Both triples are
therefore related, with arbitrary side arguments.
For (d,t,l), suppose all three y applications hit.
The t callback cₜ must also hit on `I,K p`.
Indeed its reduced word on the slots can be
empty, start with 2, or be 1 or 12. A start
with 2 would give b on the actual call. For 1
alone the renewed call gives just the endpoint,
so this endpoint must be p. For 12 the second
slot on the proposed test is a hit. The empty
case needs endpoint p too. Consequently the
callbacks on (d,t,l) would all hit on the two
argument triples

```text
(I, I, I),        (λx.f_d (a_d (w_d x)), K p, Z),
```

which are both related. This contradiction proves
the y assertion. The symbols b,h are related too.

Consider arbitrary unary expressions giving I on d.
On t and s together, or t and l together, if both
entries avoid Z they must both be I. If e starts
the body, its two arguments k,m must both be I
at d, since at q the composition on a fresh x
returns exactly x. The l and t tests require k
to avoid Z at l and t. Hence k is I on t. The t
test now needs m to be a constant hit there, but
s needs m to avoid Z. This is impossible.

In a long closed body over y,e only y can precede
the first e on a successful before path. A spare
cannot supply g. Additional parameters supplied
as I throughout can be erased by substitution.
Even arbitrary first-order operations on the path
before e do not help. A query selecting a hole
at d and meeting all the inside rows with no
miss must select that same hole on t,s,l, by
the two triple relations. Give the d hole the
argument triple (p,b,p) and other holes (b,p,p)
to exclude a different choice or hit on t, and
interchange the inside roles to exclude the
other difference. A successful path cannot first
finish at a query giving a miss on d when e is
the designated later source. Thus the example
also rules out the [source-first representation](joint.md#1-exact-question)
with a preceding sequence of hole-selecting
queries. This is a necessity of a call before
the source. It gives no growing lower bound for
the lengths below.

### No direct word replacement of this operation

In the [direct substitution test](insertion.md#remove-a-dark-step-by-a-direct-substitution)
suppose `L₀,L₁,L₂` are words of gap names and unary
implementations, each implementation identity at d.
Fix just these inside assignments, where H is `K p`.

```text
          t  s  l
f         H  Z  Z
a,w       I  I  I
```

Every letter now respects both restrictions on
pairs above, as does any word by composition.
At the empty probe with endpoint p the prefix
L₀ must avoid Z everywhere. Hence it gives I
everywhere. The 1 probe on p requires L₁ to
avoid Z on t and l, hence it is I on t. The
12 probe on b at t now requires L₂ to give
H there. The 2 probe on p at s requires L₂
to avoid Z on s. This contradicts the first
pair restriction. We have used just positive
requirements of that test. Arbitrary term
implementations of the unary letters are included.

The failed direct comparison does not rule out
other reductions that use more information about
where the indices are placed.

## 6. Longer witnesses and checks

Write n ≥ 1 for the number of calls in this
example. For `1 ≤ i ≤ n` choose `0 ≤ pᵢ < i`.
Use open unary parameters A₀,F₁,A₁,...,Fₙ,Aₙ,W.
Define A′ⱼ to be Aⱼ followed in composition by
all uᵢ with pᵢ = j in increasing i. Use vₙ₊₁ = W.
Start with `e A′₀ v₁`, and for i from 1 through n
wrap the preceding body in

```text
y A′ᵢ Fᵢ vᵢ₊₁ (λuᵢ vᵢ. [preceding body]) .
```

Every uᵢ in A′ⱼ has its binder outside by i > j.
For the copying variant at any chosen i ≥ 1
put vᵢ₊₁ after the whole A′ᵢ as an additional
factor. It remains in the w argument as well.
All these expressions are capture-free. Abstract
over y,e and the open parameters. The new unary
parameters do not change the order.

For open readings use b in y on t, and an open
endpoint z for e on each inside row. On t we get

```text
A₀ F₁ A₁ ... Fₙ Aₙ W b .
```

On s we get W then Aₙ through A₀ in decreasing
order, each Aⱼ immediately followed by the Fᵢ
with pᵢ = j in increasing i, then z. On l we
get A₀ z. Indeed at each wrapper on t the old
uᵢ comes before vᵢ, so the 12 probe gives the
new list and stop at vᵢ. On s the positions are
reversed, giving wa at vᵢ and f at uᵢ. On l
the mark is absent and the only possible slot
is 1. This proves the formulas inductively by the
[exact scan with re-entry](insertion.md#correctness-with-re-entry).
The extra copy of vᵢ₊₁ keeps the first occurrences
in that order. With actual y and e and every
open parameter I, the four closed tests pass
for all n. The same two slots are used in the
same orders as in the open calculation. The last
t stop supplies p, while s,l have endpoint p.
The before test transmits I at every slot.

Run [copies.py](copies.py) with `python3 -B`.
It checks 40 open probes, including the live
versions, and 458 terms with the parent choices
through length five, in 1,374 open readings.
For short cases and the adjacent chains it checks
128 closed rows with two evaluators and 32 packed
equations at J. It checks 19,649 stable four-track
layouts with two possible sites of a 2 placement,
including 4,256 with conflicts. There are 4,352
conflicting sites and 720 cases of an extra
prefix clip counted by track. The relation and
direct comparison checks include 19,386 callback
implications with finite denotable arguments,
196 pairs of unary vectors and 2,744 triples
of words evaluated on the selected assignments.

**A limit of the edit.** Suppose t and s see aw
and wa at a site, ending on t at w, while a third
reader sees only a at another site and must keep
its full word. Printing w from a is then impossible.
Both t and s must still get w from w. The program
checks this and two positive controls by enumerating
the bounded substitutions. This is an obstruction
to the copying test, with no assertion about all
constructions on such a tuple.

The proof is ordinary mathematics pending review.
The program tests examples and implications only.
The next question is how to handle other readings
of a that prevent the copy. Incompatible passing
lists and several before erasures are also outside
this result.
