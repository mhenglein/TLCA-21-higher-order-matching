# Opposite orders at stops

**Ordinary argument for review.** For the order-five search at
`J = λg.g (λx.x)` with one common erasure before, two readers
that stop may first emit names in **any** two orders at the
same placement. We can also admit cycles of orders involving
a stop and several passes. Two finite tests below suffice
for a computable bound on simultaneous local returns.
[Section 5](#5-a-limit-on-the-comparison) gives a typed
obstruction to simply reversing one pointer comparison
when a stop disagrees with a pass.

## 1. The two tests

Use [the assumptions and notation of the list proof](lists.md#1-statement-and-example).
There is one atom o of order one. The order of an arrow is
`max(1+domain order, range order)`. Use αβη equality and
simultaneous capture-free substitution. The q ≥ 1 before
tests for `g I` have the same erased tuple d. The r inside
tests are for p. J has order four. The unknown has order at
most five and can use its arguments arbitrarily many times.

As there, test only the tables for ordinary intervals. Use
the lists of **first** emissions at one placement x on each
track. Ignore a track which does not reach the placement.
A reader passes at x if the scan could continue there, even
if we later shorten its word or stop at another placement.
Otherwise it stops at x.

1. The lists on readers passing at x must extend to a common
   order. Call this the pass test.
2. If a reader stopping at x emits v before w there, no
   reader passing at x may emit w before v there. Call this
   the mixed test.

An absent name places no constraint. There is **no** test
between two stopping readers. Enumerate joint layouts on at
most nk placements for n tracks and k indices, as in the
list proof. Check the directed graph of the passing orders
for cycles and compare pairs for the mixed test. We do not
compare emissions at distinct placements.

For instance with letters a,b,c, lists ab and bc on passes
and ca on a stop are allowed. There is no single order on
all three. The main case gained is ab and ba on stops,
also allowed with a third reader passing and emitting
just a. In contrast ab on a stop and ba on a pass violate
the mixed test.

## 2. Count splits of the marks as well as losses

Use the [final-position trace](centres.md#3-the-last-positions-and-their-readers).
When assigning sites to the children of a placement,
give each different first-emitted name a **distinct** child
site. Tie together all the readers seeing that name there.
Order the children on each reader according to that reader.
At this stage these are just occurrences in a concrete
history. Do not assume they have one common numerical order.

We again follow the mark on each track that stops during
the interval, retaining only the prefix through its mark.
Write Lₑ for the tracks marked at site e, Sₑ for the readers
of that site after clipping and Fₑ for the remaining readers
in Sₑ. Count a change in either of the following cases.

* A marked track loses a tied reader. Each track can lose
  at most n−1. Its tied readers cannot increase, since an
  unchanged, split or first-emitted position has just one
  parent site. Another occurrence of the same new name
  elsewhere stays separate. In the concrete history we
  need no optional identifications.
* Two marks at one site choose different child sites.
  The partition of the marked tracks by site can only
  refine, for the same parent reason. It can split
  strictly at most `max(0,n−1)` times.

For example take ab on one stop and ba on another, with
marks b and a respectively. There are still two readers
of each mark. The two marks are now at different sites.
Counting losses alone misses this change.

This gives at most

```text
n(n−1) + max(0,n−1)
```

changes per ordinary interval. Split the history into
stable parts separated by these actions. In every stable
part, whenever the site e of a mark is consumed, all
its marks choose one common successor w, and every
reader in Sₑ first sees w there. Members of Fₑ pass at
that site. A stop in the clipped history must be at a
consumed mark. Otherwise the traced final position would
have been lost. An unmarked track never stops.

## 3. Record one list per reader

Here are the modifications to [the diagram construction](lists.md#2-the-geometric-part-of-the-proof).
We give them in detail because a single order on block
lines would lose some of these histories.

**Away from a consumed mark.** Every reader retained at
such a placement passes there. Its emissions therefore
admit the old common subdivision. This also covers the
ordinary passing closure, which retains just one output
point per inference. Splitting copies itself always has
one common order.

**At a stable consumption of e.** Clip the lists of Lₑ
through w. On Fₑ keep the lists in full. Let B be the
union of the names strictly before w on these lists.
If v belongs to B then v cannot come after w on any
of these lists. Indeed a later retained reading would
be on Fₑ, hence on a pass. Apply the pass test if the
earlier reading was on a pass, and the mixed test if
it was on a stop. This argument compares only readings
at this tied placement. It says nothing about v read
at another placement.

Make a record with one block line for each v in B and
one final line for w. The support T of each line is
the readers with that emission here. The w line has
support Sₑ. Give the lines fixed numbers in any
canonical naming order with w last. Store **the order
of their numbers separately on each reader** as part
of the finite record colour. Each reader sees exactly
its own blocks in this record through w. Use the
original right line Rₑ for emissions after w on Fₑ.
No name represented by one of the block lines needs
such a right-hand position at this same placement.

For each block keep the original limits and production
shadow test of [section 3 of the list proof](lists.md#3-how-to-record-one-append).
Extra first readings come at different placements.
On hiding the trigger, its occurrence disappears on
Lₑ. On Fₑ it moves to the front of Rₑ. The pass test
gives one order on **all** the emissions there on Fₑ,
including those before w. Thus when projecting a whole
region to Rₑ, the successive nested subdivisions on
Fₑ are consistent. The readers that might disagree
with them have lost the region. When projecting just
the mark to Rₑ the same fact applies to the suffix.
Earlier retained lines keep their per-reader order.

For soundness prepare the shadows and the activation
as in [the simultaneous construction](lists.md#why-the-conditional-rule-is-sound).
Reserve the requested old and shadow positions first,
choosing the activation later on every old line.
The new lines at the trigger occur in exactly the
stored orders, each before Rₑ on its Fₑ readers and
after the old retained blocks there. Split one new
name into as many copies as needed in a common order
**within its own line**. Distinct lines have no
shared number constraint. Identify each copy with
its reserved shadow. The new reading wins on T,
and the shadow gives the prescribed outside readings.
The same minimum argument permits an earlier requested
line under a limit when its shadow exists. Nothing
requires changing the relative order of two new
lines on any reader.

For coverage use [the projection induction](lists.md#4-covering-a-concrete-stable-part).
In a retained region the earlier siblings occupy
their own lines in the stated orders. Later siblings
on Fₑ use Rₑ. In a suppressed region only the Fₑ
readings remain, with the common subdivisions just
proved. To justify this for the entire region,
observe that throughout the stable part any other
mark on an Fₑ track descends from a different initial
site. Thus at every placement within the e region
the Fₑ readers reaching it pass. At a noncentral
site even the retained Lₑ readers pass. Orders on
suppressed regions can therefore be chosen by
subdivision at each step of their construction.
The projections do not require that numbers on
different block lines agree.

With all consumed marks hidden, each new name has
the passing point given by that selection, if
nonempty. Showing e alone gives the production
comparison. For a name v of its record, all readers
of v at this placement are represented on its line,
as proved above. Hiding e again gives exactly the
production shadow. Restore the requested readings
by the [minimum for one name](lists.md#restore-one-name-across-all-blocks).
The sets T for that same name at different sites
are disjoint. The component comparisons only ask
which occurrence supplied the reading on each track
and whether the auxiliary one is later or absent.
Permuting the other block lines within the record
changes none of them. This proves the induction.

**At a change.** For an operation use [the bounded
change construction](lists.md#5-handling-a-change-of-readers)
even if there was only a split of marks. Use every
first emission at the designated number after the
chosen clips. Give each name its own new fixed line
there on its actual subset T, in the actual order
on each reader. These orders can be arbitrary. When
hiding the number the only readers to keep it are
the continuing ones. Their emissions have a common
subdivision by the pass test. This gives the points
in the all-hidden selection. Each activation showing
just one site produces its lines in the chosen orders
simultaneously. Splitting within a line and restoring
outside readings works as for a stable consumption.
Every designated successor has its own exact reader
set, including on a mark split without a loss. For
an ordinary split of copies, prefix cuts alone suffice.

## 4. Effectivity and bound

A slot still has increasing **record order** on every
track that reads it. Testing which of two lines within
a record comes first uses the track and its finite
record colour. The final w line on Sₑ is still last.
Cutting a record still makes all its boundedly many
lines fixed. For a variable limit require the same
segment and block number, on a record no later than
the limit, and check membership on the track. At
the same record this is the same line. At an earlier
record it really is earlier on the track. This is
all that the [positive tests](lists.md#8-all-predicates-used-are-positive)
and [pointer comparison](pointers.md) require.
The new colour and bounded count of changes are
finite. Their use adds no equality test on the
target of a pointer.

It follows by the [composition and printing argument](lists.md#9-matching-and-the-return-bound)
that this prepared problem has a computable sufficient
bound on simultaneous local returns. On failure use
zero. On success print a witness of ground head depth
D and use `(q+r) M^D` for M ≥ 1 bounding the tests a
row sends to any one child. Finding D after the
existence decision is effective. There is no advance
depth assumption. For applications use the same
finite starts and reductions, testing all resulting
ordinary tables, and the same closing checks as in
that argument.

## 5. A limit on the comparison

Here is why switching to reversed record order on some
tracks needs a new argument. These are typed **histories**.
They do not force every solution to follow those histories.

Put `S = o → o`, `C = S → S → o`, `Y = S → S → S → C → o`.
Write `K d′ = λx.d′` for x fresh. Use two parameters
y₁ and y of type Y with these readings for `y a f w c`.

```text
d      c I (λx.f (a (w x)))
t      c I (K (f (a (w b))))
r      c I (λx.w (a (f x)))
s      c f (λx.w (a x))
```

For y₁ give s the r reading. The order of C is three
and that of Y is four. Instantiate another parameter
`e : S → o` by `λa.g a` before and `λa.a z` inside.
Here z is the open suffix used for reading. It can
be b on closed rows. With constant b for erasure of
g, e is constant b at d.

Take N ≥ 1 calls from the inside out, using y₁ first
and y for the rest. For each i > 1 choose a parent
`1 ≤ pᵢ < i`. Give the term parameters Aᵢ,Fᵢ of type S
and a final W of type S. Its innermost body is `e v₁`.
Wrap it successively in

```text
yᵢ A′ᵢ Fᵢ vᵢ₊₁ (λuᵢ vᵢ. [previous body])
```

where yᵢ is y for i > 1 and vₙ₊₁ means W with n = N.
A′ⱼ composes Aⱼ and then the uᵢ for which pᵢ = j,
in increasing i from outside in. Each such i is
greater than j, so its binder encloses the whole
application at j. All variables are distinct.
Abstract over y₁,y,e and all A,F,W parameters.
The result has order exactly five.

The open words read as follows.

* On t we get `F₁ A₁ F₂ A₂ ... Fₙ Aₙ W b`.
* On r we get `W Aₙ Fₙ ... A₂ F₂ A₁ F₁ z`.
* On s we get W and then Aₙ through A₁ in decreasing
  order. Directly after each Aⱼ come all Fᵢ with
  pᵢ = j in increasing i. Finish with `F₁ z`.

Indeed at the innermost call these are the three
readings of v₁. Each further wrapper replaces the
current vᵢ by its indicated list at slot 2 and each
use of uᵢ at slot 1 by I on t,r and Fᵢ on s. The
tail b on t is reset. This proves the formulas by
induction, also if the unused later slots are left
open at intermediate stages. Before, taking the
A,F,W to be I gives `g I`. Inside, making A,F all I
and W equal to `K p` gives p on all three rows.

For example take N = 3 and parents 1,2. On t and s
the results are

```text
t    F₁ A₁ F₂ A₂ F₃ A₃ W b
s    W A₃ A₂ F₃ A₁ F₂ F₁ z .
```

At the mark, t emits f,a,w and stops. The continuing
readers emit w,a,f and w,a, respectively, after the
first call. They satisfy the pass test. The order
of a and w violates the mixed test.

### The wrong direction for a pointer

Consider a proposed extension recording also the
right siblings in the successive records of a centre.
On s their order is reversed. Call i makes Fᵢ at
the mark on t but, for i > 1, in the old A block
of record pᵢ on s. Record that actual line as its
limit. These choices arise by splitting Aⱼ to
place the later slot 1 just after its retained
copy and before F₁ if j = 1. A later chronological
record for a limit now means an **earlier** line
on s.

Try to preserve the same earlier-line rule by reversing
the inequality for this field. With increasing
embedding h on the chronological record positions,
the comparison would require

```text
p′_{h(i)} ≤ h(pᵢ).
```

Indeed the line h(pᵢ) requested by the smaller
history must occur no later on s than the available
limit p′ at h(i). Take the histories with pᵢ = i−1
for all i > 1. Mark the first and last records.
The inequality implies `h(i)−1 ≤ h(i−1)`, so h
must preserve every adjacency. With both ends
marked it preserves length. Lengths 2,3,... form
an infinite antichain. Even the first record can
be distinguished by its letter alone.

This refutes well-quasi-ordering for that extension
on actual marked histories. It does **not** preclude
choosing different histories, changing which positions
are kept, or finding a computable bound. In particular
the occurrences of the different A and F are used
to read open words, with no assertion that the closed
examples require these lengths.

## 6. Checks

Run [turns.py](turns.py) with `python3 -B`. For a positive
example replace r,s by u,v, using the following readings
in both tables.

```text
u     c I (K (a (f (w b))))
v     c I w
```

The two stops t,u now put f and a in opposite orders
before w. The only passing list at 2 in these rows is w
on v. The tests pass also with any of the side arguments
specialized to unary constants, since a stop can only
come sooner and the passing list still contains at most
w. With the same terms the u word has the pairs Aᵢ Fᵢ
in increasing i, then W b. The v word is W z.

The program checks 8,124 small marked layouts on three
tracks, including 342 stable ones with disagreement. It
finds 12 ordered mixed cycles on three names in a separate
test. It checks 60 typed probes, 154 order-five terms,
474 open readings, 164 closed rows by two evaluators
and 41 packed equations at J. For lengths through twelve
it checks 2,046 end-preserving injections for the reversed
comparison. The code tests local implications and examples.
It does not implement the full basis calculation. This
argument has no Lean verification or independent review.

The next question is whether *another* choice of the
earlier readings can always avoid the reversed pointer
on a successful history. Conflicting pass orders and
different before erasures are separate open cases here.
