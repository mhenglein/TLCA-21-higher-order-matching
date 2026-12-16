# A return bound for one common erasure before

**Ordinary proof for review.** Let `J = λg.g (λx.x)`. Consider
a prepared list of q ≥ 1 tests before for `g I` and r inside
tests for a fresh ground pin p. The unknown has order at most
five. Assume the q tuples of supplies become the same tuple d
on replacing g by `λu.b` and taking long normal forms. There
is a computable sufficient bound on simultaneous local returns.
In particular this allows **one before test against arbitrarily
many inside inputs**, with no condition on the operations.
It also allows both repeated stops and arbitrary disagreements
in the orders of passing readers at one placement.

The common erasure is a hypothesis on the before requests.
Different erasures in a general prepared list remain an open
step here. This result does not give a decision at every fixed
target of order four. It is a mathematical draft, without a
Lean check or independent review.

### Idea

Follow the ancestors of the last position on each track
which stops. Between changes of their readers there are
only a bounded number of marked sites, although each site
can be used arbitrarily often. To understand one of them,
hide the other marks. To reconstruct a joint call, hide
all the marks it uses and run the resulting passing step.
Its first readings are the other half of what we need.

A call at an isolated mark can introduce a name in the
right place on one track but in the wrong place on another.
We keep this name in reserve. At the time of use combine
it with the output of the hidden call. A prefix comparison
ensures that every unwanted reading loses. The [proof
of the prefix rule and the two-list construction](offers.md)
shows how to do this for a whole path of calls in a finite
calculation. Importantly, separate calculations do not
have to build the same tree of intermediate positions.

## 1. Setting and reductions used

The input atom o has order one and the order of an arrow is
`max(1+domain order, range order)`. Write `S₀ = o → o`,
`I = λx:o.x` and `g : S₀ → o`. Thus J has order four.
Use αβη equality, long forms and simultaneous capture-free
substitution. A solution can use each of its parameters
arbitrarily often. It cannot write g or p. Use b as the
ground spare. For arbitrary open substitutions the
[closing argument](rows.md#1-terms-and-levels) removes extra
atoms and free names. For pure substitutions check ground
inhabitation under the leading parameters and replace b
at the end.

We use the following earlier reductions with their stated
hypotheses.

1. Use [the finite last-call list](source.md) and
   [the exact reverse operations](insertion.md#2-a-finite-set-of-operations).
   First check the inside requests by themselves. They
   implement the auxiliary h which gives b at d and p
   inside. This and the finite query and unary libraries
   use the [projection-target calculation](../../../research/observations.md#projection-targets-at-every-order)
   based on Padovani's cellularization. At the common d
   an ordinary preceding part has the open form
   `C I ... I` on giving its fresh unary gaps I. The
   finite operation enumeration and its size bound use
   this transmission property. We make no corresponding
   assertion for distinct d's.
2. A state has one word per currently tracked inside
   input, with endpoint b or p. Its letters are unary
   names carrying one future filling across all readers.
   Keep only the first occurrence on a track. We may
   split a name into adjacent copies in common order,
   delete by I or take minima by using one filling.
   A prefix ending at b is a weakening. Monotonicity
   gives a real solution from success on weakened data.
3. A table with k indices consumes at most nk selected
   copies on n tracks. Use the [probes for the whole
   prefix](insertion.md#3-read-an-operation-by-a-finite-table),
   including re-entry. Each track copies unselected
   names. The first use of an index extends its list
   of indices, and the table can emit fresh names and
   continue or stop. Retain only first emissions and
   discard a suffix on stopping. There is also an
   initial probe. A step may have several placements
   carrying the same index.
4. Use at most r [live steps](insertion.md#mark-at-most-r-steps).
   In a dark step put p equal to b in that operation
   alone. Use [at most r special steps per dark
   sequence](dense.md#prepare-the-empty-probes).
   This leaves ordinary intervals on fixed tracks
   n ≤ r in which the empty probes pass and emit
   one common initial word. Use a common front
   reserve for it, with these letters already seen.
   A noninitial stop gives b. The live and special
   steps themselves can have arbitrary tables.

The only unbounded iteration we need to decide is an
ordinary interval. Its input and output are finite
diagrams of [ordered positions](offers.md#1-what-a-position-promises)
with exact points. A point is one name. The diagram
promises any finite disjoint family, with all stated
orders. Different names cannot share the same scalar
on the same line even on different tracks. A site is
a group of readers of one name at the same position.
In the middle of the calculation we also use passive
offers, with liabilities checked on making exact points.
Take Pass as in [the passing lemma](offers.md#2-passing-closure-with-this-rule).

## 2. Decompose a concrete interval

For coverage start with the exact insertion history,
without the optional identifications. Split and delete
as separate actions. Keep a common first copy throughout
by splitting whenever a new front is needed. Thus every
track has a final position. On each track that stops,
trace the last final position back, taking the parent
of a split, the unchanged position or the placement of
a first emission. Call it the mark on this track. Clip
through the mark and put endpoint b at every stage.
This keeps the final result. Indeed no earlier stop
could have preceded the traced position, and the
indices to its right cannot affect a prefix. A track
with no stop needs no such clip.

Track sites by their actual origin. A split gives
separate children. At a placement give each name first
emitted there a separate child on just the readers
seeing it first there. The children have the actual
order on each reader. Do not identify sites of the
same name reached from different placements. The marks
at one site form a centre e. Write S for all its
readers in the clipped words, L for the nonempty group
marked there and F for the rest. Distinct centres can
overlap on their S sets, even on a track marked at
one of them. Their L sets are disjoint.

There are at most

```text
n(n−1) + max(0,n−1)
```

actions at which a mark loses a tied reader or marks
at one site choose different children. A site has
just one parent. Hence the readers of each marked
track can only decrease and the partition of the
marks can only refine. This is the [change
count](turns.md#2-count-splits-of-the-marks-as-well-as-losses).
Between changes call the part stable. At a consumption
of a centre in such a part one common successor w
must be first emitted there on all S. On L clip
through w. The place passes on F. A retained stop
can occur only at a consumed mark on its L. Even if
that placement passes we can impose the clip on L.

## 3. Making the initial offers

At the start of a stable part guess the joint
comparison of at most n marked points, their
distinguished sites and sets S,L,F. Only these
marked sites are distinguished. On each L track
the indicated position must be last among the
chosen readings. We may clip the input there.
Fix all keys on the paths to the chosen numbers.
This separates open intervals of keys and exposes
all the children at fixed keys. At a terminal
line take disjoint narrow neighbourhoods of the
distinguished numbers, excluding all other chosen
numbers. Use the [two halves construction](centres.md#4-separating-positions-at-the-start-of-a-stable-part).

For centre e the lower half gives B₀ on S and
the upper half gives H₀ on F only. Clip L between
them. Retain the other open intervals up to the
cuts. Let R consist of the ordinary intervals
and H₀ for every centre. Use the restricted
unchosen types avoiding the neighbourhoods.
For each chosen point put in R its **shadow**,
with every centre moved to H₀ on F and absent
on L, all other readings on their original
intervals. Omit empty points. Keep these as
base points, deferring the passing closure.

On B₀ of each centre put an offer for S with
the outside readings of this same shadow as
liabilities, each through its top-level entry.
There are no other liabilities. If needed H₀
can supply the F version with the same outside
liabilities. For the first step use the exact
shadows already present in R. To realize a
lower offer, use a separate copy of the chosen
point in its lower half here, upper halves at
the other centres, with its ordinary and upper
outside positions later in their entries than
all displayed primaries. These choices are
jointly possible. All touched keys were fixed.
Different distinguished numbers have disjoint
neighbourhoods, and ties among the other numbers
stay within their own fixed lines. Move them
later together preserving the comparisons
within that point. The lifting of old unchosen
types uses fresh hidden positions. This proves
the initial joint promise.

Make the [path calculation](offers.md#3-a-path-at-one-marked-site)
at each centre separately with R, using one
uncompressed first production if it has any.
The initial H₀ remains in R. Thereafter the
control always names only entries of R outside
S. At each activation insert

```text
side names before w,   new B,   new H,   side names after w
```

between the incoming B and H, keeping just the
part through the new B on L. Take one actual
line per side name, shared across the tracks
seeing its first emission there. The old B,H
stay in place. The [two-list calculation](offers.md#4-two-lists-for-one-component)
and its exits give finitely many alternatives.
Combine the resulting bases of all the centres
with the common R and take Pass. Use its exact
point diagram for the next boundary.


## 4. The projection argument

We give both directions. Simultaneous use of a name
at several marks is important here.

### Soundness

Consider first finite, uncompressed paths. Run
the isolated productions in any interleaving that
respects the separate orders. Each activation
uses only its own entries and R. On L of the
activating centre every other centre's region
on that track is strictly before its end.
On another centre's L the selected positions
are before that centre's cut. Old offers may
have liabilities through a later R entry on
a passing track. The joint proof for [one
production](offers.md#joint-soundness-on-a-finite-path)
still applies. In particular whenever a new
position must precede an old unwanted reading,
the old prefix already included the activating
B on that track. A liability passing across
a gap thus protects its later insertions too.

For the compact representations use the same
argument with the [finite-demand construction](offers.md#every-finite-demand-can-be-met-on-one-path).
The choice of a path for one centre can be
made relative to R, independently of the
others. An isolated guard on R never needs a
reading in the new lists of a different centre.
An R prefix ending at H₀ of a different centre
includes the lower half and all its insertions
on that track. This is exactly the comparison
just checked. One can therefore supply the
finite requested displays of all centres on
their finite paths together. The final Pass
is sound on this joint base. The only uses of
an offer as an active name are through a
successful minimum rule.

### Coverage before compacting the paths

Work first with one fixed line per recorded
name at one site and fixed incoming lines.
Keep the base **routes** of surviving positions
in each projection described below. The rules
inside Pass can introduce more detailed trees.
We will need to compare just the base entry
and the order of readings on each track.

Suppose j calls have consumed centre e. Its
marked site is on the current Bⱼ. On splitting
that site place earlier children on Bⱼ before
the mark, later children at the front of Hⱼ
on F, dropping them on L. All other descendants
retain their parent's base line except on the
creation of a new record at the mark. In
particular the current Bⱼ ends with the mark
on each S track. The new side lines keep their
actual orders even if these are opposite on
different tracks.

For each subset A of centres consider the
following projection.

* Outside A suppress the **whole** region of
  that centre. Omit it on L and represent it
  on H₀ on F, in the original order there,
  including the old H₀ readings.
* In A keep all its lines. One can show its
  current mark on Bⱼ or hide it, omitting it
  on L and moving it to the front of Hⱼ on F.
  Leave earlier Bⱼ positions where they were.
* Keep all ordinary positions. Keep one name
  across all its remaining readings.

These changes on L take prefixes. On F they
keep the order. A different mark on an F track
descends from a different initial region, so
no step within this suppressed region stops
on F. The same observation applies when only
the mark is hidden. Moving the current mark
straight to H₀ while retaining intervening
right siblings would give a wrong order.
Only a suppressed **whole region** uses H₀
in this way.

### Induction using reserved copies

For each fixed A we construct a passing script
from R and the raw offers of the retained records.
The script has the indicated projection. We
use the following convention for a name carrying
one or more retained marks. Delay its final
minimum. Keep one exact ingredient (possibly
empty) and its own reserved offer copies.
A side contribution is fixed. For a marked
site its contribution can be chosen from the
current B or H, according as shown or hidden,
omitting an empty H. At entry the exact shadow
already supplies H₀ on F, so hiding just omits
the B₀ offer. In all these choices every
liability is met at the minimum. The chosen
B or H wins on its primary readers. An exact
ingredient made by passing is kept separately
until this use. We need only **one** script
per A, with independent choices of the
remaining contributions. We never combine
the interior trees of different projections.

At entry use the upper shadows as the exact
ingredients and the initial offers. On a
shown site B₀ wins. An outside liability is
met by the shadow in the very entry named,
or by an earlier B₀ reading. On L the upper
version is absent at the site. The ordinary
points require no extra operation.

At a split of such a name, split the exact
ingredient in order. Request fresh ordered
copies of the reserved offers in the same
small intervals. For each child and each
retained site of that name take the B version
for earlier children and the H version for
later ones, with the surviving mark still
free to choose. There is only one chosen
child at a given marked site by stability.
H copies of later children are before any
previously existing right siblings. At the
initial pair the exact shadow splits in
just this order. The liability comparisons
are the old ones for that child's choices,
since splitting keeps the base routes.
Realize the minimum now for each child with
no retained mark. Keep it delayed for the
others. The order on every track agrees with
the split. This convention also works when
a name has a side contribution at one site
and a marked contribution at another.

Formally these are finite requests. In an
earlier script replace each still unused bare
reservation by the needed nearby copies.
Avoid the finitely many other numbers and
keep their orders. The exact ingredient was
an unselected name, so can be split at the
time of the split. Additional record offers
can always be reserved from the beginning
when checking a script on a longer fixed
path. The path adds entries, never changing
old comparisons at the old routes. Thus no
prior call has to be duplicated merely to
obtain several children. Ordinary unmarked
splits, deletion and intervening passing
steps use the usual script rules.

### An operation

Let E be the consumed centres. Consuming a
name consumes every mark it carries. In each
projection A resolve its old contributions
with every retained consumed mark **hidden**.
All scans now pass. Indeed only a marked
last placement could have stopped and that
reading on L has been omitted. The old
placement choices elsewhere give the same
indices on the retained prefixes. This
gives, for each new name v, an exact output
zᵥ, possibly empty. Keep all these outputs
of this one passing step together. On F of
a hidden mark, an emission there uses the
old Hⱼ. Within a suppressed region the
script can actually perform every such
passing operation. Section 2 of [the prefix
lemma](offers.md#2-passing-closure-with-this-rule)
allows every resulting order. It is unnecessary
to put conflicting children into one common
order of bare numbers.

To determine the new record for e in E, take
the old script with just e retained and its
mark **shown**. On S every placement through
the marked site is still in the correct order.
If an F track ends at a different suppressed
mark the omission there is later. On L the
marked placement is last. It is last on Bⱼ
on every reader of S. All retained stops are
at this mark on L. Thus this is a legal
isolated production. Its common w and all
the other first emissions there agree with
the concrete step. No such assertion is
needed about later positions deleted at
another centre. Record the additional
readings at their projected base entries
as specified in [the production rule](offers.md#one-production).

Return to any fixed A. For each new name v
use zᵥ and the following copies.

* For each retained consumed centre at which
  v is a side name take its new offer. Include
  names after the marked successor on F.
* Where v is the marked successor take its
  new B offer if shown or its new H offer
  if hidden, with the usual omissions.

The primary groups for one v at distinct
centres are disjoint, since these are sites
of first emissions. Each requested primary
wins. On F the contribution in zᵥ is later
at Hⱼ, even for a side name after w. On L
the contribution in zᵥ is absent at the
site. All other desired readings come from
zᵥ. To check the liabilities consider the
actual first reading responsible for one
in the isolated production.

1. If on an ordinary entry or a retained
   old entry of this centre it stays on
   that same entry. The prefix includes
   the whole entry.
2. At another centre the isolated projection
   could only have retained that reading
   on its F, at H₀. In the joint projection
   it is at H₀ or earlier in the same region,
   including if it comes from a new record.
   The prefix through H₀ includes it.
3. On L of another suppressed centre its
   whole final region was omitted in the
   isolated production. There is no liability
   there from such a reading. In particular
   hiding another successor on L cannot
   leave a liability without a winner.

A deleted suffix can never introduce a new
first emission. Nor can hiding the new w
remove an earlier side emission. This exhausts
the cases. Take the minimum or keep the
ingredients as prescribed for a new marked
name. This proves the induction for any
choice of simultaneous consumption, including
an empty E.

### Compacting

Apply [the coverage of the two lists](offers.md#every-physical-path-is-covered)
to each isolated path. Transfer the joint
script as well. Each split across signs
keeps the same name by using both offers at
the indicated minimum. Outside liabilities
to R still include all earlier entries on
that track. Other centres insert only at
their own gaps. The final current B of
each centre stays separate. In the full
projection show all marks. Each is still
a winning bare tie on its whole S, since
its offer is used directly and there is
no subsequent consumption of that mark.
Unmarked sites can have split. No distinct
tracked sites have to be identified. This
proves coverage of the stable part.


## 5. Changes, termination and the bound

At a change from splitting one name the common
ordered subdivision and the indicated prefix
cuts suffice. Only the cut positions need be
distinguished. To represent intermediate
siblings, give the pieces disjoint subintervals
in the same order throughout each tied group.
Equivalently guess cuts immediately after the
chosen children of the split in the already
available copies. This can distinguish at most
n children per name. Each copy is available
as a nearby disjoint instance of the same
point type. Unmarked copies between them need
no guess of their count.

For a change from an operation, take the
[bounded comparison](lists.md#5-handling-a-change-of-readers)
with the following modifications. Choose
the actual bounded placement list, the
consumed marked sites and the individual
clips through the chosen first emissions
there on L. The marks of an old site can
now choose **different** children and a
child can have fewer readers. Outside the
marked last events all scans must pass.

Separate neighbourhoods for just those
distinguished sites as in section 3. Use
R with the upper shadows and keep ordinary
selected points with no distinguished
positions. Also retain the restricted
unchosen types. For each site do **one**
production with just its own position
shown, using the actual clips on L, without
requiring a common w. At the site put one
fixed line on the actual readers of each
name first emitted there after clipping,
in the track's actual order. There is
no outgoing pair. Use the same liability
rule for each name outside those readers.
The activation is valid by the initial
two halves and the proof for a single
production. All desired output copies
are split before making the final clips.
The other sites need only earlier positions
on this site's L tracks.

In the all-hidden comparison the step passes.
Take its actual outputs as the zᵥ and combine
with the new offers as in section 4. The same
three cases prove all prefix tests. Taking
Pass therefore gives this comparison and
all its simultaneous outputs. The new marks
have their *actual* tied sets, including at a
split with no losses. Distinct sites giving
the same name have separate lines and are
joined by their minimum. Giving all readers
of that name one new tie could reset the
change count. Unconsumed marks can be kept
at their exact old ties. All comparisons
and the number of new entries for this
individual change are bounded.

At any such boundary take just the exact
diagram of Pass. Fix keys at every level
of the finitely many chosen paths before
cutting. Retain all children of a fixed
key, and separate the open intervals at
that level. A bare alternative at an
interior key set can be given a fresh
terminal line. For a finite demand spread
distinct numbers there to distinct nearby
keys of that bare colour, in order. Preserve
ties in each point. The [lifting argument](faces.md#7-from-passing-closure-to-a-return-bound)
then gives another legal input diagram.
All these constructions have finite choices
up to type. Use the same boundary procedure
at [live and special steps](dense.md#7-bounded-individual-steps-between-intervals).
There the change budget for the previous
ordinary interval has ended.

The algorithm now uses only finite choices and
terminating computations.

* Enumerate the starts, the live and special
  steps and the intervals of section 1.
* For each interval choose up to the number
  of changes in section 2. At each stable part
  use sections 3–4. The [bound on component
  calculations](offers.md#5-exits-and-the-bound-on-components)
  per centre after its first step is `m(m²+1)`
  for its finite set of m controls. Each
  invocation of Pass has the separate
  [finite height bound](restore.md#finite-height).
  Output diagrams are finite and their sizes
  can be calculated before going on.
* Test the [terminal unary operations](insertion.md#free-unary-operations)
  at at most r disjoint points. Keep one
  first constant per track that needs one.
  Endpoints p with identity fillings need no
  extra point. When r = 0 it suffices to
  check the starts.

The joint promises and prefix weakenings
give soundness. The concrete trace and the
projections give completeness. Negative
instances can be assigned bound zero.
On success construct a long witness by the
finite proofs or enumerate fairly **after**
the positive decision. Restore the actual
supplies, implement h and apply the closing
and pure inhabitation checks. Let D be its
long ground head depth and M ≥ 1 a bound
on the number of tests from one row to one
child in [the original menus](tokens.md#2-a-smaller-kind-of-move).
Then a sufficient bound on simultaneous
local returns is

```text
(q+r) M^D .
```

The original rules are complete on that
witness. Following a child multiplies the
current row count by at most M. This proves
computability, with no small complexity
claim. The bound is for some successful
derivation. To exclude a general nested
input by a finite list of [prepared
alternatives](rows.md#3-removing-nesting-from-the-input),
every relevant alternative must be covered.
This proof alone does not cover alternatives
with different erasures before.

## 6. A family using both constructions

Use `C = S₀ → S₀ → o`, `Y = S₀ → S₀ → S₀ → C → o`
and `Z₁ = S₀ → S₀ → C → o`, of orders 3,4,4.
Use y,z,e of types Y,Z₁,C respectively. Write
`K a = λx.a` for x fresh, `Z = K b`, and
juxtaposition of unary letters for composition,
outermost first. Use these supplies, with
letters t,h′,s,l,r′ for the inside tracks.

```text
       y a f w c                         z P Q c        e k m
q      c I (f a w)                       c I (P Q)      g (λx.k (m x))
t      c (λx.c I (K (f (a (w p))))) Z    c I (P Q)      k (m b)
h′     c f (K (a (w p)))                 c I (P Q)      k (m b)
s      c Z (λx.c f (w a))                c I (Q P)      m (k p)
l      c I Z                             c Q I          k p
r′     c (f a) I                         c P I          k p
```

These are the [stopping](loops.md#8-a-family-of-conflicting-choices)
and [passing](restore.md#7-a-case-with-no-free-separator)
supplies together. In y, t and h′ can stop at slot 2,
while s passes there. In z the passing orders at slot
2 disagree and **both** names are also read at slot
1 elsewhere.

Choose N ≥ 1, a parent `0 ≤ jᵢ < i` for each i from
1 to N, and any order π of these indices. Leave unary
inputs A, Fᵢ, Pᵢ, Qᵢ and W open. Here is the term,
specified from the inside out with all binders fresh.
Use Uᵢ,Vᵢ for the slots of call i of y and Lᵢ,Rᵢ
for those of z. Let Dⱼ be the composition of all
Uᵢ with jᵢ = j in increasing i. An empty composition
is I. Write n = N and take `Vₙ₊₁ = W` for the
outermost argument.

```text
T₀ = e (A D₀ Lπ(1) ... Lπ(N)) V₁
Tᵢ = z (Pᵢ Dᵢ) Qᵢ (λLᵢ Rᵢ.
       y Rᵢ Fᵢ Vᵢ₊₁ (λUᵢ Vᵢ. Tᵢ₋₁))
```

Because every parent is smaller, the occurrence
of Uᵢ is inside its binder. All other slots are
in scope as well. Abstracting the parameters
of Tₙ gives an unknown of order five. For the
open checks put p equal to b **in y** and use a
fresh ground endpoint ξ in place of the final
argument of k or m in e. Let Gⱼ now stand for
the Fᵢ with jᵢ = j in increasing i. The reduced
open readings are

```text
t      A  (Fᵢ Pᵢ Qᵢ in increasing i)  W b
h′     A G₀  (Pᵢ Gᵢ Qᵢ in increasing i)  W b
s      W  (Qᵢ Pᵢ Gᵢ in decreasing i)  A G₀ ξ
l      A  (Qᵢ in order π)  ξ
r′     A G₀  (Pᵢ Gᵢ in order π)  ξ .
```

Indeed y places Fᵢ at its stopping site on t
and at its earlier Uᵢ site on h′ and s. On
these first three tracks z supplies the pair
at Rᵢ in the stated orders. On l and r′ the
L slots supply the single indicated argument.
Repeated letters keep just their first reading.
In particular if jᵢ = j > 0, h′ sees Fᵢ
between Pⱼ and Qⱼ while s sees it after
Qⱼ and Pⱼ. The open tests retain both effects
on the same words. On the actual supplies with
the open unary inputs filled by I the before
result is `g I` and all five inside results are p.

[common.py](common.py) with `python3 -B` checks
473 terms through N = 5, 2,365 open words and
1,160 references to a positive parent. It
checks 606 closed rows with two evaluators
and 101 packed equations by normalization.
It uses seed 211221 for the sampled orders.
A separate check on up to three ordered centres
tests 1,680 one-track routes, 2,562 liability
comparisons, 168 absences and 369 new winners.
It also checks 6,604 ordered splits on up to
four groups of marked readers. This is a test
of the interaction. We do not claim the closed equations require that many
calls. [The prefix tests](offers.py) check
the finite inequalities separately. Neither
program implements the full decision.
