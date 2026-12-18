# Keeping one direction per input as a word problem

**Working argument on [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).**
Question. Can one avoid bounding all previous branching
variables at once? The [six-input case](reply_inputs.md#six-inputs)
shows how a cycle can arise in such a bound. Here is
a different route.

1. Keep one intended direction at a formal slot **per
   input**, and a unary variable to say whether the choice
   is reached. Show the comparison at a call on all
   assignments of the older unary variables, including
   cuts to b or p.
2. Isolate the cost of keeping different directions on
   different inputs. A side expression that sees no
   surviving g needs only boundedly many actual splits.
   Record each necessary split as an occurrence that a
   suitable earlier binder must supply. Other pieces can
   be arbitrary unary words.
3. Read the enclosing calls in reverse. Binding a split
   need only meet a list of deadlines, one in each word
   that still reads it. Seek a finite decision for these
   simultaneous deadlines. A decision would give a bound
   by printing a successful term and counting its returns.

Sections 2–5 prove a reduction to a problem on
words under a finite hypothesis on the inputs.
There is no claim that this new problem is decidable.
These are ordinary arguments for review. No Lean
result is intended here.

## 1. What the words describe

Use the [finite preparation](rows.md#3-removing-nesting-from-the-input)
and [spare conventions](uniform.md#1-scope-and-the-spare)
for J. There is one atom o of order one. The order
of A → B is the maximum of 1 + order(A) and
order(B). Equality is αβη on simply typed terms.
Use long forms and simultaneous capture-free
substitution. Let

```text
S = o → o             I = λv:o.v       g : S → o
J = λg.g I            Bₙ = oⁿ → o
C = Bₙ₁ → … → Bₙₘ → o                 y : C → o .
```

Here powers list arguments. C is a callback
binding slots, with a branching slot when n ≥ 2.
At such a slot C and g have order three, y and J
four. Abstracting the desired body over its
globals gives order five. We allow any number of
globals like y. Other globals of order at most
four may take several callbacks with only unary
or ground slots. One can use [packing](uniform.md)
first. Take n ≥ 1 in C, padding ground slots as
unaries. Apply the tests on the chosen representation.

For one list seek a ground body in the globals
and spare b. It cannot use g or the pin p.
A colour specifies a tuple of globals. The levels
and the order are [as in the two-level proof](rows.md#1-terms-and-levels).
A before colour is over b,g, with hit `g I`.
Inside it uses the corresponding dark tuple
with g erased to `λw.b`, with hit p instead.
An inside colour is over b,p, with hit p.
Call a constant miss D, a constant hit H at
the current level. Before H shifts to D.
At the root replace initial p's by `g I` to
give q before requests. We use inside colours
as well in the calculation.

### One intended direction

At a stage with finite colour set T allow
finitely many older variables x, with no
a priori bound on their number. Each has a
type Bₙ, n positive and bounded, and an assigned
index `d(x,t) ∈ {1,…,n}` per colour t. A
**reading** on t replaces x by

```text
λz₁ … zₙ. uₓ z_{d(x,t)}
```

for a separate unary letter uₓ. The direction
is the same on shifting a before colour inside.
The replacement is only for a comparison, **never
an instruction to the term to inspect its input**.
The same term with x still free must support all
the readings. Unary variables have just index 1.

Require success on before colours when all
letters are I. With the letters free the
normal form of a successful reading then is

```text
W (g (λv.U v))
```

for unary words W,U in composition order.
Indeed deleting the unary letters cannot
delete a rigid head or change a binder. On
inside colours record `W a`, where a is b or p.
We admit either endpoint. On shifting before
we get `W b`. Keep just first occurrences on
each word. As in [the two-word calculation](paired.md#1-what-is-being-read)
this gives the same hits for all assignments
of the unary letters, since a letter either
transmits or stops on a constant. Even under
g the assignments can be tested this way.
The tests are in the two-level order on closed
assignments and then lifted pointwise under
abstraction.

A display of words is a **lower bound**. On
every assignment of the letters the body must
hit whenever the display does, including on a
shift. This is finite to check on any particular
set of names. Keep older directions unchanged
when going into a subproblem. If a colour
gives several tests there, use its same
indices on all of them.

## 2. A comparison at one application

Here is the main lemma, proved without a
condition on how often one direction can
be required. Suppose the before successes
of a written `y M` still hold when just
that occurrence of y is darkened. Use
this dark Y before and on the shift. Use the
actual Y at an inside colour. We already
made the reading substitution for older
variables. Let c be M there with the older
letters I, its own formal slots free.

Reduce repeated slots on each path by taking
the earlier arm. A constant would have stopped
at the first use. This reduction is valid
through the g on the same path. In c before,
follow the quiet test δ to g by ρ and from
there to its bound v, trimming δ to these
choices. Use [the sparse rule](sparse.md)
and [uniqueness of the two positions](retry.md#2-the-projection-is-intrinsic-to-the-call).
Erase g from the before callback. Tag every
position there, even leaves, with a separate
unary variable, and compute the word of tags
under Y. This is the word of visits above
the g of the result. The last visited leaf
is the end of ρ. Require at every position
on ρ that **the first child visited is the
one on ρ**. Call this the first-child condition.
It implies neither that only one child was
visited nor that only one was needed.

In particular this holds with **no Exit**,
which means

```text
Y (Bρ(z)) = z
```

for an independent ground name z, where
Bρ(z) follows ρ to z and gives b elsewhere.
This does allow leaving ρ on a return made
under g.

On an inside colour with Y headed by its
argument, give every position of c a distinct
unary tag, including the leaves. Apply Y
and read the resulting word of visits.
Follow the first visited child at each address,
starting at the root, until there is none.
Call this path γ. A constant Y needs no path.
On a shifted before colour take c erased.
There γ is exactly ρ by the first-child
condition. For the no-Exit implication,
an earlier use off this path would have
met b in Bρ(z). Its last position must have
been visited to supply z.

Choose a direction hₛ for each fresh slot s
on this colour.

* Before and on its shift take all the δ
  projections. In particular include choices
  needed only under g.
* On the other colours take all edges of γ.
* Use arbitrary indices for unused slots.

No choice changes when an older letter later
becomes a constant.

### The expression

Take an extra copy A of M, to be used only
at the inside level. It suffices to have
all its inside positives including at shifts.
A has all the formal slots at their full arities.
Apply y twice, saving the outer slots F and
using fresh inner slots f. Write `Δfₛ w` for
the slot applied to identical copies of w.
Use

```text
y (λF.y (λf. M X))

Xₛ(z₁,…,zₙ) = Δfₛ (Fₛ (v₁ z₁) … (vₙ zₙ))
vᵢ z        = fₛ Gᵢ … Gᵢ z Gᵢ … Gᵢ             z at i
Gᵢ          = Pₛ(F,A,t)
tᵢ          = A f
tⱼ          = A F                                  j ≠ i .
```

Here `Pₛ` is the [single-position probe](first_child.md#marking-one-position-with-the-callback-still-free).
In full, apply y to `λu.A a`.
At slot s put `aₛ = λz₁ … zₙ. uₛ t₁ … tₙ`.
At each other slot r use
`aᵣ(z) = Fᵣ (uᵣ b₁₁ … b₁ₙ) … (uᵣ bₙ₁ … bₙₙ)`
at r's arity, with `bᵢᵢ = zᵢ` and
`bᵢⱼ = A u` for i ≠ j. Rename all binders.
Thus at a first deviation before s the
trial uses the original A on the trial slots.
Only the children at the address determined
by F are marked. In particular another use
of s in a different arm can keep its old
effect. We recall below how we use the probe.

The bound we will compute uses a weaker main
call than `M X` on this colour. Use M with
the reading substitution on its own formal
slots too. For its new unary letter at s
put

```text
aₛ z = Xₛ(b,…,b,z,b,…,b)                  z at hₛ .
```

In particular, a choice other than hₛ made
by Xₛ is now a miss. The term printed uses
**the full X**, independent of hₛ. The main
bound is sound by the leastness of b in
the other arguments. No weakening of this
kind is made in A.

**Lemma.** Even with that weakening, the two
calls cover the original `Y M` on **all**
assignments to the older letters at their
respective levels. A can be replaced by any
common term covering the inside tests of M
for all such assignments and all its formal
slot assignments. The main argument can
independently be replaced by a term covering
its readings with the new letters.

### Inside proof

First use the original M for A. An assignment
of the older letters gives an actual c′ that
is a pruning of c, since any change from I
cuts at b or p. Work with a successful `Y c′`.
Its visits are a prefix up to the first cut
used, with the position of that cut retained.
The argument applies also when Y can itself
use p. A constant Y is immediate. For other
Y use as outer tests all visited slot stops
and the endpoint at the terminal p of c′
if that leaf supplies the answer. A stop
projects to the corresponding slot, assigns
H there and D off the address. The endpoint
projects to the leaf and gives D elsewhere.
If the p comes from Y, no endpoint in c′
is needed. These tests suffice by [cutting
unvisited positions](first_exit.md#3-tests-at-visited-slots).
The proof uses only deletion of unvisited
parts to b and comparison on all inside
positives, valid also with p in Y.

For each such F, if its address follows γ
take all actual visited tests for f too.
If it first departs at w, take the fresh
visits up to the **first visit to the chosen
child of w on γ** and cut at that child to p.
Such a visit exists, since the other child
was reached. This gives an endpoint there
and the preceding stops as sufficient fresh
tests. Every fresh projection at w after
the common prefix has the chosen direction.

Follow c′ on the two assignments.

* An actual p leaf already wins. A fresh H
  wins, then an outer H. When a stop in one
  assignment is reached, the other assignment
  reaching this same slot must have a hit or
  a projection there. The one synthetic fresh
  endpoint is used only up to the earlier
  disagreement at w.
* At a first disagreement, the probe sees
  the first visited child at this address
  or gives p already. This follows by putting
  fresh names on the children in the tagged
  calculation. Up to that position F supplies
  the projections of its address. If the probe
  selects the outer child i it gives `A f`.
  This is positive on an actual fresh test.
  If the fresh test used the added endpoint,
  the disagreement is at w with i **different**
  from the first child, so the probe takes
  `A F`. This is always an actual positive.
* Only agreements along γ are transmitted.
  In fact the outer test follows γ up to its
  first departure, and the fresh test cannot
  agree there. Every such agreement transmits
  the hₛ of that slot even in the weaker call.

The resulting success proves the inside
assertion. The probe and both arms of its
reply need only positive inside behavior of A.
This proves the assertion for an improved A
by monotonicity.

### Before proof

Use the actual old-letter assignment. A before
hit coming from an older constant at `g I`
before reaching a g of M follows from the
inside comparison. Give p to those hitting
letters, keep identities and misses, and erase
g in the globals. The word on the older letters
then gives p. Substitute `g I` for p and restore
the globals by monotonicity. This argument
applies to the weakened expression too, as the
directions have stayed fixed.

Otherwise the surviving g comes from M. All
letters on both W and U of the original
reading are I. We may take D on every other
letter, then improve those entries back.
The same ρ and δ work on this pruning. For
example keep tags at the g and at the individual
occurrences of its bound variable. Pruning
letters unused in the result preserves those
tags. Every older letter on the corresponding
path in M must pass. The erasure is a pruning
at b. Use δ and the visited shifted stops
for the outer assignment F, including positions
visited under g in the result.

* At F = δ take the same quiet and shifted
  tests fresh. The two quiet vectors agree
  on all required positions including those
  under g. No occurrence of A is needed
  there. A fresh stop on ρ wins. A fresh
  departure gets `A f`, as the probe selects
  the first visited child on ρ. This is an
  actual shifted hit.
* At an outer shifted stop on ρ use the
  fresh visits to its erased tree through
  the leaf of ρ, cutting there to p. This
  is the same as putting `λw.p` for g.
  The fresh stops before that endpoint
  are actual shifts. Up to the outer
  stop a fresh disagreement gets `A f`.
  Otherwise a stop wins. The endpoint
  projects at every slot on ρ.
* At an outer shifted stop off ρ, let w be
  the first departure. Use the fresh visits
  in the erasure through the first visit
  to the chosen child of w, cutting there
  to p. That child was visited **before**
  the surviving g even if this shifted
  stop was needed only below g. Up to w
  fresh departures get `A f` as above.
  At w a projecting fresh test takes the
  first child, hence disagrees with F.
  The probe selects that child, giving
  `A F`. The new synthetic endpoint
  requires no further agreement.

The comparisons use the same first visits
after pruning to D outside W,U. Indeed the
relevant tags in the answer through g survive.
In each probe use the erasure with those old
letter settings. In the shift from F = δ or
from a test on ρ the probe knows the right
address up to the first disagreement. The
same holds up to w in the last case. Every
transmitted projection is among the designated
hₛ. The sufficient lists give the before hit.
This uses A only inside, so the replacement
in the lemma is valid.
Finally the comparison for a replacement
of the main argument is on all assignments
to its unary letters and hence is preserved
by supplying them under these binders. This
proves the lemma.

### What is needed outside g

At a before colour **without Exit** we can
darken the side A
even further for **the outer word alone**.
Give a new ground name z in place of the g
at the end of the main W. Give b to every
side and read the fresh letters with the h
indices. This comparison still reaches z
at identity settings of the older letters.

Indeed use the stops and endpoint of Bρ(p)
on both copies of Y. The two vectors follow
one path. Either a stop answers or they both
reach p. By the free-name test this gives z.
For this calculation the fresh letters
of the main W have exactly the selected
directions of ρ, in order of first use.
Repeats have no effect. One sees this by
putting marks on the slots while specializing
the main callback to these projections, with
the endpoint marked as well. No other slot
can occur before that endpoint.

Consequently no side letters can occur on
the outer word at this before colour. To see
the assertion about letters, leave *everything*
contributed by A as fresh callback holes, with
the main z independent. At identities of the
older main letters the answer must already
have head z since replacing the holes by constant
misses gives z. With the older main letters
free the only possible additional heads before z
are these letters. Each occurs in the order
of its first reading in the main W by the
[outer scan](paired.md#outer-word). This
argument is for the indicated placements of
slots. It does not allow us to replace A by
a miss when computing U, or on the other
colours.

## 3. Small descriptions of the sides

The following is useful also for dark copies
of unconstrained size under other operations.
Give a finite list R of inside assignments
on ordinary globals and on any **full** slots
of the side. Treat these slots as additional
globals. This allows, for example, *all*
assignments to F or f at each colour of
section 2, with g erased where necessary.
Each r inherits a colour and the older
directions at that colour. We want to
preserve all inside positives with the
older unary letters arbitrary. The actual
term has no access to p.

Use these instructions.

1. Take a common query in the globals, b
   and a bounded list of fresh ground holes.
   Its value per r can be b, p or a hole.
   Entries promised b impose no constraint.
   An entry promised a hole may also give
   p. Use the [fixed query decision](cuts.md#1-a-fixed-finite-family-of-global-tests)
   with one separate test per promise.
   For a hole give p just there, b elsewhere.
   For p give b everywhere. The proof for
   two holes there works unchanged with up
   to |R| holes. It uses the projection
   result based on Padovani. On a yes we
   can find a term also by enumeration.
2. Use an older x with one child per
   index, reserving an occurrence of its
   type and the relevant directions. Call
   this a **split** when at least two
   different indices occur on the rows
   continuing through this instruction.
   The reading is its letter followed by
   the selected child. Fill unneeded children
   by b.
3. Anywhere, including before a split or a
   leaf b, use an arbitrary word of older
   letters. Print a letter for x by applying
   x with all arguments identical. A word
   site is called a gap. Its possible fillings
   include the empty word. The same filling
   applies on all its rows.

A query is a single node even if its chosen
implementation uses a hole many times.
The words here have no bound on length.

**Lemma.** For each written side there is a
tree of these instructions dominating every
required reading. On a path at most |R| splits
and |R| queries suffice. Adjacent words can
be combined. Thus the shapes, apart from
letter choices and the lengths of the gaps,
come from a computable finite set.

**Proof.** Normalize at each r leaving the
older x's free. The result is a first-order
tree on x's and b,p. At intermediate stages
some x's have already been used at a known
index on all the rows still present in that
part. In the written side replace such x's by
the corresponding literal projections
before computing the next heads. This is
valid after reading a letter which must
transmit in order to reach this part. If
it stopped, later uses cannot matter. The
set of replacements is specific to this
recursive part but common to its rows.

When all heads are one x, read that x,
grouping the rows by index. For each
group recurse on the **whole written side**
with this additional projection installed.
Its value on a row is exactly what is needed
after the first letter has transmitted.
With just one group this costs only a
letter in a gap, since all children can be
the same. With several use the split.

In every other case turn each still free
x into a constant at its own fresh hole,
using only the distinct x's that are heads
and using b for the rest. This one query
supplies exactly the indicated b,p and
holes. Use a representative of those
promises. Recurse in each hole on its own
group with the same written side and
replacements as before. The entire group
now has the same head x. New unconditional
hits only help. With no holes we are done.

This recursion terminates. On an unchanged
group a new projection is installed. Every
split or nonterminal query strictly reduces
the number of rows on each continuing
branch. A terminal query is needed at most
once on a branch. Empty groups may simply
use b. This proves the bounds and, by
induction with the projection observation,
the assertion on all letter assignments.

The same proof works on a body with only
inside colours. In particular we never
need to bound the number of nested
applications in the scratch copies of M
used in section 2. The query table depends
on the full slots and globals **only**.
No unbounded list of older x's occurs in
that table.

## 4. A reduction with boundedly many changes of colours

Here is a scope where the preceding comparison
gives a full **reduction**. Section 5 states
the remaining problem. We do not assume a
cycle test on the recovery of previous slots.

Use a variant of the [Exit test](paid_path.md#exits), with
one before colour per request. For precision
the following version suffices. At any nonempty
subset of original before inputs that continues
at a branching y, enumerate independently
all successful before callbacks for its dark
supplies, using the [finite path enumeration](first_exit.md#2-the-path-test).
If the first-child condition fails at any
one of them, require one of these cases.

* At each slot all the directions of first
  uses under g agree where present.
* There are only Path and Exit successes and
  at least two [distinct labels](first_exit.md#2-the-path-test).
* The [exceptional inputs can be distinguished](first_child.md#1-exact-test-and-theorem)
  at this y and the continuing erasures are
  pairwise distinct, with at least two. Use the
  test on the original erased globals.
* There is just one branching slot at y and
  every original dark supply at y gives
  literal projections only, or constants and
  projections in at most one direction for
  that supply. This is the first condition
  of [the previous-arm construction](previous_arm.md#2-hypotheses).

Repeated equal erasures need not have the
same choices in this sufficient test. Use it
on this representation before making any
changes. A full block kept in scope below
adds globals of order at most two. It
cannot change any of these original dark
supplies. The test may be imposed even
on subsets which will never occur.

### The problem on words

Start with the q before colours and no
older names. Ask for a finite expression
built by the following rules, giving the
empty before pairs there. Use inside
descriptions of section 3 where there
are no before colours. Any set of older
names at any node is finite. Abstract
tables use precisely the readings in
section 1. Both levels of every promise
are required. A term for a promise may
give extra positives.

A node has one of the following forms.

**Older letter.** Use one older variable
as head. For a single direction on the
colours use the diagonal with just one
child. Otherwise use a split. Separate
the colours according to the assigned
index. Each nonempty child has fewer
colours. Omit empty children by using b.
On each colour prefix the child's outer
word by the letter. This includes in
particular free use of gaps. On restricting
the colours keep the corresponding indices.
At a split it costs one occurrence of
the actual variable, as distinct from
a diagonal use.

**One continuing child.** Use one of the
following fixed operations with sides
of section 3. It passes a block of new
slots into the one child. The old colours
stay unchanged. Give each new slot one
index per colour. Lift a child word first
by **abstracting its unary letters for
this new block**. On colour t read the
printed operation, replacing each slot
action supplied to the child, say Tₛ, by

```text
λz. Tₛ b … b z b … b                   z at hₛ(t).
```

A fresh variable of a side query is a full
slot, with no such restriction. Use the
actual side syntax and the older directions
at this colour in the calculation. Keep
g dark in the operation on before colours,
retaining g only from the child's words.
Restore all supplies in printing. Normalize,
checking for before hits at identities.
This computes the output display. Variations
of the chosen sides or the main child that
dominate the indicated readings also suffice.

The two forms of operation needed are as follows.

1. Use the double call of section 2 on
   a branching y. In the printed expression
   apply the actual child to X, with no
   indices chosen in its syntax. Use the
   lower calculation above on the child.
   The sides represent A with all slots
   available. The before test in the
   calculation still has to succeed. No
   assumed single-path property is used
   for soundness.
2. At a head binding only unary slots
   one designated argument is the child.
   The other arguments use sides of
   section 3. Include as heads the
   [restart operations](retry.md#3-restarting-on-a-mismatch)
   eliminating all branching slots.
   After specializing the globals these
   operations have order at most four
   on their argument holes. The new
   slots all have index 1. Ground
   parameters can throughout be sent
   as constants and read at b. A ground
   argument needs no new slot.

In the second case we include a head with
several ground arguments, including an
application of a previously retained full
slot. At any before colour it is enough that
the dark operation on the indicated child
and darkened sides succeeds. An auxiliary
query can be chosen before measuring the
operation. Thus apart from the word choices
there is just a finite library at this node.
One can also use the [two-word scan](paired.md#2-a-single-continuing-child)
on these operations. An optional unary site
in a side gives one extra name of the
operation. At a split in a side treat the
letter as one more such name, this time
with a direction requirement. In particular
the operations themselves do not examine
the written identity of the older names.

**Several tests of one child.** Use a bounded
join. This is an ordinary head with all
argument slots retained as full globals
in their own children. It may include
a head of arity zero. We also allow the
restart and splitting operations specified
below in place of the head. The number of
children counts the separate *holes*, not
their uses. There may be only one.

On each parent colour include in each child
all inside tests of that argument with
the new globals ranging over all assignments
of projections, H and D at their arities.
Use the shift of a before colour here.
Add to at most one child per before colour
a single before test with the new globals
quiet. The finite assignments for that
test are also chosen. Each new colour of
a child inherits the earlier tuple at the
appropriate level and the earlier directions
of its parent. It receives actual values
for the new globals. These are a new block
of globals, not new unary letters. There is
one optional restriction of the inside test
list in a raw step described below.

For clarity here are finite checks at a
join with fixed older names. Try parent
displays on those names, reducing to first
readings. Allow the operator to have its
specified before supplies or their erasures,
with shifts as usual.

* Inside, including shifts, at every
  assignment to old letters, require each
  hit of the parent display. Test the
  full operator on **every** tuple of
  denotable argument values meeting the
  positives of the child displays on
  the listed inside assignments at this
  particular old assignment.
* Before, for a parent pair W,U, give I
  to all names in either word, D to the
  others. Require the actual operator
  chosen for this test to hit on **every**
  tuple of before argument values meeting
  the listed positives. Use the before
  test if given and all listed inside
  tests of their shifts, at this same
  assignment.

Use the [finite denotable tables](rows.md#2-computing-the-finite-data).
At before assignments different from this
one, a required hit with W,U both passing
follows by raising the unused D entries.
For a hit from a constant in W use the
inside test with H represented by p, then
substitute `g I` for p and restore the
erased g's in the globals. This proof is
about the printed terms on a before
colour, where the shifted supplies all
come by erasure. It does not presume that
an arbitrary inside value lifts to one
chosen before value.

These rules are sound by induction.
The single-child calculation uses b least
off the chosen indices, at both levels.
It compares the child by abstraction on
unaries and the term property. Although
the filled slots can capture ground
variables of the **operation**, those
binders are fresh for the child body.
Substitution is capture-free. At a join
the actual children, evaluated with
the indicated earlier assignments, are
among the denotable tuples being tested.
Restoring an erased literal g in a supplied
term preserves positives by the term
property.

### Why every written solution is covered

Induct on the written syntax. More precisely,
given the earlier directions, take a written
body successful on all before colours with
earlier letters I. We produce displays
dominating its readings on all assignments.
Ordinary earlier heads and inside-only cases
are covered directly. For other heads mark
the source of the surviving g separately
on each before colour, at identities of
older letters. As in [the sparse argument](sparse.md#2-the-finite-menu)
one may erase g everywhere except the
designated head or argument for this
success.

For a given colour let W,U be the original
pair. At I on both words and D elsewhere
the same marking works. Indeed replacing
the other older letters cannot change
the tagged result since they do not occur
in it. The same holds with tags in the
callback on the positions of g and the
occurrences of its bound variable, as in
[the uniqueness argument](retry.md#2-the-projection-is-intrinsic-to-the-call).
In particular when a dark branching head
continues, pruning at these D's keeps
the two chosen positions in the reduced
callback. Every earlier letter used on
the path to them must transmit. The path,
Exit status and choice of first directions
under g are unchanged. Other branches
of the erased callback can have been cut
to b.

**Loss or separation.** If some colour
uses the head or the designated arguments
are different, use a join. At the indicated
I,D setting use a sparse menu for the
head, taking a before test only in the
specified child, if any. One may apply
the menu proof with the other children
erased and then restore them, since their
shifts are unchanged. This gives the
before check of the join. All selected
child before readings hit at identities
of old letters by monotonicity. On each
inside assignment the children cover the
original inside positives for **every**
tuple of fresh slots. This gives the
inside check by substitution, even on
a shift of an input that used the head.
Choose the original parent displays.
Each child has strictly fewer before
colours.

**Unchanged set of before colours.**
The designated argument is common.
Use the head dark before. When the
interfaces are unary use the one-child
operation. For each colour choose a
quiet vector δ at I,D as above. The child
receives unary variables, only identity
at the all-I test. This gives success by
raising the misses of δ. The comparison
on arbitrary unary assignments back in
the calculation covers δ as well as all
shifted tests. For every other argument
use section 3 on all inside assignments,
including all new slot values on each
colour. The [erased-argument comparison](sparse.md#1-inside-observations-of-an-erased-argument)
for order at most three justifies these
sides even in the before calculation.
Equivalently use a sparse menu after
erasing the other arguments. This proves
coverage at the I,D setting and on all
inside assignments. As for a join this
suffices for all before hits. With a
branching y and the first-child condition at every
before colour use section 2.
The chosen h's ensure that the child hits
at identities. They extend δ with arbitrary
projections on unused slots. Sides are
available by section 3.

**Handling the other Exits.** If some
first child disagrees, there is an Exit
on that input. Here are the additional
operations. The tests concern fixed
operator expressions, not arbitrary new
parameters made available to the answer.

1. When all first uses under g agree,
   apply [restart](retry.md#3-restarting-on-a-mismatch)
   in their directions. This preserves
   all inside assignments exactly, and the
   before hit at I,D since the first uses
   are unchanged there. Each hole receives
   the written body of the proper argument
   with the prescribed literal projections
   or unary proxies substituted at its
   slots. Find the marked argument anew
   on this finite operation on holes at
   I,D. If these arguments differ, use
   a join. Otherwise use the one-child
   unary rule. At every such descent the
   number of remaining original global
   applications on a syntax path drops.
   In using the proxies one may leave
   a fixed projection as an instruction
   to take its arm, and a unary proxy as
   an older head with that one selected
   child. Neither introduces a global
   application.
2. With distinct labels in the Path/Exit
   case use [the outer split](first_exit.md#4-a-double-call-with-an-outer-reply).
   With separation on the exceptional
   inputs use [the exceptional split](first_child.md#3-separating-classes-when-the-head-path-fails)
   when the continuing erasures are
   pairwise distinct. In either case
   use a join with the indicated holes.
   Put the original argument into every
   hole. Inside, the proof of the split
   works on **any** inside success. At
   I,D before, erasing all holes but
   the one designated by the label
   preserves the hit. For the exceptional
   split use the I,D callbacks in choosing
   its replies. Those callbacks still
   use the same erasures of the globals.
   Take the indicated sufficient sparse
   menus as in the loss case. All children
   have strictly fewer before colours.
3. In the remaining one-branching-slot
   case keep a key for this y and the
   list, indexed by the continuing before
   colours, of the early direction or
   blank at each. On first using a key
   do a **raw** join retaining the whole
   block. At an input with literal
   projections only, restrict the new
   tests at this branching slot to literal
   projections. Use the dark Y even at
   the before check. It factors through
   the family of arguments with those
   literals installed. The [sparse rule
   on that family](previous_arm.md#3-a-previous-arm)
   gives the needed before test with a
   literal projection too. Inside the
   corresponding restriction suffices
   on all assignments. If the slot is
   early, its before direction is the
   required one. The slot remains a
   full global, O, until a before colour
   is lost.

   On any subsequent use of this key
   use [the previous-arm split](previous_arm.md#4-splitting-with-o).
   Its operator has access to O. On
   the literal inputs O always projects,
   including on later inside tests and
   through every shift. At an early
   before input of this kind O has the
   required direction. On a one-direction
   input there is no need to read O in
   a disagreement, by factoring the
   supply through that single direction.
   Hence again we have the inside check
   on all assignments and the designated
   before hit at I,D. There is a side
   label since at least one input has
   first arm h different from its required
   j. If all labels are that same side
   then f is early on all these inputs,
   so restart already applies. Otherwise
   this join strictly decreases the
   before set in each child.

In the last case it would be wrong to
infer the existence of a side label from
Exit alone. For example with binary f
and two unary slots take

```text
K z = λx.z                        L,R the projections
Y c = c L (λz.c R D (K z)) D
c f r t = f (r (g I)) (t b).
```

The first arm and the required arm are
both L. Y c gives `g I`. Cutting R to
b gives b. The right arm is used **after**
the first L and **before** reaching g.
This is why the first-child version of
section 2 is useful. No assertion about
removing all sides from the outer word
was made for this case.

### What is bounded

There are finitely many keys in item 3 even
before the earlier variables are counted.
For example take
`P = ∑ᵧ (1+nᵧ)ᑫ`
over the globals to which that item applies,
with nᵧ the arity of the branching slot.
Along a path before colours can decrease
at most q times. There are at most

```text
q + (q+1)P
```

joins. Once a before set decreases the
key count can be restarted. The maximum
number of full slots at a join and the
number B of assignments to one fresh
block are bounded by the original types
and the finite operations. Take at least
one for B, and include the case of a
retained global as head. From an upper
bound r on all colours use Br+q after
one join. Thus the number of colours,
the number of full globals and their
tables are effectively bounded. Between
joins, every split of an older head with
separate recursive children strictly
decreases the number of colours in each.
The unbounded steps remaining on one
path are **single-child word operations**.

Printing any successful finite calculation,
undoing the preparation and performing
the spare or pure substitutions gives the
usual sufficient return count. For height
e in long ground heads of the answer and
M ≥ 1 bounding total children in a
[single-source move](tokens.md), take
`q Mᵉ`, adding over lists kept together
and taking the required maximum over
preparations. A decision of emptiness
would make this sufficient count computable
on all inputs in the stated scope. Use
zero on rejection and find a finite
calculation by enumeration on acceptance.
The bounded join count alone does not
give this decision.

## 5. Which placements can pay for a split?

Fix an interval of one-child operations
with the same colours. Give the two words
at a before input separate tracks. Keep
a first reading per track, allowing the
same name in both words. An inside colour
has one track. We describe a precise local
rule for passing outstanding requirements
through the interval. Neither a payment
nor a placement is a new operation in
the printed syntax.

Represent each optional gap by its own
name. It can be split into arbitrarily
many adjacent copies in one common order
on all its reading tracks. Each copy can
be deleted, filled by a diagonal use of
one new slot, or kept as an optional
site. A diagonal use can employ a slot
of any positive arity, since we make
all its arguments identical. A required
occurrence of x at a split instead carries
a mark with type and directions, one
index on each relevant colour. We can
specify **all** the directions by guessing
the full profile of the eventual variable.
It must be bound as a real choice of this
profile, unless it is no longer read.
Directions are tested on the inherited
colours including the shift. An optional
site immediately before such a mark is
always available. Print its word just
before the application of x itself.

On ascent through a one-child operation
the placement of the letter for a slot
s inserts the index s into every track
reading the name at that place. The
reading of a marked occurrence paid here
is also s. Repeated uses of the same
index in the same word do not matter
by section 1. This applies to each
argument supplied by the operation,
even in a nested call. The first indices
and the other letters in order determine
the result by normalization as in section
4. New names can appear from the sides,
with their own gaps and marks.

Here is the local payment rule.

> In one step make the optional placements
> first. A mark may be paid by a slot of
> the same type and directions if the
> **first placement of that index is
> strictly earlier than the mark on
> every input track reading the mark**.

The comparison is before scanning this
step, even on tracks that will be cut
by the operation. The **same** operation
and slot have to pass all the comparisons
for this mark. Use at most nk optional
placements for n tracks and k slots at
this step, irrespective of the number
of marks paid. A mark left for later
keeps its name wherever still read.
One can discharge an unread mark by
using a constant miss of its type.
At the ends of the interval remember
the actual sharing of names and their
directions through the other rules.
For instance joint promises at a join
can rely on two sites having the same
filling.

**Justification.** In any concrete binding,
put an extra diagonal of the assigned slot
immediately before each marked use paid
by it. With the reading substitution this
is the same unary letter twice. Its
second occurrence is redundant on all
assignments. This is a change to the
witness allowed by the positive comparison,
not an open βη identity. The optional
copy precedes the paid use on every track
that reads it. Retain the union of the
first optional occurrences of each slot
on each track. They keep every strict
comparison. Even when a side is read
several times the copy is adjacent to
its mark at the source. Inductively, for
a mark carried through earlier scans,
a fresh unary letter immediately before
it is carried through as well. One way
to see this without a scan convention
is to substitute the composition of a
fresh unary name and the old one for a
free unary name in the normalized word.
There is no intervening letter or endpoint
between them. This also justifies adding
the optional site only at the time of
payment.

Conversely put the assigned slot at every
mark paid here. This cannot affect the
words already computed with that index
read earlier. More precisely, replace
each paid letter by I in computing the
compressed child words with their optional
placements. Restoring the index at a paid
letter does not change those words on any
unary assignment. If the earlier occurrence
transmits, so does this one. Otherwise
it was not reached. This reasoning holds
for any number of payments at once. The
choice of syntactic arm is justified by
the matching of the directions **before**
the letter comparison. The leastness of
the unused arms in section 4 then applies
to the printed slot. A missed mark which
does not occur on any output track may
have been used in the expanded syntax.
Giving it the constant b is valid by
substitution into the lower display in
which it is absent.

The rule can be used with distinct names
for distinct split sites. Any identifications
needed for a fixed test of several holes
must respect the one choice at each site.
For one-child steps one need not test
such an identification prematurely.
Compute the normalized output with all
still-free letters separate. Identifying
them later by substitution recovers the
same readings as doing it now, by the
term property and first readings. In
particular the comparison of the two
copies in section 2 need only hold after
the proposed common substitutions. On
the intervening unmerged displays the
before condition at identities still holds,
since all identified letters have the same
identity setting. This observation permits
delaying an identification, not separating
a name already used jointly in a promise.

### Remaining decision issue

It is tempting to tabulate the individual
places on which a binding could be made.
The test here has to find **one** earlier
binder satisfying several bounds on its
first readings. A call that pays a mark
can itself emit new marks in its auxiliary
expressions. The number of such calls in
an interval is not bounded by section 4.
Even without a stop, newly emitted names
can provide later placement sites. A
proof of termination has to preserve
this dependence along with the order
of the deadlines. The [finite event
test](ordered_events.md) gives a possible
way of doing this when the requests can
be written as comparisons to one witness
at a time. It is not by itself a proof
that arbitrary intervals admit such a
description. Exits outside the test of
section 4 remain a separate problem.

## 6. Reproduction and scope

From the repository root run

```sh
python3 -B experiments/closed_children_overnight/j_five/choice_words.py
```

The [script](choice_words.py) verifies
the indicated type orders. It compares
the original application, the weakened
double call and the printed version on
four before examples and their shifts,
with all 27 settings of three older
letters. Of 648 row tests 138 hit. The
three versions agreed on hits throughout.
The weak calls also give a four-row product
at J. Switching an intended arm loses four
hits. Deleting the sides loses two. Three
open checks retain the outer word even
with the sides deleted.

For two examples the first arm is L and
the single-path test fails. In the example
of section 4 the first arm is also the
winning arm. A binary slot ignoring its
second parameter stands for r in the
script. As a contrasting example take

```text
Y c = c L (K₂ (c R (λz w.c L L (K z)) D)) D
c f r t = f (r (t b) b) (g (λx.r x b)).
```

Here K₂ makes a binary constant. The
first L transfers to R to reach g.
Under g the return must pass through
the earlier arm. The original succeeds.
The particular single-direction calculation
fails with either L or R at f and the
required L at r. This refutes dropping
the first-child condition in the lemma,
without a negative claim about the input.

At [input N](paid_path.md#7-two-possible-lengths)
a further nine checks include the loss on
cutting the right arm, a pruning to p
**off** the path to g, and four saved
assignments on that pruning. They test
the [corrected comparison](paid_path.md#existing-reserved-rows).

On 40 inside calls there are 120 open
normalizations using a separate unary
letter at every position. Twelve calls
repeat visits, seven visit different
children of a position. In each case
the first readings and endpoint agree
in all three words. Another 125 typed
tests cut at a visited position. The
closed row checks use long normalization,
a three-value observer and direct head
reduction. Finally 2,500 small placements
on three tracks check the guard insertion
and deletion argument with two indices.
In 3,480 instances of a marked occurrence
the strict inequalities hold already.
These are local controls, not a search
for an unbounded calculation.
