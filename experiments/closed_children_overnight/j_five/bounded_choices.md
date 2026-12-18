# A computable return bound with simultaneous choices

**Order five at the identity child. Ordinary argument for [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).**
Fix the pure one-atom target

```text
S = o → o        I = λv:o.v        g : S → o
J = λg.g I .
```

Order starts at one for o. The order
of A → B is the greater of one plus
the order of A and the order of B.
Then g has order three, J order four.
An unknown can have order up to five.

**Result.** There is a computable
sufficient bound on simultaneous
local returns under two finite tests.

1. Use the [Exit condition](choice_words.md#4-a-reduction-with-boundedly-many-changes-of-colours)
   on the before inputs.
2. In the ordinary scans of sections
   2 and 5 below, require each new
   **free site in the ordered words**
   to come from the front or from a
   single old gap. Different sites
   can come from different gaps. The
   same old gap can be read in many
   orders relative to other gaps.
   Readers under g do not count in
   this test. Neither do the finitely
   many exceptional scans.

The second condition is on finite
tables of operations, independent
of any proposed solution. It makes
no restriction on the multiplicity
of any parameter or on how many
earlier choices must be supplied
together. It does not use an
acyclic dependency graph on inputs.
The result makes no assertion of
necessity of either test. In
particular a negative answer to
a test here does **not** say that
the equation is unsolvable.

Here is the route.

* Use the [comparison at one application](choice_words.md#2-a-comparison-at-one-application)
  to keep one direction per input at
  an unbounded sequence of branching
  calls. Keep a real obligation for
  each split requiring such a direction.
* At a bounded change use a different
  description of the positive tests.
  It uses whole child words and support
  inclusions only. This step is needed
  because the earlier finite test at a
  join with a **given** finite list of
  older names did not bound that list.
* Decide the resulting problem by
  [the backwards calculation](word_joins.md).
  Read a finite schedule as a witness.
  It is this decision, including the
  negative case, that makes the return
  bound computable.

This is a result for the stated
family of lists. It is not a Lean
theorem or a decision at every
order-five instance of J.

## 1. Lists, holes and observations

Use αβη conversion, long forms and
simultaneous capture-free substitution.
Use [finite preparation](rows.md#3-removing-nesting-from-the-input)
for the given pure problem, including
when an unknown occurs repeatedly or
inside another application. For one
prepared list write the unknown as
an abstraction over its leading
parameters, called globals. Seek a
ground body over the globals and a
spare b. The body has no g or pin p.
For unrestricted open substitutions
the [closing argument](rows.md#1-terms-and-levels)
allows b and removes extra atoms
and names. For pure substitutions
also require inhabitation at the
original types and use the
[replacement of b](uniform.md#1-scope-and-the-spare)
after reconstruction. An empty
list needs only the corresponding
inhabitation check.

At each initial inside request
erase g and replace p by `g I`.
This is exact on the original ground
body. Before replacement the answer
after supplying the globals has long
form b or p. Use q for the resulting
number of initial before requests.
For the finite tests use the following
representation as in [the direction calculation](choice_words.md#1-what-the-words-describe).

* Write `Bₙ = oⁿ → o`, with n curried
  arguments. Every head binding
  branching slots has type
  `y : C → o` with
  `C = Bₙ₁ → … → Bₙₘ → o`.
  Such a slot has n at least two.
  Make ground slots of the callback
  unary by constant supply and
  reading at b. Other globals may
  take several arguments with just
  unary or ground slots. One may
  use [packing](uniform.md#2-a-common-type-for-all-the-parameters)
  first. Fix the resulting terms
  and representatives for the tests.
* A colour gives an assignment to
  the globals. Before, these are
  over b,g and success means `g I`.
  Inside they are over b,p and
  success means p. Shifting before
  inside erases g to `λv.b`. A
  dark tuple is over b alone.
  At an arity n a test value is
  a projection, constant miss D,
  or constant hit H. Shifting
  preserves projections and sends
  both constants to D.
* Some slots of bounded calls will
  also be **full globals** within
  their children. They have their
  actual values for each colour.
  Other older variables x of type
  Bₙ, n positive, carry an intended
  direction `d(x,t)` per colour t.
  For a comparison they read as

  ```text
  λz₁ … zₙ. uₓ z_{d(x,t)}
  ```

  with a separate unary letter uₓ.
  The direction is the same at
  the shift. The printed term
  uses x, with no access to the
  colour or its direction.

Use the [two-level comparison](rows.md#1-terms-and-levels)
on denotable values, requiring
preservation of every hit on
every assignment to the letters,
including shifts. Values of a
unary letter are identity, constant
hit and constant miss. The following
are promises. The term may have
more hits.

```text
before        W (g (λv.U v))        shift W b
inside        W b or W p .
```

Every W is an ordered word of first
readings. U is a **set** of letters.
Composition in a word is outermost
first. In U any order gives the
same hit test. With W passing, v
must be returned, which requires
each letter of U to transmit. Keep
even redundant memberships from W
when convenient. This simplification
is for tests, not an identity of
open lambda terms.

## 2. The finite tree of operations

Use the [syntax reduction](choice_words.md#the-problem-on-words)
with its [coverage proof](choice_words.md#why-every-written-solution-is-covered).
We specify below the replacement
of its bounded join test. We
recall the other rules to identify
exactly which operations enter
the second input test.

**Inside only.** Where no before
colour remains use the
[bounded descriptions](choice_words.md#3-small-descriptions-of-the-sides).
Use finite queries, splits and
optional words. Queries are terms
on full globals, b and the indicated
ground holes. For their finite
positive prescriptions use the
[global query result](cuts.md#1-a-fixed-finite-family-of-global-tests)
based on Padovani's cellularization,
taking a fixed implementation on
success. Ordinary full fresh slots
in a side count as globals in
that test. There is no older
direction variable in a query.
Evaluate the chosen terms. The
bound on descriptions counts
queries and splits even when a
query duplicates its holes. Give
each optional word a fresh gap.
A split costs one marked site,
with its type and directions.
Empty holes can use b.

**Older head.** A split by an older
x as head of a main subproblem
keeps one child per nonempty group
of its directions. With at least
two groups this strictly lowers
the number of colours in every
child. On each colour take the
chosen child's display and prefix
its W by the marked letter of this
split. This is a bounded join of
lists. A single direction needs
only a diagonal, applying the old
variable with all children identical.
All such uses in sequence can be
written as one gap. A gap at the
front of a body on all its outer
words can also be added by a
repeatable operation.

**One continuing child.** Keep
the colour set unchanged. The
operator takes one hole of type
`Sᵏ → o` in the comparison,
allowing k zero. The printed
application supplies the actual
slots with their original types.
Use either of the following
operations.

1. At a branching y use the
   [double call and single-position probe](choice_words.md#the-expression).
   The child is the main body.
   For the extra copy A use an
   inside-only description with
   all its own slots full, on the
   inside assignments including
   shifts. Use the full chosen
   expression in the operation.
   The unary input at slot s of
   the main hole is obtained by
   supplying the chosen Xₛ at b in
   all arms except `hₛ(t)`, with
   the unary argument there. The
   printed term supplies the full
   Xₛ. There are finitely many
   direction vectors h. This
   lower calculation is sound by
   leastness of b off the chosen
   arms. The first-child lemma
   proves coverage where applied.
2. For a head with unary or ground
   interfaces designate one argument
   to continue, taking the others
   from the same inside-only
   descriptions. Include the
   [restart operations](retry.md#3-restarting-on-a-mismatch)
   eliminating all branching slots.
   This also covers ordinary heads
   with several ground arguments.
   Ground binders can again use
   unary constants and reading at b.

The operator on a before colour
uses its dark supplies and erased
sides, retaining g in the child
alone. On inside colours use the
specified inside supplies and sides.
The sides have distinct sites from
the child and from independent
side descriptions. When the
operation itself copies a side,
its sites are the same. In the
lower calculation a side split
uses its assigned direction on
the inherited colour, under its
own unary letter. A split that
involves only the full slots
can instead be part of the
ordinary query. All these choices
and the terms used to compute
the lower operations are finite
apart from the fillings of gaps
and marks.

**Bounded operators.** Use a join
of section 3 at a loss or separation
of before colours, including when
the global head supplies the only
remaining g. Include the split
operations in the Exit condition
and the bounded use of a raw block
when needed. The terms used as
operators here have order at most
four on their holes after specializing
the globals. One hole is one
written child, however often used
in that operator. Each additional
block of slots inside a child is
kept as full globals. No new
variable at this join requires
later payment.

### Counting the bounded operations

In the fourth case of the Exit
condition a key records y and the
early direction or a blank for
each continuing before colour.
With arity nᵧ of its one branching
slot, use at most
`P = ∑ᵧ (1+nᵧ)ᑫ` keys. First use
of such a key can retain a full
block without lowering the before
count. A second use instead splits
or uses a restart. Thus at most

```text
q + (q+1)P
```

bounded operators are needed along
a path. This is [the key count](choice_words.md#what-is-bounded).
Older-head splits with fewer
colours cost extra but occur only
boundedly often between these
operators. Indeed the number of
colours is bounded by the finite
expansion at each operator described
next. One-child calls preserve the
set. The number of full globals
added along a path, the labels of
colours, the arities of all splits
and the sizes of side descriptions
are therefore bounded. In
particular we can enumerate a
finite tree of possible bounded
choices with **intervals** of
single-child operations on its
edges. No successful word or
witness is used in making this
enumeration.

## 3. Compiling the bounded operators

We detail this step because a
membership test on unspecified
older names cannot be done by
enumerating assignments to a
fixed list. Use the
[positive promotion calculation](promote.md#2-the-dark-calculation-at-a-promotion)
with the following conventions.

Fix a parent colour. At this
point suppose the actual older
variables have been named.
Use the same letter uₓ and
direction on every test inheriting
this colour from this parent.
Work on the operation after
supplying the globals but with
its holes Cᵢ free. No older
variables remain in the operator
itself. Each Cᵢ abstracts just its
own new full slots. The other
older occurrences are in the
children.

### Computing the outer word

On a before input erase g in
the operator and use the dark
shift of the globals. On an
inside input for this calculation
put p equal to b throughout this
input. Use the corresponding
dark assignments also in the
children. Extra tests at these
assignments are allowed. Keep
their inherited directions.

Normalize the operator with its
holes free. Apart from the holes
and b all variables now in scope
in a ground subexpression are
ground. Compute a word ending
at b or one of these ground
variables. At a call of Cᵢ
compute its supplied arguments
first, writing the j-th as

```text
λz₁ … zₛ. Aⱼ aⱼ .
```

Here aⱼ is b, an older ground
variable or one of the displayed
z's. Only the last case projects
at this argument. This computation
is by structural recursion on
the fixed operator, so the same
hole may be called in one of
its arguments.

Start a partial assignment σ
of the slots of Cᵢ. Initially
no projection is fixed, subject
to the literal convention below.

1. Ask for the child's word
   `Bσ b` with those projections
   and D at all other slots.
   Append Bσ. One may stop this
   calculation at b.
2. To read an unfixed slot j,
   ask also for an **active**
   inside display `V p` on that
   same tuple changing only j
   to H. Require
   `support(V) ⊆ support(Bσ)`.
   Append Aⱼ.
3. With b or an older variable
   at aⱼ use that endpoint.
   With a projection fix it in
   σ and repeat step 1.

There are at most the number of
slots such visits per call.
The root gives W on b. This uses
only concatenation of **whole
ordered words**. Several of those
words can come from the same
child. In particular the positive
test V does not replace the
test Bσ.

To verify the calculation assign
the older letters arbitrary inside
values. On passing the prefix so
far, every already fixed actual
argument dominates the indicated
projection. If Bσ gives a hit
that suffices even with the
other slots missed. If Bσ passes,
V passes by the inclusion. Thus
a hit in Aⱼ suffices by the
test at H. On passing Aⱼ we
have the stated endpoint or at
least the indicated projection.
A miss needs no positive conclusion.
This proves the dark guarantee,
including at temporary ground
variables by testing their
assignments. At a before colour
it gives the shift. A constant
hit in W before also suffices.
Use p inside for the hitting
constant, D for misses and I
for the passing letters. Then
put `g I` for p and restore the
erased supplies, as in the
[erased comparison](sparse.md#1-inside-observations-of-an-erased-argument).

For coverage use the actual written
children with the indicated older
directions. At σ normalize one
child with its other slots free.
After a word of letters the head
is b or an unassigned slot j.
The word is precisely Bσ up to
first appearances. For that head
j the change to H gives exactly
this prefix on p. After passing
Aⱼ at a projection, every letter
in it has been read. Giving that
projection at **all** occurrences
of j and repeating Bσ only repeats
earlier readings before any new
one. To see this, first stop at
the first constant of the prefix,
if any. Otherwise every earlier
letter is I, and the argument
has become that projection.
This proves coverage by induction
on the remaining slots, within
the induction on the fixed
operator.

### A surviving source

For an inside colour one may
keep `W b`. For `W p` choose a
sufficient positive menu on the
**actual** inside tuple. For a
before pair use a sufficient
[sparse menu](sparse.md#2-the-finite-menu)
with at most one before test
across all holes, with projections
and misses there. Use the indicated
actual or erased operator of the
bounded step. Include tests on
shifts as required. A child test
has the earlier globals on the
appropriate level and the actual
menu entries for the full slots.
Require each indicated inside
test to have endpoint p and each
indicated before test to have
a successful pair.

Let L be the union of the
supports of all words of these
tests. Include both W and U
of each tested pair. In this
paragraph those letters W,U of
a child are its own, distinct
from the notation for the
parent output. Use these rules.

* For an active inside parent
  require `L ⊆ support(W)` and
  return `W p`.
* Before, return W with U the
  set L.

These operations are a join of
lists and sets as in [the word
calculation](word_joins.md#8-keeping-some-lists-only-as-sets).
In particular an unordered U
never supplies an ordered word.
Use [the denotable tables](rows.md#2-computing-the-finite-data)
to enumerate the menus and
verify sufficiency. For a before
menu take the designated hole
if any. As in the original
reduction its positive tests
can suffice after erasing all
but that argument, then restoring
the others by the erased comparison.
For a source in the operator,
the shifted tests alone can
suffice. A supplied full slot
with no ground arguments uses
the same rules with empty
argument list.

Here is the verification. A hit
from a letter of W was proved
already. If W passes, for a
required hit all letters of L
pass by the inclusion inside,
or by the test of U before.
The menu now suffices. On a
shift, projecting letters stay
projecting. No before hit on
a new argument was inferred
from a failure of an inside
test.

Conversely take the original open
parent display at this step. Its
outer word is the dark one just
computed. Erasing a rigid g or p
head erases the rest of that
subterm, never creating an older
letter in front of the head.
For a required endpoint hit give
the older letters I just on W
inside, or on W and U before,
and D elsewhere. The hit is
retained. Take met sufficient
tests as in the [coverage of the
bounded step](choice_words.md#why-every-written-solution-is-covered).
Their positive displays can use
only those letters given I,
since a D in any of their
required words would prevent
the test. This gives the inside
inclusion and, before, no extra
requirements under g. If the
chosen operator covers the old
successes rather than agreeing
exactly, use this reasoning at
the old passing assignment and
the dark word comparison just
below.

### Literal calls at a raw block

In the one-slot case with a raw
block, some dark y supplies give a
literal projection for that slot
at **every** call of C. Use
[the separate literal arguments](previous_arm.md#3-a-previous-arm)
for the sparse menu, translating
back with that projection fixed.
At each dark call initialize σ
with this very literal. This needs
no D or H test at that slot. The
inside positive menus can use
the literal restriction as well.
At the other inputs use all tests
as above. Thus on every input
requiring the earlier raw choice
to project, it receives only
projections. No later use of that
choice requires a hypothesis on
an untested constant assignment.
This uses the fixed dark supplies
on inside descendants of the
original before requests.

### Stronger descriptions of the children

For clarity, the preceding construction
first uses the actual children specified
in the syntax reduction, **before**
recursive replacement. For a bounded
operator built to replace a head, the
operator on those arguments need only
cover all the old positives inside and
on shifts and the old before hit at
the indicated I,D setting. This is
what the splitting and restart lemmas
provide. In the before argument one
can restore the erased versions of
the nondesignated holes. The sparse
menu still needs a before test in at
most the designated hole.

Use these elementary consequences of
the comparison of words, after
identifying the actual older letters
and taking first occurrences.

1. If `B′ b` preserves the hits of
   `B b` on all inside assignments,
   B is a prefix of B′. Indeed set
   H at the next letter of B, I
   at the earlier ones and D
   elsewhere. Starting with the
   empty prefix this forces the
   same next letter. A dark input
   has no p when all letters are I,
   so no lower display with endpoint
   p is possible there.
2. A display preserving the hits of
   `V p` has endpoint p and support
   contained in that of V. Give I
   just there and D elsewhere.
   Likewise a stronger before pair
   can use only letters in the union
   of the old pair's supports. Its
   outer word extends the old outer
   word by item 1 on shifting.

For the bounded operator on the
original holes take the actual
outer word of the replacement.
On an inside input take the
replacement's own endpoint. This
already covers the required inside
comparison. At a before input its
dark word extends the old one
by item 1. All its letters are in the
old union, since the hit on I,D
still holds. The chosen menu
requires only letters in that
union too. This suffices for all
before assignments. A hit from an
older constant on the old outer
word is preserved by the prefix.
If all old required letters pass,
so do all the indicated new ones.

Now replace the children recursively
by their calculated stronger promises.
Use the actual specialized dark words
Bσ in the computation of the operator.
Each is a prefix of the new word by
1. We may **cut back to exactly that
prefix on b**. The prefix is a
lower bound, irrespective of the
values of later letters. In particular
we do not insert a stronger, longer
word unaltered into the middle of a
calculation that may continue elsewhere.
Each V test at H and each success
menu uses its new stronger display.
By item 2 its support can only shrink.
All the stated inclusions and quiet
successes therefore still hold.

Use separate child colours if two
tests at the same tuple require
different cuts. They still ask for
one written child. At each parent
colour we need only the finitely
many tests just listed. Indeed all
dark traversals have finite syntax
and at most one visit per unfixed
slot on a single call. The positive
menus are finite on the types.
This proves the colour bound used
in section 2.

## 4. From older variables to separate occurrences

The preceding formulas for the
bounded operators mention actual
older variables. The following
implementation never has to list
all of them. It is important to
distinguish a provisionally free
**site** from the **letter** eventually
chosen for that site.

### Representations and guards

A free gap stands for an arbitrary
word of older variables, using
diagonals. A mark stands for one
variable at a split, with its
type and intended directions.
It costs exactly one such choice.
Different sites initially have
different names. A site copied
within a term keeps its identity.
Use distinct sites in independent
written children. It is possible
to give several sites the same
filling later.

At a split use a private gap
immediately before its head and
one immediately after. For the
second use put the same unary
word at the beginning of every
arm, with all binders fresh. On
colour t the reading has the form

```text
G (uₓ (K (chosen arm)))
```

with G,K the two gap words. They
may be empty. These words can
always be printed at that position,
since every variable eventually
supplying a letter is bound outside
this split. In particular this
construction does not abstract
a continuation variable that
would be captured in a supplied
term. Keep a preceding gap for
every other freely insertable
word as in section 2. Use only
the required syntax. For instance
a standalone diagonal costs no
mark.

For coverage, give G the very
letter of the split and K the
empty word. The extra diagonal
gives the same hits on every
assignment. This does not assert
an open βη identity. The same
calculation works when the slot
is used under a binder. It is
an equality of tests on all
denotable unary fillings including
the shift, which lifts by the
term property.

Keep these three adjacent names
distinct until payment. They are
read together on each track in
coverage, and have the same
memberships in each set. Here
are the details of this convention.

* With a fresh formal for each
  name, reading the split is the
  composition shown above. Even
  under copying it is the whole
  triple that is substituted for
  the formal unary. Keeping first
  appearances in each word therefore
  preserves adjacency. For emission
  into a set take the same treatment
  of all three in deleting any
  redundant outer memberships.
* Before binding this letter no
  placement is needed in G or K.
  A scan copies the triple unchanged
  where read. A natural stop at
  a placement can retain the
  entire triple or omit it. A
  fresh inserted triple is a unit
  at its emission. A join of lists
  preserves the same assertion by
  the first appearance rule. On
  an unordered list use union.
* In choosing a prefix on b, take
  a prefix of the **filled** word
  after first occurrences. If a
  letter is needed through a triple,
  retain through its last gap K.
  If the boundary falls within an
  ordinary gap word, split the gap
  at that cut. Several cuts in one
  gap use a common subdivision in
  word order. A prefix may be empty.
  The first readings of the filled
  prefix are exactly the ones
  required. The triple is never
  separated at such a cut.

A free split can give two adjacent
pieces even with no placement. At
the output of a child a bounded
step can select up to one cut gap
per dark word, or an empty prefix,
retaining the old sites and their
labels even where all readings are
lost. Use this only on words ending
in b. It is an exceptional scan
with cuts and no payments. This
implements the cuts of section 3.
The splits needed before it are
ordinary repeatable operations.
No cut is required on a word
ending in p or on either member
of a before pair.

### The marks and their labels

A mark can require any specified
profile at its type. This means
the vector of intended directions
on the colours at its birth.
It is sufficient to try all such
vectors, including arbitrary
directions on colours not then
observing the mark. As the mark
passes to a parent, keep the set
of profiles there whose restriction
to inherited colours satisfies
the current requirement. In
particular a shift or several
extra tests of one colour must
use its **same** direction. This
calculation is finite and monotone
under enlarging the allowed sets.
In coverage use the actual
directions at every occurrence.
An input slot treated as a full
global in section 3 is not an
unpaid older choice.

For each support inclusion of
section 3 record its two bits as
in [the test on later bindings](word_joins.md#5-support-tests-made-before-the-binding).
They are attached to the child
sites, according to membership
in the indicated lists. For each
mark and gap keep all existing
bits. Even loss of the last
reading does not cancel a bit.
At joins there are only boundedly
many new pairs of bits. Losing
readers at an input can only
reduce the new requirements of
a mark. Bits already set on a
gap are copied to all its pieces.
There is no payment capacity
and no condition comparing the
positions of distinct marks.

We require even invisible marks
to be paid. This is sound, and
it does not prevent coverage.
Every split in that proof used
an actual older variable, with
its actual binder still to come.
This convention avoids dropping
a debt merely because the present
words no longer see a related
support test.

## 5. Scans and the second finite test

Apply calls in the order from the
child towards the parent. On a
before colour use a W track and
a U set. On an inside colour use
a W track. Read an operation with
k slots by the [two-word scan](paired.md#2-a-single-continuing-child)
and [the prefix probes](insertion.md#3-read-an-operation-by-a-finite-table).
The old words are those of the
child. The new names of the
operation are the gap and mark
sites in its sides. Compute their
emissions keeping them separate.

### Placing indices and paying marks

At each old gap a list of indices
is inserted, splitting the gap
around the placements. In the
comparison an index s is the
fresh unary letter at that slot,
before the operator supplies it.
Use every index on all the readers
of its placement. A set consults
just which indices are present.
The following tests are simultaneous.

1. For each index, take the union
   of the historical bit sets of
   its placements. Each set left
   bit must have its matching
   right bit.
2. For an old mark paid at s require
   the type of s and the chosen
   profile hₛ to be allowed there.
   Its bits must already be in that
   union. Require the first s
   strictly earlier on every ordered
   track of the mark and some s on
   every set containing the mark.
   This is tested on the input,
   before scanning or cutting.
   With no readings and no bits
   just the type and profile are
   needed.
3. Leave all other marks for later,
   with their old label data and
   retained readings. New marks
   are not payable in this step.

The scan can ignore the actual
letter at each paid mark. Indeed
on an ordered word restoring s
at that mark repeats a previous
reading. Either the first s stopped
or the repeated one transmits. On
a set s is already present. This
holds for every assignment before
applying the operator and also
on the shift. Matching the profile
ensures that the **arm** at the
mark is the intended one. The
remaining uses of a slot at free
placements are diagonals, with
all arms equal. The bit check
gives precisely the required
implications for this variable.
In particular the calculation
does not assume distinct letters
in different children.

For coverage start with the actual
filling by older variables. Replace
all occurrences of the new block in
gap words by their indices, leaving
the remaining subwords in the pieces.
Give the same indices to the marked
uses of this block. Each such use
has the extra occurrence in G from
section 4 wherever required. Retain
per index just the first placement
on each track, one on each set and
one for each historical bit present
among its placements. This uses at most

```text
k (n + u + f)
```

placements for n ordered tracks,
u sets and f historical bits. Every
omitted one is redundant in these
tests. It also emits nothing in
the scan. Remaining subwords at
an omitted occurrence concatenate
in order. The proof of section 4
reserved the guards of **unpaid**
marks, which use none of those
omitted indices. If later a
subdivision is needed, use a
free split. Thus the count does
not depend on the number of marks.

### Reading the operator

Write E for the specialized
one-child operator and C for
the unary comparison hole.
Use the table

```text
E[C := λv₁ … vₖ. ρ(v) z]
```

for every list ρ of distinct
indices. Leave the new site letters
free. It is a word on them with
endpoint z, b or, where available,
p. Start with the empty probe.
Copy all unselected old names
in order. At a first index update
ρ and use the probe, keeping first
emissions on this track. Stop on
a b or p endpoint. On a pass
retain the previous endpoint.
On a before colour the outer scan
must pass and the [inner tests](paired.md#inner-word)
use its complete ρ. For each
index present on U require its
test to transmit and take the
union of the indicated emissions.
Unselected old letters keep their
U memberships even if redundant
on account of W. Thus section 8
of [the calculation on words](word_joins.md#8-keeping-some-lists-only-as-sets)
applies. In particular the
unordered information of a gap
may change when a new gap is
made in it.

This calculation is exact for the
lower application. For example at
a first constant of an intervening
old word, replacing the remainder
by that constant gives exactly
the current probe. With no such
constant use the whole list.
A probe already stopped at a
constant cannot be changed by
a later suffix. The proof of
the inner test leaves the g
application as a fresh hole with
its arguments, and tests each
supplied unary on the bound v.
It therefore accounts even for
calls of C inside arguments of
other calls of C. Replacing old
names by longer words or identifying
them later is valid by substitution.
The choice of gaps and marks is
made once on the syntax, not
independently on its copies.

### Bounded live steps

On an inside colour put p equal
to b **in this operation alone**
for an ordinary step. This is
a lower bound. In the probe it
preserves the whole word before
the endpoint and changes p to b.
The endpoint z is independent
of this substitution. On a before
colour and its shift the ordinary
calculation already uses the
required dark operator.

To cover a given finite interval
of one-child applications, follow
each final inside endpoint p back.
It was passed from the child at
the bottom or supplied by one
particular stop. Mark that step
live. There are at most as many
live steps as inside colours
in the interval. Use the actual
inside tables there, with arbitrary
new sites. They are exceptional
scans as in [the bounded step rule](word_joins.md#one-exceptional-scan).
On the other steps the darkening
does not change any word or the
final endpoint. Indeed a p that
would be lost there is overwritten
by a later stop on that track.
Giving independent names to all
intervening sites makes this
argument valid before their eventual
assignment. To track endpoints
through the resulting ordinary
intervals, guess which p's must
pass all the way through. Require
those tracks to pass. One may
weaken any other inside endpoint
to b at entry at no change of
words. All ordinary stops end in b.
Never weaken a required before
pair or a required pass.

### The input test

Enumerate the bounded choices of
sections 2–4, including the actual
inside tuples of the finite tests.
Use all the resulting one-child
libraries on fixed colours. Fix the policy of the
coverage proof. For example, if
the first-child case always applies
at a given y, no restart at y need
be included. It suffices to use
a finite overestimate of the
necessary choices. No actual word
of unbounded length is enumerated.

For each ordinary operation and
selection try all data of the
selected gaps up to the placement
bound above, with their readers,
relative orders and memberships.
Try every permitted profile and
side description. Ignore charge
bits for this test if desired,
using the same bound. On all
before pairs require the ordered
pass and the inner transmissions.
A failed transmission need not
be tested further. On the remaining
entries check the following.

> For every fresh **gap name**
> occurring on at least one ordered
> output, either all its first
> emissions there are at the empty
> probe, or every first emission
> is at a placement in one and the
> same selected old gap.

Apply this to **every** such
gap, including the private gaps
around splits. Different positions
in one gap are allowed. No order
agreement is required among fresh
names in the same block. A gap
occurring only in U sets or nowhere
can use an initial creation. Old
residual pieces already have their
one parent. For a bounded live
step or join no such test is made.

This is finite. No arbitrary
unselected letters can change the
entry. They do not occur in E's
own emissions. For this test alone
one can thin further to the first
placement of each index on each
ordered track and one per U set.
To compare owners remember original
gap identities. A repeated placement
with no first reading on any track
cannot change any first emission.

This proves the required hypothesis
on ordinary blocks. Here are the
other hypotheses of the [interval
decision](shared_positions.md#1-the-problem).

* All costs and label tests are
  finite. Eligibility only improves
  with a later deadline, fewer
  readings, fewer required bits
  or more allowed profiles. The
  number of fresh marks is bounded
  by the side descriptions. The
  same slots can pay any number
  of eligible old marks.
* On the stoppable tracks only
  prefix probes occur. If a track
  is cut back, keep all the same
  placements including at gaps now
  missing that reader. Keep all
  labels, even on gaps losing every
  reader. The prefix before any
  such cut has unchanged emissions
  and unchanged stops. A payment
  still using this track has all
  its earlier placements there.
  Other tracks are unchanged, in
  particular the complete outer
  words used by inner tests.
* Every initial or placement
  emission ending in a new mark
  can include a following gap,
  using the triple convention at
  creation. A scan stopping there
  therefore ends with a gap or is
  empty. A stop at a placement
  with no new names retains the
  piece just before it. One may
  alternatively include a fresh
  inert position on that track
  alone at the end of each
  nonempty insertion. Give such
  positions a separate label,
  never allow placements or costs
  on them, and interpret them as
  empty. This makes the final
  gap convention explicit.
* The ordinary operations are
  available in any order within
  a fixed library. The finite
  restrictions on retaining full
  globals and on the number of
  live operations occur **between**
  intervals.

## 6. Decision and return bound

We verify the two directions of the
calculation together.

**Printing.** Start with a finite
successful schedule from leaves
towards the root. Distinguish the
variables bound at different
steps even if the same operation
is repeated. At a placement put
that variable diagonally into
the gap. A split into pieces
means concatenation in their
common order. At a mark paid by
this variable put it at the split
itself. Every mark has to be
paid. The remaining optional
pieces are empty. All the
bindings are in scope. In
particular a variable supplied
by a one-child step can be
used only in its child, including
all the side expressions already
formed **within** that child.
Marks of the supplying operation's
own sides arise too late for it.
They need a strictly enclosing
binding.

Read the result at each node as
a promise on still older variables.
For the bounded tests the support
of each older letter is exactly
accounted for by the recorded bits
at its eventual binding. Hence
section 3 proves the required
comparison on those letters.
An older split has its intended
directions by the profile test.
The single-child calculations are
lower comparisons on all assignments
to the letters of that argument,
including the new slots. Their
substitution into the specified
operators is valid by the term
property. Restoring a full slot
in place of its one-arm use and
restoring erased supplies preserve
all indicated hits. The comparisons
also hold under abstraction over
the operation's temporary variables.
Use fresh binders through copying
and expansion. At the root with
no older variables the before tests
give `g I` on every request.

**Coverage.** Start with any written
solution. Follow the syntax reduction
with concrete older names, carrying
the intended indices to all child
tests. At a one-child application
choose h from the comparison on
the written child. Use the finite
side descriptions and the covering
child promises. For a unary interface
use its sole direction. At bounded
operators use the tests and dark
prefixes of section 3. The underlying
induction is on the original syntax
as in [the coverage proof](choice_words.md#why-every-written-solution-is-covered).
For instance a restart with several
holes descends into the old argument
with projections and unary proxies
installed, consuming the current
global application. It never
recurses on a newly constructed
instance of the full call.

At each stage before paying
a variable we can take distinct
site names and read them by
their intended fillings on these
concrete older names. The two
calculations agree after filling.
At joins this follows from taking
first readings and the membership
of each letter in each indicated
list. At a one-child step expand
the chosen gap words at the new
indices, pay precisely the marked
uses of this block, and use the
thinning in section 5. The probe
calculation is on unfilled sites,
so subsequent common substitution
recovers their filled readings
even if it creates repetitions
in a different order on another
input. At the birth of a mark
use its private copy and empty
following gap as in section 4.
The indicated choice of prefix
keeps all bit checks valid even
for words used only by a test
of the bounded operator. This
constructs the required finite
calculation without bounding its
length.

One can first do this with full
inside tables through each interval.
Then mark the last supplies of p
and use the dark interval tables
as in section 5. The same selection
histories suffice. Thus the two
finite tests ensure coverage by
the stated libraries. They do
not inspect the witness used in
this argument.

**Termination.** There are finitely
many bounded trees with the stated
data. In an ordinary interval
orders matter on the W tracks
only. Between such intervals the
bounded steps are joins of lists,
updates of memberships and label
bits, cuts, and exceptional scans.
All of these meet the [backwards
decision theorem](word_joins.md#1-problem-and-data),
including its set extension. To
finish require no unpaid marks.
On a before-only root with this
condition every remaining gap can
be empty. The decision therefore
terminates on both answers.

On rejection take zero as the
sufficient bound. On acceptance
enumerate to a finite witness,
expand the implementations,
undo the representations and
return to the original request
lists. In the pure case include
the replacement for b. Let e
be the maximum number of ground
heads on a path of the resulting
long body. Let M be at least one
and at least the maximum total
number of child tests of a
[single-source move](tokens.md)
for a single input row of the
original list. M is computable
from the finite data of those
types. From Q original requests
take for example

```text
Q Mᵉ .
```

Indeed the ordinary coverage
argument on this particular
body produces a derivation in
the original rules. At a node
of depth i at most `Q Mⁱ`
rows can be present. This
counts even repeated rows before
coalescence. Take the needed
maxima over the finite preparation,
adding counts for lists kept
together. This is a sufficient
return bound, not a formula for
the least number. If using the
criterion on a disjunction, a
negative conclusion requires
coverage of **every** relevant
alternative.


## 7. Typed controls and a boundary of the test

Here are two checks on the scope of
the result. Write L,R for the binary
projections, K for making a unary
constant and put

```text
P = B₂      C = P → P → S → o         Y = C → o
F = B₄ → o .
```

The orders of C,Y,F and `Y → F → o`
are 3,4,3 and 5 respectively.

### Repeated calls on opposite projections

Use globals y at Y and a at F.
Take any list of the following
before inputs, with i,j independently
L or R. Use either supply of y.

```text
y c = c i j I
y c = c i j (λx.c i j (K x))
a k = g (λv.k v₁ v₂ v₃ v₄) .
```

Each vₛ is v or `g I`. This last
choice can vary arbitrarily across
the list. In particular these are
pure inputs. The tests of this note
apply to the entire family.

* At y all branching directions
  always agree with the respective
  projections i,j on this input.
  Even in the second invocation
  the only other slot is unary.
  There can be no departure to
  another arm on any path. Use
  the first-child case.
* In the double operation each
  corresponding pair of the two
  branching slots has the same
  projection. Thus no disagreement
  can reach a side. Even at a
  mismatched intended direction
  the weakened calculation just
  gets b. There is no disagreement
  test on a unary. This works on
  every inside descendant too.
* A surviving before request at a
  has to take its g from a, since
  the erased head is constant b.
  This is a bounded step. Any extra
  full globals introduced have
  order at most two. Using such a
  head introduces no slots and can
  contribute only initial emissions.

For a fixed positive list take one
v at the address ij in the usual
order LL,LR,RL,RR and use `g I`
at the other three places. A
common solution for both versions
of y is

```text
λy a. y (λf r u. u (a (λw x z t. f (r w x) (r z t)))) .
```

At the second version of y the
outer u invokes the same argument
with u constant at its supplied
ground argument. This returns
the old argument of u. The
selected leaf at a is v. Both
directions can change across the
list. Dropping r and just taking
`f w z` loses half the requests.
If one row has **no** v among
its four leaves, that row alone
cannot hit. Its only possible
source at the outer head is the
outer g of a. Its argument is a
lambda ignoring its binder, even
after substitution, since that
binder is fresh for k. The
enclosed occurrences of `g I`
cannot escape their enclosing
rigid g. This example is a control,
not a claim that this family
needs the new method.

### One site from different places

The one-parent restriction on a
general table is real. Use this
dark y with the same types, writing
D for the unary constant b.

```text
Y c = c L (λx x′. c R R (K x)) D .
```

Use L,L at the two branching
slots of the double call. Use
`A = λf r u. w b` in the side,
with one common new free gap w.
Probe the main call with the two
ordered patterns, t = 1,2,

```text
λf r u. h (f (jₜ (r (k z) b)) b) .
```

Here z is an independent endpoint,
h,j₁,j₂,k are old unary markers.
The f placement is common. The
r placements are separate, each
in a gap private to its track,
after its own jₜ and before k.
Without r, using `jₜ z`, the
typed answer is `h (jₜ z)`.
With r it is `h (jₜ (h (w b)))`.
Thus w first appears at the
r placement on each track and
its two parents differ. This
violates the finite test even
though the two index lists are
identical. This is an example of
a table entry. It makes no claim
that all answers to some matching
problem would need that entry.

### Checks

Run `python3 -B bounded_choices.py`
for [the typed examples](bounded_choices.py).
It uses the [long-form normalizer](../check.py)
and the [implementation of the double
call](choice_words.py). The answers
pass eight of eight and four of eight
requests respectively. The tests
also combine each list into one
equation at J and check the changed
negative row on the displayed term.
The impossibility for arbitrary
terms uses the argument above.

For the first family the script
puts a fresh marker in place of
the whole side. Over the two
supplies, four pairs of projections,
four intended direction lists and
sixteen words of distinct indices,
it checks 512 open probes. There
are 224 passes and no side visit.
It also checks the four open forms
of the second example including
the repeated h. It does not run
the full decision. The main
remaining question for this
method is how to allow a free
site to be emitted at unrelated
placements. The Exit condition
is a separate limitation.
