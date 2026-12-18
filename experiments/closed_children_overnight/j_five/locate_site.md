# Which placement caused a reading?

**A wider simultaneous-return bound for [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).**
In the [previous bound](bounded_choices.md)
a fresh gap can be read on two tracks
at the same slot index but at different
placements. Even the two entire lists
of indices can agree. We now permit
such readings without a common parent
by printing a term that finds the
responsible placement.

This is an ordinary mathematical
argument on the same order-five
problem at J. It does not remove
all restrictions. In particular
if the same gap can be required
under g **without** being read
outside it, the new test can still
fail. There is no Lean claim.

### Idea

In a copy of the call put a ground
hole here at the gap being located.
At each placement of an index s
put a different ground hole just
before the index. In a second copy
put the hole just after the index.
If the first copy gives placement j
and the second gives here, this
reading was produced by j. Compare
the two **in the proof**. The
implementation is composition of
terms on ground holes, with no
test for equality.

Two difficulties are essential.

1. A placement can stand for many
   different uses of one slot. The
   earlier part of the proof may
   have required uses to be shared
   across children. The different
   ground holes in the probe give
   **different constants** at
   these uses. They need not give
   the same ground value.
2. A copy can reach the surviving g
   before it reaches any of these
   holes. The calculation on its
   erasure then gives a miss.
   It does not report a placement
   in the body under g.

We deal with 1 by keeping the
transmission tests actually needed
by the earlier proof. For 2 we
first use a finite condition on
the inputs. Section 6 widens
that condition. Section 7 tests
both the rule and its limits.

## 1. Scope and finite condition

Use exactly the [preparation and
representations](bounded_choices.md#1-lists-holes-and-observations)
for one atom o, `S = o → o` and
`J = λg:(S → o).g (λv:o.v)`.
The order of o is one and that of
A → B is the greater of one plus
the order of A and the order of B.
The target has order four. Use
unknowns of order at most five,
αβη, long forms and capture-free
simultaneous substitution. The
solution cannot name g or the
inside pin p. Keep the spare b
and its pure and open conventions.

Before colours require `g I`,
where I is identity. They have
a word W and a set U for the
display `W (g (λv.U v))`.
The shift erases g to `λv.b`
and uses `W b`. Inside colours
have a word W on b or p. Work
with the [ordered scans](bounded_choices.md#5-scans-and-the-second-finite-test)
on the W's and the set calculation
on the U's. A step may change
the letters of a child to slot
indices at several placements,
with the same index used at
several places. A gap is a site
for an optional word. A mark
requires one older variable at
a split. Both read as unary
letters, with directions checked
separately.

Retain the Exit condition of the
previous bound. In the second
test at each ordinary entry look
at a fresh **gap** w. If its
ordered readings already pass the
one-parent test, no condition is
needed. Otherwise use the following
two sets of colours.

* O consists of colours where
  w occurs in the ordered output W.
* B consists of before colours
  where w occurs in U but not W.

Require one query on the globals
in scope, b and two ground holes
that selects the first hole on O
and the second on B. Use the
**dark** tuples of these colours
with full globals included, but
no unbounded older choices in
the query. In particular with B
empty take the first hole. This
is the [finite positive query test](cuts.md#1-a-fixed-finite-family-of-global-tests)
based on Padovani's result. A dark
query with the required positive
tests must give the specified
hole. All extra projections and
sides of the operation belong
to the finite entry. The query
is a term available **outside**
the operation, so it does not
use a fresh variable of that
operation. It can be different
for different w's.

**Claim.** This replacement of
the second test still gives a
computable sufficient bound on
simultaneous local returns.

## 2. What must be shared

We spell out an invariant of the
[calculation through joins](bounded_choices.md#3-compiling-the-bounded-operators).
It is also useful for testing the
claim independently of the probes.

At a computed layout take a distinct
formal unary for every current gap,
and a separate formal x of the
appropriate ground arity for every
current mark. The term at this
stage is an expression in those
formals and the globals. A mark
formal is specialized to

```text
λz₁ … zₙ. u z_d
```

for its intended direction d on
this colour. A mark can carry an
allowed set of profiles on the
colours. Require the comparison
for choices in that set. A
subsequent filling by an actual
slot can be larger than this use.
A formal can occur many times in
the expression. Its identity
is that of the site, not that
of a syntactic copy after any
substitutions in printing.

Give the unary letters arbitrary
denotable values at the indicated
level. These values are I and
the two constants, represented
by misses and hits at that level.
Call a letter **passing** if I.
We assume this condition on the
recorded pairs of support bits.

> For each pair, if every remaining
> site with the right bit passes,
> every remaining site with the left
> bit passes.

Empty conjunctions are true. Use
the condition also after shifting.
Shifting keeps I, and sends both
constants to a constant. If a
direction is not fixed yet, in
the proof take any compatible
completion throughout the needed
child assignments. Only schedules
with such choices are used for
printing. A successful payment
provides one.

**Invariant.** On every such
assignment the expression covers
the indicated positive observations
of its words and sets, at that
level and for the required shifts.

### Why the invariant holds for the earlier operations

At leaves and at older-head splits
use the given readings of the
individual sites. At a join all
the old implications still hold
for the sites of each child. Give
the support pairs of different
joins distinct bits, even between
children. Each new test
`support(V) ⊆ support(Bσ)` in
the [dark traversal](bounded_choices.md#computing-the-outer-word)
was used only to infer that V
passes when Bσ passes. This is
exactly the added implication.
The same is true of the test of
the union of a positive menu
against the outer word. Tests
for a hit **in** a word still use
the actual order and values there.
In particular a dark child word
can be appended several times
with its own same site names.
No inclusion was used to infer
that two stopping constants in
different children agree.

At a scan use the placement and
payment tests of [the bound](bounded_choices.md#placing-indices-and-paying-marks).
The following slightly more
general observation suffices.
At one specialization of the
child argument, assign a unary
to each individual placement
and paid use. For each index
require only that **all are I
or all are constants**. In the
second case their values may
differ. Use the projections of
the indicated profile when a
paid mark is replaced by its
unary reading.

The filling of a child gap is
a composition of its residual
pieces and the unaries of its
placements. This composition is I
exactly if every factor is I.
Suppose the child sites with
a right bit all pass. Then
every residual piece and every
unpaid mark with this bit passes.
The output implication gives
the same for all such sites
with the left bit. Every index
used on a left site also has
a placement on a right site.
Indeed the union of its placement
bits satisfies the implication,
and any paid mark has no bits
outside that union. The whole
index group therefore passes.
Every child site with the left
bit passes, as required. This
argument concerns historical
tests, even on sites no longer
read. New sites of the scan
start with no historical bits.

In computing a particular child
word the first placement of an
index is the only one that matters.
If it is I all later uses are I.
If it is constant it decides before
those uses. A paid occurrence
has an earlier placement on each
word, and a placement in every
corresponding set. Thus it may
still be omitted. This proves
the observation, including at
a shifted test. It does **not**
allow an independent choice
between I and a constant at
two placements of one index.

In the ordinary application use
the actual common supplied unary
of each index. The comparison
lifts through abstractions using
the term property on all
denotable arguments, with the
other arms of a full slot
weakened to b when appropriate.
This proves the stated invariant
up to any scan using the
previous rule. We will preserve
it also at the modified scan.

## 3. The two probes at one index

Fix one scan and the child
expression already constructed
with its site parameters. The
specialized operator E in the
calculation uses a main argument
of type `Sᵏ → o` with k slots
in the unary comparison. Its
actual implementation on a
branching variable uses full
arms. It may duplicate the main
argument and call it under
binders. The fresh w being
located is in the operation's
sides, not in the child.

Number the individual placements
in old gaps, with one number
across the readers of a placement.
For one index s use a ground
hole dⱼ for each numbered
placement j of s, and one more
hole e. Ignore s with no
placements. Construct two
ground queries from copies of
the **whole application**, with
fresh bound variables. In both
copies do the following.

* Keep the current older site
  parameters, including those
  of the child pieces. At the
  fresh optional gap w of the
  operation use the constant at
  e. At every other new optional
  gap use I. Keep the actual
  fresh mark parameters, including
  the arms of their splits. Use
  these substitutions throughout
  the side syntax.
* For indices other than s use
  the original supplies of this
  operation with these choices.
  Put their diagonals at their
  placements and the corresponding
  full slot at their paid marks.

At each placement j of s, let X
be its supplied full slot, and
write `ΔX z = X z … z`. A
literal unary uses just `X z`.
Make the following change to
the placement **in the child**.

```text
probe −      λz.dⱼ
probe +      λz.ΔX dⱼ .
```

At every marked split paid at s
supply the corresponding constant
of its full arity, ignoring all
the arms. Use any of the same
dⱼ there. This last choice cannot
be first on a word reading that
mark. The changes are to the
parameters on the occurrences,
not an operation that inspects
an argument at run time.

Here is a precise construction
when the intended placement is
one item in a previously split
gap. Substitute its displayed
unary at that item, keeping all
the other items of the gap
composition in place. At a paid
mark substitute for its own
formal x. If the child expression
has already copied one of these
formals, substitute throughout
it. All the X's are the supplies
at this use of the argument in
the printed operator. Thus for a
formal that takes its own block
of slots we form its body with
the displayed substitutions
inside that block, then abstract.
No pointer into an evaluated
term is needed.

### Reading one copy

Fix a colour t in O and an
assignment of the remaining
older letters satisfying section
2. Use the inside calculation,
on the shift when t is before.
Suppose every old letter and
every new mark **strictly before
w in the computed output W**
passes. There is no need here
to assume anything of the other
new optional gaps. We used I
for them in both copies.

Read the input word of the
child with its placements.
The event at which w first
appears in the scan is either
the empty probe, or a first
index. We call this the event
of w on this track. For an
index s with placements in
the whole configuration, if
there is a first placement on
this track use j for that
placement. Positions earlier
than, at or later than the
event refer to this track's
scan, including indices before
a stop.

The two queries promise the
following holes.

| first s relative to the event | probe − | probe + |
| --- | --- | --- |
| strictly earlier | dⱼ | dⱼ |
| at the event | dⱼ | e |
| later or never read | e | e |

A promise means that putting p
in the indicated hole and b in
the others gives a hit. Other
outcomes can then improve on
the indicated projection. In
particular inside an unconditional
hit suffices. The table applies
also to repeated visits to a
slot while evaluating the
operator.

**Proof.** Let aₛ be the
comparison unary for the actual
supply. In the first probe the
new unary at every s placement
is constant. In the second
probe its lower value is the
constant at `aₛ dⱼ`. For a
full slot supplied to the arm
hₛ(t), this uses b off that
arm. The diagonal in the
actual term gives at least
this value. At a fixed
specialization of the child
argument, the two new uses
are therefore covered by the
observation in section 2.
Use it on every argument
assignment before lifting
through E.

Consequently on this colour,
with the index list and all
old pieces left as specified,
the first probe cuts the
child word just **before** its
first s and puts dⱼ there.
The second retains this first
s and then puts dⱼ. A paid
mark could not have preceded
it. When there is no s the
child word is unchanged.
This is a comparison of the
child as an argument, not
an assumption that all actual
calls to that argument use
the same values of the slots.
All uses at a specialization
employ the same location j
of the first s in this word.
At a new specialization the
constant `aₛ dⱼ` can have
a different value.

Now apply the [prefix scan](insertion.md#3-read-an-operation-by-a-finite-table).
Up to the cut the list of indices
and the substitutions for old
letters are the same. Before
w, all copied old letters and
new mark letters in that prefix
pass by hypothesis, and all
other fresh optional letters are
I. If the cut precedes the
event of w, the table still
passes there, or it could never
reach that event. The new
endpoint dⱼ is returned. If
the event is reached, the
constant at w gives e first.
This includes an emission
followed immediately by a stop.
A stop at a still earlier index
would exclude the specified
occurrence of w. The same
conclusion applies to the empty
probe, before any placement.

This establishes the promises
with the lower supplies. The
printed probes restore the
actual supplies and the other
arms of the slots. On a shifted
before input g is erased. On
an original inside colour,
restoring any erased p's can
only improve the inside result.
This proves the table.

## 4. Dispatching a free gap

Use one new optional parameter
wⱼ for each placement and a
parameter w₀ for an initial
emission. Use another one w★
if needed for B. Their names
are local to this w. The
dispatch expression will use
only their unary values and
the parameters already in
scope, without direct access
to a colour.

Build a finite tree of the
queries in section 3. The
outputs are ground holes
H₀ and Hⱼ, one per placement.
Ask the two probes in a fixed
order for each s. Depending
on the indicated holes, report
Hⱼ at a pair dⱼ,e. With no
such pair report H₀. Use
arbitrary defaults on inconsistent
answers. To implement a node
substitute the corresponding
subtrees into the holes of
its query. This is ordinary term
substitution, never comparison of
ground results. A node promising
a particular hole preserves a
hit supplied to it. Induction
on the tree, using b least,
therefore promises the indicated
result whenever the table applies.

On O the result is H₀ for an
initial emission and Hⱼ for the
very placement j that generated w.
Indeed only a **first** index can
emit it after the initial probe.
The two different holes locate
the same j on every evaluation
of this track, irrespective of
the values attached to the code
holes. In particular returning
a different index of a letter
read several times is unnecessary.

Use the two-hole query of section 1
to choose this tree on O and a
separate result H★ on B. Substitute
`w₀ z`, `wⱼ z` and `w★ z` for
the result holes and abstract z.
Put the resulting **one** unary
expression into w in the actual
side. Build this expression outside
all local binders of the operation,
then put it at the required site
with renaming. In particular it
does not refer to the F or f of
some surrounding call of a side.
Its copies of the operator have
their own such binders. The same
unary is used on every occurrence
of w.

Do this for every gap being
located. The construction is
finite. Its probes use I at
other new optional sites and
a constant at their own site
of interest. They do not refer
recursively to the expressions
they are constructing. They
can use the same new **mark**
parameters as the main expression.
Those are ordinary free parameters
to be filled later, not the new
optional gap expressions.

### Verification of the new promise

In the ordered output replace w
at its first emission by the name
wⱼ or w₀ just indicated. In U use
w★ when that colour is in B and
otherwise use the same chosen name
as in W, if there is an additional
membership. Do not add a membership
for a site not needed there.
Leave every fresh mark a **single**
parameter, even when it is read
at many different placements.

Fix any allowed site assignment
at an inside input. Compare to
the old scan with w given the
actual unary dispatch expression.
The old calculation is valid for
such values by section 2. In a
promised hit of the new word,
at each required occurrence
before the first constant the
earlier old letters and fresh
marks pass. The same is true
at a required constant hit itself.
By section 3 the dispatch gives
at least the stated unary on
that occurrence. This argument
uses just the unaltered old
letters and the fresh marks,
not a claim of transparency of
the other dispatch expressions.
Thus the old word with the
dispatch values has the required
hit. On reaching a p endpoint
this uses that any extra constant
hit is harmless inside. The
argument applies also to a shift.

Before, on O with all earlier
letters and marks passing, the
query for the result hole really
selects that hole. Its shift hits
on the corresponding single p
input. No term over the before
parameters, b,g and its ground
holes has an independent source
of p in the shift. A long ground
form before can only be a hole,
b or headed by g. Thus the
chosen hole is the head already
before, even if the rest of the
calculation uses the nonerased
supplies. The query on B selects
the default hole for the same
reason. Hence at every required
W reading the specified unary is
obtained. If W passes, all U
memberships are then also valid.
For a shared W,U reading the
dispatch is the very same unary,
so the passing requirement below
g is met. The U-only case uses
the explicit choice for B, with
no inference from a probe that
might have stopped at an erased g.
This proves the before hit and
completes the induction of
section 2 through the new scan.

## 5. The new finite rule

For every ordinary entry either
leave a gap as before, or use the
dispatch for that gap. In the
latter case create one name for
each placement and the initial
one, and optionally the U-only
one. An unused name has no
ordered reading. At a first
emission read just the name of
that placement, or the initial
one at an empty probe. This
gives a single parent for each
new gap with any ordered readers.
The number of names is bounded
by the original number of gaps
times the placement bound plus
two per gap. The construction
uses no additional marks.

The comparison and assignment
of names in section 4 use only
the bounded entry, including its
ordered tracks, whole index lists
and U memberships. The probe
**terms** can wait until printing.
Each can then use the already
constructed expression of the
child. No representative of that
expression has to occur among
the finite data of a state.

The [prefix requirement](shared_positions.md#prefix-condition)
is preserved. On a shortened
stoppable track no earlier first
emission can change. A later
reading of w can disappear, so
the old query is still available
on the smaller set of required
ordered readings. Neither member
of a before pair may be clipped.
In particular no U-only requirement
appears as a result of shortening.
Keep the same choices and even
the unused new names. Permit a
dispatch also if a previously
necessary one now has just one
parent. If using an undivided
gap, restricting its readers can
only preserve the single-parent
condition.

There is a small point about the
test on placements. If reader
data for an index are thinned,
retain the individual first
placement of that index on
**every** ordered track, even
when the same slot is selected
at a different place elsewhere.
Retain the other placements for
sets and bits as in the
[original payment rule](bounded_choices.md#placing-indices-and-paying-marks).
The positions of the retained
placements are the only ones
that need distinct hole numbers
in the two probes. A query that
knows just the index s and not
the placement j could not make
this distinction.

### Coverage including the private guard

Start with the concrete calculation
of the [original coverage proof](bounded_choices.md#6-decision-and-return-bound)
before imposing the single-parent
test. At a divided gap give each
new name its **same original
filling**. This recovers the old
readings by identifying the names.
No new choice has to be made
by the written solution. It is
the printing proof, not this
identification, which allows
independent fillings in a newly
found schedule.

For precision, consider a private
gap immediately before a mark.
The mark stays one name. The
gap can now have several names
in different words. Give them
all the same extra diagonal at
the variable of the mark. Until
that variable is paid the following
properties hold.

1. Every reading of the mark
   on a word has one of these
   gap copies immediately before
   its first occurrence. Other
   such copies on the word can
   be later.
2. If any copy occurs on a word,
   the mark occurs on that word.
   On each set the mark occurs
   precisely when at least one
   such copy occurs.

At birth these properties follow
from the common occurrence of
the triple in [the earlier
proof](bounded_choices.md#representations-and-guards).
Before payment these copies are
unselected. Copying a prefix
through a scan stop preserves
both assertions. At a join of
lists, the first contributing
item with a mark contains the
immediately preceding copy.
That copy cannot have appeared
in an earlier item, since the
mark would already occur there
by 2. No copy in a later item
can precede this one. At a
union of sets use 2 directly.
For optional cuts keep the
whole first guard and mark
together, as before. The later
copies already repeat their
assigned letter. A private empty
following gap can likewise be
divided, taking the first one
after the mark for these cuts.
There is no need to give a
later copy a new selectable
reading on a different track.

Thus at payment the union of the
copies meets precisely the old
bit requirements of the mark,
and its first comparisons are
available. More generally when
one older gap was divided and a
future slot occurs in its filling,
all its identical copies can be
used for that slot in coverage.
At every step keep the first
placements and the witnesses
for sets and bits, as usual.
On an individual output word
a new extra occurrence of a
filled gap after a join repeats
the same filling, so it cannot
supply a new first index ahead
of the earlier occurrence.
To see the compatibility through
several operations, keep each
unbound gap's residual words
with their intended identical
fillings. One may do all equal
subdivisions before thinning,
using free splits. A piece
merged by omitting a redundant
placement can then be split
again. Repeated copies on a
word before taking first readings
keep the same value for **every**
assignment to the remaining
concrete older letters. At a
support test their union gives
the same incidence. At a dark
cut one can take the prefix
recovering the indicated filled
word, including its extra copies
of letters already read. This is
also a direct induction using
the concrete older names in
the previous proof.

We have verified the old coverage
with the new names, and the
inductive invariant verified
printing with separate fillings.
All the [finite termination
and counting arguments](word_joins.md#4-decision)
therefore apply. In particular
[the sufficient count](bounded_choices.md#6-decision-and-return-bound)
is computable for this larger
test.

## 6. More queries when some readings are only under g

Here is a stronger finite test in place
of the two-hole query of section 1.
Work on a finite set of rows O ∪ B
for one w. Use fresh result holes
for the placements, the initial
emission and an optional default.

* On O prescribe the result of
  section 4. On each row in B
  prescribe **any one** result,
  independently of the other rows.
  Use that same result to record
  this membership in U.
* Supply the dark globals. Add a
  formal first-order variable for
  each minus or plus probe, with
  arguments e and all its d's. On O
  give it the projection in the
  table of section 3. On B, at an
  index s in the ordered input list
  ρ give **both** variables the
  projection for its first placement
  j. At all other indices on B
  give them constant miss.
* Optionally give a formal for
  each **fresh** mark. On O give
  its intended projection if read
  strictly before w in W. On B give
  its intended projection if in
  W or U. Otherwise give constant
  miss. Use a fixed profile in this
  test, as in choosing the mark
  in the side. Do not take an
  arbitrary old mark from the
  unbounded layout.

Ask for one term over these inputs,
b and the result holes selecting
the prescribed result. This is a
finite [projection test](cuts.md#1-a-fixed-finite-family-of-global-tests).
Equivalently use the globals'
binary query columns and the
specified first-order columns.
On a group of rows with more
than one required answer, try a
column that projects everywhere
in the group and separates it
into smaller groups. Recur on
those groups. If none works,
and all columns that project on
the group are constant in their
**choice**, a selector cannot
exist. To see this, fix all
unanimous projections, replace
the remaining first-order variables
by constants returning distinct
names, and leave the result holes
free. If the new heads differ
there is a separating global
query by identifying the names
and holes with two ground holes.
A b head contradicts success.
A common result hole cannot
meet the different requirements.
A common remaining variable has
a miss somewhere, again impossible.
These are precisely the dark cases
of the cited test.

This finite condition includes
the one of section 1. The old
selector followed by the tree
of section 4 supplies a term.
It is also stable on restriction
to fewer observed rows. Before
rows cannot be shortened. For a
retained inside reading on O,
an index which has disappeared
was later than the event, so its
answer is still e. There is no
need to demand a later placement
in order to execute a query.

### Justification

Use the resulting term with the
probe variables replaced by the
actual queries abstracted over
their holes, and the fresh mark
parameters restored. The comparison
on O is as in section 4. An
unpromised column always has a
valid lower value, namely miss.

On a row in B the only time w
matters is when the outer word
passes and a hit is required
through U. The entire ordered
list passes. At each s of ρ,
the minus and plus cuts then
both give dⱼ, since w does
not occur on this outer word
and all old pieces and fresh
marks on the word pass. This
uses the proof of section 3 on
the shift, including different
d's at different placements.
A fresh mark in U also passes
in the required transmission.
These claims refer to the
readings of the **new display**
under its site assignment.
They are independent of whether
some other dispatch works. Thus
on the shift every formal gets
at least its promised value.
Substituting p for the selected
result and b for the others gives
a hit. The same ground-head
argument forces that result to
be returned before. This also
explains why using an unpromised
column as a test for **failure**
would not be sound.

Everything is finite except the
term printed to realize a probe,
which is only constructed along a
successful finite schedule. The
one-parent analysis and the proof
of section 5 apply unchanged,
allowing U memberships on any
of the new names.

## 7. Typed examples

Use two binary slots f,r and a
unary slot u. Write L,R for the
binary projections, D for the
unary constant b and `K z = λv.z`.
Throughout use the [double
call](choice_words.md#the-expression)
with intended first arms and

```text
Y c = c L (λx x′. c R R (K x)) D .
```

### Two placements of the same slot

Use `A = λf r u.w b`. The child has
an older binary choice x and a
ground endpoint z. Number f's
placement 0 and r's placements
1 and 2. At r's two places use
`rᵢ v = r v b`.

```text
M f r u = f (x (r₁ (r₂ z)) (r₂ (r₁ z))) b .
```

Use the same formal rᵢ for the
two uses at place i. When x
projects left or right, the
first r is at 1 or 2 respectively.
For f the two probes give d₀.
For r the answers are d₁,e or
d₂,e. The repeated r has not
confused the test. At w put
the selector of section 4,
using the plus query in each
arm of the minus query for r.
The open answers are `w₁ b`
and `w₂ b`, although the same
y was used. This deals also
with the [crossing](bounded_choices.md#one-site-from-different-places)
where just the chosen r placement
was present on each track.

### A miss under g and an earlier answer

Now use `A f r u = w (f b (u b))`.
Take a global a of type `S → o` and
consider

```text
N f r u = f (a (λv.r v b)) b .
```

With `a k = k z` the open answer
is `w⁶ z`, with `a = g` it is
`g (λv.w⁶ v)`. Powers here count
literal copies in the normal
form. On the first input r gives
the pair d,e. On the shift of the
second, both r probes give b.
Yet w is required in U. For f
both give its placement on both
inputs.

For a use of section 6 take
`x (N₁ f r u) (N₂ f r u)`
with the f and r placements in
the two copies numbered separately.
Again x is an older choice, with
a left or a right reading. Consider
both choices on both inputs for a.
On the two ordered readings the
event is at different r placements.
On the other two readings w is
only required under g. Take z = b
when darkening. The globals Y,a,b
alone cannot give the selector of
section 1. In the dark case for
`a = g` the a supply is the constant
at b. It is below the other a in
the inside comparison. If a query
selected the second hole on this
input it would still hit on b,p
on the other, contrary to selecting
the first hole there.

Use just the **minus probe for f**.
It determines which r placement
to use on the two ordered inputs.
On each U-only input it returns one
of these very same answers. Giving
that w copy the corresponding U
membership works. After this change
the open answers are exactly the
above forms with the six occurrences
all of w₁ or all of w₂. The different
placements are old sites filled by
the index, even when their reader
lists came from different children.
These are controls on steps. They
do not assert that all closed terms
at some input have to use these
particular steps.

### Reproduction and remaining issue

Run `python3 -B locate_site.py`
in this directory. The [script](locate_site.py)
uses the [typed normalizer](../check.py)
and the [double call](choice_words.py),
including both full and weakened
probes. It checks sixteen cuts in
the first example, both open
dispatches and 54 assignments to
the old choice and new unaries.
It checks the four open readings
and sixteen probes at N, then
four open results and eight earlier
probes on the two copies of N.
No bounded search here tests the
whole decision procedure.

The stronger test can still lack
an answer if the ordered readings
separate only **after** some U-only
row loses access to the probes.
This is a limitation of this test,
not a negative instance of matching.
The Exit condition is a separate
restriction on the reduction to
these words.
