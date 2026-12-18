# Separating two positions by calling the operation again

**A computable bound for a further class at J.**
The [example without a selector](integer_joins.md#7-a-placement-the-selector-cannot-handle)
can actually be printed with two independently usable
gaps. Two extra uses of the operation suffice.
They share an earlier slot and disagree about where
to use a later one. We give a finite test which
also permits **arbitrarily many** extra calls.
The example is not the proof of termination.

This result for [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9)
is an ordinary mathematical argument for review.
The test applies to a whole input when it succeeds
on all the required entries. [Three tests](two_orders.md) show that
the local division can fail, even with an
unbounded number of extra calls.

## 1. The bound

Use [the same setting and finite preparation](bounded_choices.md#1-lists-holes-and-observations).
There is one atom o of order one, with arrow order
the larger of one plus the domain order and the range
order. Use long forms modulo αβη and simultaneous
capture-free substitution. Write

```text
S = o → o          I = λv:o.v          J = λg:(S → o).g I .
```

J has order four. Allow unknowns of order at most
five and repeated occurrences. On a prepared list
seek one ground body over the given parameters
and a spare b. Before it must give `g I`. Inside
it must give the pin p. It has no access to g or
p as primitives. Include the shift of a before
input to inside by erasing g. Use the [spare,
open and pure conventions](uniform.md#1-scope-and-the-spare),
including the original inhabitation check in
the pure case.

Use the [tree and Exit hypothesis](bounded_choices.md#2-the-finite-tree-of-operations).
Keep the bounded operations, including all
joins, unchanged. In each ordinary entry that
has to be covered use any of

1. the [single-parent rule](bounded_choices.md#the-input-test),
2. the [selector rule](locate_site.md#5-the-new-finite-rule), or
3. the local test in sections 2–4 below.

**Theorem.** If these input tests pass there
is a computable sufficient bound on simultaneous
local returns. There is no restriction on where
a mark lies in a list of emissions. There can
be arbitrary orders at a trigger and new names
when a track stops.

### Why a smaller synthesis problem helps

An ordinary step looks at a bounded number
of places in the body so far. Record that body
as a parameter which can be called at all
those places at once. This parameter can take
**full first-order functions**. For example
a function with five arms has order two, and
a parameter taking such functions has order
three. None of its arguments bind branching
slots. This last fact allows the
[unary-interface decision](colours.md#6-the-finite-calculation)
in the local test. That decision uses the earlier
argument at a common erasure, the calculation
for pairs and the inside procedure based on
Padovani's cellularization. It does not use
the bound proved here.

Also provide a version of the parameter
already enclosed in the original operation.
This retains the ability of the actual call
to bind a branching variable and use its
different arms. Other uses of that operation
can take **unary** callbacks. All these
parameters come with implementations. The
finite decision asks for one expression in
them with prescribed positive tests.

## 2. Desired behaviour

The [ordered scans](bounded_choices.md#5-scans-and-the-second-finite-test)
have one W track per colour and a set U on each
before colour. Read W as a word, from the outside
in. The displays are `W (g (λv.U v))` before and
W on b or p inside. The shift uses W on b.
A letter is I or a constant. A mark for a split
of arity n has a direction d on this colour.
With underlying unary letter u its test value is

```text
λz₁ … zₙ. u z_d .
```

Its printed parameter has all n arms. An
optional gap instead takes just a unary letter.
There may be many readings of one name but on
one word retain only its first. A set checks
transmission. Each name can carry bits recording
past implications on transmission.

Fix one ordinary entry. We know the operation,
its auxiliary sides and all their new gap and
mark names. We know also a bounded selection of
old gaps, with their readers, bits and set
memberships. They receive a bounded list of
individual **placements**. At placement j the
index is `s(j)`. These are the original indices,
including any repeats. Use the original
[bit and payment tests](bounded_choices.md#placing-indices-and-paying-marks)
on this input. They authorize any number of old
marks to be paid. We need neither their number
nor a list of their identities.

Use the original ordinary output as follows.

* Mark the initial insertion and the insertion
  at each placement. Keep the old intervening
  pieces in order and the original stopping
  position, if any. Include the list of new
  names in order at every insertion. Use
  initial and placement insertions also on
  tracks which stop. Keep the full sets U
  of the before calculation. Retain contributions
  from an inner test even when W has already
  made that same letter a requirement.
* Keep each new mark as one name. **Divide**
  each new optional gap w into copies. At
  each first emission of w in W use a copy
  owned by that placement, or one initial
  copy for an initial reading. Different
  copies are distinct parameters. Thus each
  has only one parent on its ordered readers.
  Allow an extra copy confined to sets.
  In each U containing w put a nonempty
  subset of the copies. Do not put them
  in other sets. An entirely unused gap
  can keep an invisible copy.
* An optional enlargement allows additional
  readings of copies **after** the first
  such reading in a W, at retained insertions
  of their own respective parents. Keep at
  most one reading per copy per W. Within
  an insertion choose the order so that
  identifying the copies and dropping
  repetitions recovers the old list. In
  particular keep the first guard and its
  mark adjacent. To avoid questions about
  cuts, allow these extra readings only for
  ordinary gaps outside private triples.
  Use no more than one copy per placement,
  one initial and one for sets, per old w.

Call these divided outputs. There are only
finitely many. They use independent values
for the copies in the **test**, even though
the coverage proof can give all copies of w
one common value. Labels for new gaps have
no historical bits. All extra sites included
in the finite output count towards the
degree bound in the [block test](separate_payments.md#4-a-finite-block-test).

### What must be tested under shortening

On every stoppable inside track also test
all possible prefixes of the input selection.
Copy unchanged the divided outputs through
each retained placement, including an earlier
stop if there was one. Use b for an end weakened
by shortening. Keep the same choice on protected
tracks, on before pairs and on sets. Retain
the same parameters even for invisible
names. No hypothesis of a private guard
still being intact at a later cut enters
this test.

The old portions of one track between the
selected placements, including the ends and
residual pieces, can have unbounded length.
Use one unary variable per portion, also
allowing the identity value. This means
one per interval between successive individual
placements, before the first and after the
last. It includes the composition of **all**
old letters there except old marks being
paid. They are removed below. For U use a
single transmission test for all intervening
old contributions. Inside a test of one before
pair these variables need not reflect any
sharing of names between the two words.
Indeed the U test with W passing requires
that all the U letters transmit, regardless
of order or sharing. Use, for example, one
additional unary for U. Subdivide the last
portion on a shortened track at the actual
cut, using just its retained part.

These variables are **data, not parameters
one can use in an expression**. The choice
of their values is part of the input to a
test. They carry the word and set data of
a possibly very large child without giving
the new term the right to name an occurrence
in an unselected part.

## 3. The available parameters

We use [the denotable comparisons](rows.md#1-terms-and-levels).
An observation is preservation of a hit,
including the shift, on any assignment of
denotable arguments. Term formation preserves
the comparison. We describe lower values
supplied to the synthesis problem and
expressions that realize at least these
values in printing. Use the existing placement
and support invariant in [the probe proof](locate_site.md#2-what-must-be-shared).

For each index s write `Bₙ = oⁿ → o` for
the type at which it pays a split. Include
unary slots as n = 1. Use the profile hₛ
of this entry. At an arbitrary argument
`Xₛ : Bₙ` put

```text
aₛ z = Xₛ b … b z b … b         (z in arm hₛ).
```

The lower choice at a paid mark is
`λz₁ … zₙ. aₛ z_{hₛ}`, and the lower
unary at the ordinary placement is aₛ.
Both are valid lower bounds for the full
argument and its diagonal respectively.
They work even when Xₛ is a projection
in another direction. Indeed in that case
the lower operation gives b.

### The child as a parameter K

K takes the whole tuple of Xₛ. Provide
additional unary inputs called ports.
Use one per nonempty subset of placements
such that the union of their historical
bits satisfies every left-to-right
requirement for an inserted index. In
detail, if the union has the left bit
it must have the right bit of that pair.
Include singleton subsets when there are
no relevant bits. Allow both a preceding
and a following port for each such subset.
Put all the preceding ports belonging to j
just before aₛ at j, and all the following
ports belonging to j just after it.
Fix the orders once. One can try all these
finite orders. The same port has one value
at all its placements.

The data of K on an input are the child
display with the old portions in section 2,
the indicated port and index letters in
place, and **no** old paid marks. In the
set U use all the port memberships of
the placements, with one copy per port
sufficient. No new names of the operation
have yet been inserted. This gives a term
representing the value of K, by abstraction
over the displayed arguments. On an inside
colour give the child its indicated endpoint
and on a before colour use its pair. A
shift uses the indicated erased value.
The type of K has order at most three.

**Implementation lemma.** On every admissible
assignment of the remaining old sites the
child expression, with the additions below,
dominates this K at the corresponding old
portion values. The same printed expression
works regardless of the assignments.

**Proof.** At a placement use the ports and
the full diagonal `Xₛ z … z`. At a paid
mark use Xₛ itself. Use the same assignment
at every copy in the expression of the
child, with fresh binders. To apply the
child invariant, give these occurrences their
lower values above. If all the old sites
bearing a right bit pass, then so do their
residuals, unpaid marks and each inserted
factor at these sites. By the remaining
support implication, the corresponding left
residuals and unpaid marks pass. Every port
on a left site also occurs on a right site
by the subset requirement. Each index at a
left site has a right placement by the
original union test, also when the left use
is a paid mark. Thus all factors on left
sites pass, and the old implication holds.
This argument works before and on shifting.

At any one assignment to the arguments of
K, removing a paid mark does not change
the hit. On every W reading it has a
strictly earlier placement with the same
aₛ. On U the index is already required.
If an intervening port is a constant
the argument still works. When aₛ
passes the paid occurrence passes, and
when it is constant the first placement
or an earlier constant already decides.
The ordered calculation therefore uses
the old portions exactly as stated.
For U, when transmission matters, all
factors must pass. Abstraction is valid
because this was proved at all the
arguments, also inside at a shift.
Restoring full arguments and diagonals
only improves the comparison. This proves
the lemma.

### One call already applied to the child

Let E be the operator of the original
entry, in the lower calculation with
the usual darkening. Use an argument
of type S for **each original new
optional site**. Its new marks have
their indicated directions and the
unary values of the mark tests.
Use the same free mark parameters in
each implementation.

Give a second parameter K₀. It takes
those optional site arguments and all
the port arguments of K. It runs E
on K with its Xₛ supplied by this very
call, and those port values. At the
lower level this means the ordinary
unary scan with supplied unaries aₛ
and the additional ports. One can
equivalently use the explicit
[double call](choice_words.md#the-expression)
with the full supplied Xₛ sent to
the lower K, which already uses the
designated arm. Unary operations
require no such change of arity.
K₀ has order at most three. Its
implementation is the same call on
the actual K, with all the original
choices internal to the call.
The implementation lemma holds at
**each** argument to K, so it applies
also when E invokes the child again
inside the arguments of a previous
invocation. The comparisons at
new mark sites are those of the
[original operator](bounded_choices.md#2-the-finite-tree-of-operations).

Finally provide E on its own, taking
the optional site arguments and a
callback of type `Sᵏ → o`. This time
implement a slot of a branching call
by its diagonal at the callback.
It dominates aₛ at every assignment.
This parameter has order at most four
and its callback binds only unary
variables. This explains the difference
between using E alone and using K₀.
Replacing all the paid choices of K₀
by diagonals in printing would in
general lose the prescribed arms.

## 4. The local test and its use in a decision

For one divided output take the following
finite set of tests. On each track, including
each shortened case, assign **all** choices
of identity, constant miss and constant hit
to the old portion variables and to the new
gap copies and mark letters. For a before
colour use the pair and also test its shift.
On the shift allow all inside assignments to
the letters. A choice of the endpoint on an
inside track is also included as required by
the interval. Protected passes retain their
input endpoint. Where the permitted endpoint
weakening is used take b. One may test both
endpoints wherever the scan passes and the
law is desired for either input.

Calculate the divided display. Require a hit
from one common ground expression on every
test where the display hits. The available
parameters are

* K, K₀ and E with the input values above,
* one unary per new gap copy and one full
  first-order parameter per new mark, given
  the corresponding test values,
* the spare b and, optionally, any of the
  current globals already having only unary
  or ground slots in their callbacks, at
  their prescribed lower supplies.

Do not supply the test's p or g to the
expression. The parameters of the test are
given by finite terms over the proper level's
symbols. In particular the old portion
variables are instantiated inside K and K₀.
A change of these variables gives a new
test of **the same expression**. There is
no requirement to count the occurrences of
K, K₀ or E in that expression. Ground tests
before and inside are exactly the input of
the [unary-interface theorem](colours.md).
All order-three parameters meet its type
test, and in order four only unary and
ground slots are present. The problem is
therefore decidable. On success one can
recover an expression, also by enumeration
using normalization after a positive decision.
Use this entry if at least one divided
output passes.

**Soundness.** Substitute the implementations
in the expression without capture. A parameter
can be duplicated or ignored, including K₀.
It carries the whole printed child with it,
using the **same** old site parameters. It
is not a pointer to an evaluated argument.
Given later actual assignments satisfying
the old support implications, choose for
each portion its actual composite letter.
For U one can use any order and keep
repetitions. A shift is covered by the
inside tests. Substitute the actual new
parameters at their indicated values.
There is a test for every promised hit.
The implementation lemma and the term
property now give this hit of the actual
expression. Every payment inside K has
used one full variable consistently.
Duplication of K under different arguments
is allowed by the pointwise comparison at
its function type. There is no requirement
to supply a witness to a paid split outside
the scope of its binding. Even if K is
unused its promised behaviour was a valid
lower bound. This proves the invariant
for the output.

**Coverage and termination.** Start with
the schedule obtained from an actual
solution in [the earlier proof](bounded_choices.md#6-decision-and-return-bound).
Apply this local replacement when chosen.
Give every copy of w the original filling.
On each W first appearances return exactly
the old word and on U the union gives the
old set. The output marks keep their
types and directions. The private guard
copies work as in [the divided-guard proof](locate_site.md#coverage-including-the-private-guard).
Each first mark has a first guard just
before it, and there is no reading of a
guard without a mark. Use the original
extra diagonal at every copy of the guard.
The copies can be retained separately in
the further argument. When a later scan
needs an index in a common filling,
insert it in the identical words, then
thin to the first readings and witnesses
of memberships and bits. At a join,
a later appearance of the identical filling
cannot take an earlier first position from
the first copy. At a support test its union
of readings gives the same incidence.
An optional cut can be taken through the
required filled prefix, keeping whole
unpaid triples. A private postgap is
empty in coverage. Thus the same coverage
argument applies after any number of these
replacements.

The search stores just the finite entry
and the divided output. On an input
shortened to a prefix it can keep its
certificate and original finite choice
of placements, even on gaps now without
readers. Every test needed then was
included. Equivalently include all
the restrictions of a certified table
as separate rules, with the original
choice as part of their label. The
rules still have the [prefix property](shared_positions.md#prefix-condition).
The old payment test is unchanged and
monotone under loss of readers. Each
new gap of the divided table has one
parent or is initial. Thus the [decision
through joins](word_joins.md#4-decision)
and [original counting proof](bounded_choices.md#6-decision-and-return-bound)
apply. The test need not decide which
divided table would be best for the
eventual whole input.

In particular, on rejection use zero.
On acceptance print a term and recover
the original long answer, or enumerate
to a verified witness. With Q original
requests, M ≥ 1 bounding the child
tests from one row in an [original
move](tokens.md) and e the maximum
ground head count on a branch of that
answer, `Q Mᵉ` suffices by induction
on depth. These are computable on the
given list. Take the corresponding
finite sums and maxima for preparation.
The bound counts the restored term,
including the expansion of the
auxiliary parameters.

## 5. Several positions at one slot

We give the implementations on a family of
entries, without running the synthesis decision.
Use [the operation of the mixed example](integer_joins.md#7-a-placement-the-selector-cannot-handle),
calling the binary slots f,r and the unary
slot u. Use L,R for the binary projections,
D for `λx.b` and `Kc x = λz.x` with z fresh.
On all relevant dark tuples take

```text
Y c       = c L (λx x′. c R R (Kc x)) D
A f r u   = w (f b (u b)).
```

E is the double call with auxiliary A and
both designated arms left. There is one fresh
optional gap w. Consider entries using just
indices f,r, with arbitrarily many ordered
tracks and sets. Write rⱼ for a placement
of r. Assume the post-port for each individual
rⱼ is permitted. One post-port on **all**
placements of f is automatically permitted
when f is used, by the union rule.

Here is the lower table. The outer probe
ends at a fresh ground z. In the last column
test r under g with the indicated outer
prefix. Other occurrences of w before g
can be left on the outside.

| first indices | outer result | inner test at r |
| --- | --- | --- |
| empty | z | fails |
| f | z | `g (λv.w⁶ v)` |
| f r | `w⁶ z` | `w⁶ (g (λv.w⁶ v))` |
| r or r f | b | fails |

At a passing outer list, f alone under g
transmits without new letters there.
These are finite β calculations. One can
also obtain the exponent in the third row
by evaluating the two nested calls with
the [displayed X](choice_words.md#the-expression).
A mismatch at f introduced by the recursive
call from r invokes the side probe. Keeping
a fresh w in the normal form gives six
readings. Only its first matters for the
table. The [script](local_calls.py) checks
all the displayed normalizations and the
ones with the full diagonal.

Give each rⱼ its own new wⱼ. The term is
as follows.

1. Take K₀ with the original optional w
   set to I. Use a following port at all f
   placements and one after each rⱼ.
2. Enclose K₀ in one extra E for each j.
   In that E use wⱼ for w. Call its two
   relevant unary arguments fⱼ and r′ⱼ.
   Rename all binders apart.
3. Pass to the f port the composition of
   all fⱼ in order, and to the j-th r port
   the single r′ⱼ. Give I to unused ports.
   An absent f needs no port. Thus every
   argument refers to a variable bound
   outside K₀.

The order of nesting can be any fixed order.
For a derivation, read the core first,
treating all port arguments as free unary
letters. On a track starting with r it stops
without any emission. This case is allowed
on inside tracks only and no r port
survives that stop. Every outer E then
passes the empty list and copies this
result. On every other track the core
retains the old portions and port letters
in order, since its own w is I. It still
pays exactly the old choices. A before
track with no f in W cannot use r in U
by the table. All other retained ports
on U remain as indicated.

In an extra E for j, the ordered track
has an r′ⱼ exactly at its own placement
when it survived. In this case it has
the fⱼ prefix, so it emits wⱼ right there.
With just fⱼ or neither index in the
ordered list it makes no ordered emission.
Its set use of r′ⱼ, when needed, has fⱼ
in W and therefore transmits with cost
wⱼ. Other old letters are unchanged.
Every other E regards this wⱼ as an old
letter. This proves the assertion by
induction. In U one can retain redundant
memberships for w if the r test uses it
even when W already sees w. Do the same
for the corresponding wⱼ in the divided
output, as permitted by the [set rule](bounded_choices.md#reading-the-operator).

The same argument works at every shortened
prefix. After identifying the wⱼ's, the
first ordered w is at the first r when
f was earlier. Additional copies have
appeared only later. On U their union
recovers the original membership.
Thus this is a positive local test
including when several r placements occur
on a single track in different orders on
different inputs.

### A small instance

Take two r placements and a parameter
`a : S → S → o`. The child has f at the
outside and the two r placements in

```text
a (λv.r₁ v b) (λv.r₂ v b).
```

Use `a k l = k p` or `l p` inside and
`a k l = g k` before. After the three calls
the results are

```text
w₁⁶ p          w₂⁶ p          g (λv.w₁⁶ v).
```

For `a k l = g l` the last one uses w₂.
These are actual open readings, before
dropping repeats. The corresponding
[selector test fails](integer_joins.md#7-a-placement-the-selector-cannot-handle).
In this construction we never have to
report a placement number from the
inside of a g on its erasure.

### Checks and limits

Run `python3 -B local_calls.py`. The
[program](local_calls.py) uses the
[typed normalizer](../check.py). It
checks 60 probes, eight open results
of the three calls and 116 further
open placements with old letters,
prefixes and a paid choice. The
off-profile arms of the full diagonal
can improve a stop. The test checks
that improvement separately. There are
15,744 passing bit cases and 16
excluded subset choices with a witness
to the failure of support transfer.

No decision procedure for arbitrary
expressions is run by these tests.
The family calculation concerns entries,
not a restriction to particular witness
trees. It does not show all possible
entries for the displayed Y admit
division, for example with other side
terms or other directions. Nor does it
prove that every step of a general input
can use one of sections 1–4's tests.
The Exit condition remains a separate
issue.
