# Backwards through joins of words

**Ordinary lemma for [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).**
Consider [the interval decision](shared_positions.md).
A bounded step between intervals can use
the same child's word several times. A
later payment can have to obey constraints
made long before that step. We show how to
pass both through the backwards calculation.

* One track per **whole** word suffices.
  After concatenating child words take
  first occurrences by name. The test
  for a surviving name looks at the first
  child list containing it. This matters
  for a child used more than once.
* A bounded join can change the class
  of layouts. We give an effective
  well-quasi-order after any bounded
  number of such changes. In particular
  new gaps in one exceptional scan can
  have several different parents.
* At a join use a single common tuple
  for all marks. Auxiliary positions
  witnessing a test for one mark can
  be in **other children**. Pass only
  finitely many extra existential tests
  to these children.

In this note positions are names in lists.
There is no supposition that every position
test describes a lambda term. The application
must justify its rules in both directions.

## 1. Problem and data

Use a finite tree of operations. Compute
from the leaves to the root. A configuration
at a vertex consists of a layout of gaps
on finitely many tracks, and a finite set
of outstanding marks. Each name occurs
at most once per track. Labels, including
those of names with no readers, range
over finite sets. A name belongs to just
one input configuration at a given join.
Renaming makes the inputs disjoint.
Sharing of a name **within** an input is
preserved everywhere.

There are three sorts of vertices.

1. A leaf provides one of a finite list
   of configurations.
2. An interval performs arbitrarily many
   of the [steps with deadlines](shared_positions.md#1-the-problem)
   on one configuration, satisfying the
   conditions there. In particular all
   new free gaps have one parent or
   appear at the front. Repetition is
   unrestricted.
3. A bounded step takes one or more
   inputs. Use either operation below,
   including a fixed finite choice
   among them. The number of these
   vertices, unlike the number of
   calls in an interval, is bounded.

The question is existence of a result
passing a finite [test with common positions](shared_positions.md#2-finite-tests-with-common-positions)
at the root. For instance require no
marks and ignore the remaining gaps.
A finite disjunction of such problems
is allowed.

### Join by lists

Specify each output word by a finite
list of input tracks and fresh names.
Concatenate in that order, keeping just
the **first** appearance of each name
per output track. An input track can be
omitted, repeated or used for several
outputs. An old name may thus acquire
several new readers or lose all of
them. Keep the name even with no
readers. Every fresh name has fixed
kind and label. One can specify one
new mark with several positions by
the same list rule.

Permit a finite update of each old
label depending on its input number
and reader set. In particular a set
of tags on a name can grow according
to which input lists contain it.
The intended use is to record membership
in unions of supports. A support is
the set of names read in a word.

For marks we allow a finite relation
of weakening on labels in addition
to moving any deadline later and
removing readings. Use a preorder,
that is, a reflexive, transitive
relation. Require that the label
update of a mark whose label weakens
and which loses any readers gives a
weakening of the old output label.
Here “old output label” means the
one obtained for this mark without
the change. For example dropping
some previously required tags and
acquiring a subset of the new tags
is a weakening. No change to the
other names is allowed on account
of one old mark.

### One exceptional scan

Use one bounded selection of gaps,
as in [the rules for a table](separate_payments.md#an-operation),
on a single input. Allow the ordinary
cuts from stops, and initial emissions.
There is **no** single-parent condition
on new names. The entry depends on
only the finite selection, its labels,
supports, placements and orders. Use
formal places for all unselected
occurrences as in a scan. On each
track, copy unselected gaps and unpaid
old marks in their order until any
stop. Keep their names on the retained
tracks and keep even names losing all
readers. Do not branch on any
unselected data. The number of new
names and pieces is bounded. Any
tests on labels of selected gaps are
allowed. Keep old labels on unselected
names and on old marks that remain.

An old mark may be paid by this step
by a test on its own data relative
to the selection, independent of all
other marks. Payment must remain
possible when the mark's deadlines
move later, it loses readings or its
label is weakened. As before the new
marks have to wait until another step.
Here an exceptional scan is used only
once. We do not require permission to
repeat it, or a prefix condition on
how the table was chosen.

### Label conventions

If labels can weaken, impose the
corresponding extra monotonicity on
payment tests in intervals and on
the single-mark test at the root as
well. The [backwards proof](shared_positions.md#4-the-calculation-with-d-fixed)
applies unchanged. The same run
can be used with a weakened mark.
The mark is never consulted except
for its own payment and the final
test on it. In the copy argument
fresh marks keep their full labels.
For finite patterns one can check
all label weakenings explicitly.

Sections 7 and 8 also remove the rank
restriction on labels of new gaps and
allow some lists to be carried as sets.

**Theorem.** This existence problem
is decidable. In a positive case
a finite producing tree with its
schedules can be found effectively.

Two proofs are needed. A bounded
join can destroy the particular
tree layout used for a single
interval. Also, deciding the
existence of an accepting input
in each child independently can
ignore a common choice needed at
the join. We address them in turn.

## 2. Layouts after bounded changes

Here is an elementary closure argument.
Use **coloured** well-quasi-ordering as
the induction hypothesis. Attach a colour
from any well-quasi-ordered set to every
gap, in addition to its ordinary finite
label and support. In an embedding require
each colour to increase weakly. Every
infinite sequence of layouts must still
contain an earlier one embedding in a
later one. Only the assertion about
infinite sequences uses these general
colours. All decisions below use just
finite labels.

Start with the [bounded-degree trees](separate_payments.md#4-a-finite-block-test)
on any fixed finite set of tracks,
including the empty layout. Use the
given degree or increase it for the
largest initial layout or ordinary
block needed. The proof there works
with colours. In the minimal bad
sequence argument the subsequence
of leaves now has an increasing
pair by hypothesis on the colours.
In each internal node case use the
finite product as before. The proof
also works with empty supports.

Maintain an ambient class at each
vertex, independent of where the
marks happen to lie. We require
membership decidable, closure under
deleting gaps or removing any of
their readings, and the coloured
property. Here are two ways to build
the next class.

### A finite change of orders

Use a bounded disjoint union of
input layouts from the given classes.
Allow a bounded number of extra
singleton names. Give every name
finite data, including its proposed
new label and readers. On a new
track decide the order of two
different names present by a fixed
finite function of

* their input numbers and finite
  data, and
* their old pairwise comparisons
  in that input, when in the same
  input.

Use the same function for all
pairs, including which name of
the pair is the first argument.
Insist on a strict total order
where used. We may take a finite
union over functions and data
alphabets. This is an **overestimate**
of possible layouts. It does not
permit any extra moves in the
decision. Include afterwards
arbitrary restrictions of the
output readers. Let the finite
data remember the original ones
when used in comparisons.

For a join, the data of a name
determine which item of the output
list first supplies it. Compare
these list indices. At a tie use
the old track order. Fresh names
can be extra singletons. This
exactly includes the required
layouts. In particular two orders
of the names supplied by different
tracks of one child are not
assumed independent.

For an exceptional scan remove
the bounded selection from the old
input, and include the old pieces
and new names in the extra list.
For every remaining gap its old
order versus another such gap is
unchanged on every retained track.
Its comparisons to the bounded
list of extra names can all be
put in the finite data. Thus even
a new gap read at two unrelated
places causes no difficulty here.

Membership in this class is
decidable. The input and extra
names used are just the proposed
output names, after partition
and relabelling. Enumerate these
possibilities, old orders and
finite data. Closure under deletion
uses deletion in the input, since
the remaining comparisons are
pairwise. Here and below an extra
name deleted need not be supplied
again. We allow **at most** the
specified number. For coloured
well-quasi-ordering take a fixed
choice of function in an infinite
subsequence, with the same numbers
of inputs and extra names. Include
the finite data together with the
proposed colours of the output as
colours on the inputs. Use the
product of the coloured orders there.
An increasing pair has embeddings
whose union preserves the compared
data and orders, as required.

### Allow further ordinary expansions

Take any layout in the last class.
At each gap substitute a nonempty
bounded-degree tree on a subset of
its readers, allowing leaves with
individual subsets, or even no
readers. Here and below such a tree
is one of the original ordered trees.
Allow arbitrary labels at its leaves.
Prefix the result by a further
possibly empty such tree, with all
tracks available. This gives a
second ambient class. It includes
the previous one. Single leaves
and the empty prefix suffice for
that assertion.

Membership is again decidable. Use
at most as many old gaps as new
ones, guessing their labels, readers
and orders. Enumerate the substitution
trees without unary nodes, with the
stated degree and total output leaf
count. Deletion can remove an entire
substitution, in which case delete
the corresponding old gap. Removing
readings preserves membership.
For the coloured property, use
these coloured trees as the colours
of the old gaps, and take the
product with the coloured order
on the prefix tree. An increasing
pair has the required global
embedding. Indeed it respects order
between the old gaps on each track
and the local orders within their
substitutions.

This second class is closed under
ordinary steps. A block in a leaf
is another bounded-degree expansion
with the right readers. Prefixing
an initial insertion to the prefix
tree needs just one more root, with
the previous tree as a child and
the new front names as leaves.
The degree bound allows that.
Arbitrary restrictions from stops
are allowed. This proves by induction
all the class properties needed
in [the interval calculation](shared_positions.md#2-finite-tests-with-common-positions).
In particular decorating a bounded
number of distinguished gaps and
recording comparisons to one other
mark still works. One does not have
to recognize a particular history
of the trees when doing a backwards
test.

## 3. Calculating an input condition

A clause in the output consists of

```text
one tuple A of named gaps
G(layout,A)
for every mark m, P(layout,A,m).
```

Here G and P are finite lists of
patterns tested by embedding. The
last test allows weakening. Put
all disjunctions between clauses
outside the universal quantifier.
Fix one such clause. Assume that
we are at a bounded step with h
inputs.

### The common choices

Fix the table and all finite choices
of the step. In the inputs name all
the selected gaps if it is a scan.
Name also all unselected old gaps
giving members of A. In a join this
means every member of A that is not
fresh. Guess the order, reader and
label data on all these named gaps
separately for each input. Call
these tuples D₁,…,Dₕ. Members of
A from new names or pieces are
specified individually. All this
costs at most the length of A plus
the bound on selected gaps. Check
that the step is legal and will
give A with the required data.
This only uses the named positions.
Choose a single type of all these
data for the entire clause.

Once the actual D's are chosen,
the bounded step is determined up
to renaming, apart from which
eligible marks to pay. It has
the following properties.

1. An embedding of the input layouts
   respecting the D's induces an
   embedding of the output layouts
   respecting A. For an exceptional
   scan all cuts and the relative
   positions of inserted names are
   determined on the selection.
   For a join use the first list
   item comparison of section 2.
   Both arguments work for a new
   mark, and for one old unpaid
   mark retained in the embedding.
2. On moving an old mark later,
   suppressing readings or weakening
   its label, its output if unpaid
   can only weaken. In a scan it
   can move beyond a stop. At a join
   each candidate reading in the
   concatenation either moves later
   in its own item or disappears.
   Taking the first remaining one
   therefore moves that reading
   later or removes it. Its updated
   label has the required property
   by hypothesis. Eligibility to pay
   an old mark is preserved under
   the weakening too.
3. The output gaps do not depend
   on payment decisions. Even all
   eligible old marks can be paid
   simultaneously.

### A test on the disjoint union

Use the following conditions on the
product of input layouts with the
D's named.

* H requires that G hold after the
  step, and P hold there separately
  for every **new** mark.
* For a single old m in input i,
  Tᵢ requires that m can be paid now
  or that P hold for its new form.

They are clearly necessary and
together sufficient. They are
effective upward tests on the
product. For clarity, if B bounds
all output pattern sizes in gaps
and there are at most c new marks,
use at most

```text
∑ᵢ |Dᵢ| + (c+1)B
```

gaps in taking the preimage for
H, and at most `∑ᵢ |Dᵢ| + B` for
Tᵢ. Retain all D's. For each
output pattern used, retain the
parent of each of its old names.
One suffices even for a concatenation
reading many words. Fresh names and
pieces of selected gaps need no
more parents. Removing all other
gaps in the input preserves the
step and the embeddings used. This
proves the bounds. Enumerate these
bounded layouts, including for Tᵢ
all positions and labels of m.
Keep the successful patterns. By
property 2, each Tᵢ is preserved by
mark weakening with unchanged choices
on the other inputs.

### Separate tests in the children

Every pattern for H is a tuple
of h patterns, one in each input.
Choose one such tuple. Every Tᵢ
is a finite disjunction, each
alternative consisting of

* one single-mark pattern in i,
* one layout pattern in each other
  input, involving its own D but
  no marks.

For each i guess a **subset of
alternatives**, allowing the empty
subset. In every input j other
than i, impose the layout part
in j of **every** guessed alternative
of Tᵢ. Impose also the j part of
the chosen H pattern. In input i
require every mark to satisfy at
least one of the corresponding
single-mark patterns in i, allowing
also their weakenings. These
conditions now involve just one
input at a time.

The weakening here can simply
enumerate the weaker labels,
later cuts relative to the listed
gaps and any losses of readers.
If a relative cut is delayed
on the small pattern, on a larger
layout one can place its original
mark at the earlier indicated
cut before applying the weakening.
An omitted reading can be added
back for this test. The ambient
class has no restriction on mark
positions. Property 2 thus ensures
that every allowed weakened pattern
is sound with the **same** layout
tests on other children.

For necessity choose the alternatives
used for all the actual marks in
each Tᵢ. Only their indices matter,
so the subsets are finite no matter
how many marks there are. Conversely
with the chosen conditions true,
each actual mark has an alternative
whose other parts are simultaneously
present. The D's are common. There
is no requirement that the extra
gap embeddings for two marks be
disjoint. They are tests for this
one already specified step.

To combine the finitely many layout
tests within one input, enumerate
unions of one pattern from each.
Allow coincidences and all consistent
interleavings with the same D.
The sum of the sizes bounds the
size of a union. This produces
precisely one clause of the required
form per input, for each of finitely
many choices. The procedure passes
no shared existential choice down
two independent calculations.

## 4. Decision

Compute ambient classes upwards from
the leaves and clauses downwards
from the root. At a bounded step
use section 3. At an interval use
[the interval proof](shared_positions.md#6-completing-the-algorithm)
in the class from section 2. Try
the resulting finite disjunctions
and test the finite leaves.
The number of changes of class
and the total number of tracks
are bounded by the finite tree of
vertices. There is no bound on
the number of repetitions at an
interval in this input description.
The separate termination proof
therefore matters. On a positive
answer enumeration of finite runs
finds a producing tree, proving
the theorem.

## 5. Support tests made before the binding

We record the following application of
the label rules. Suppose an old free
gap can stand for a word on letters
to be supplied by later scans. A mark
requires one such letter of an allowed
profile. Each supplied letter has a
unique identity, **step and index**,
even if two steps have the same type.
The same letter can fill many positions.
Unused optional gaps are finally empty.
Require every mark paid.

At bounded joins impose finitely many
tests of the form

```text
support(L) ⊆ support(R)
```

**after filling**, with L and R specified
lists of input words. Use a fresh pair
of bits for each test at each join.
For a gap or mark set the corresponding
bits according to occurrence in L and
R respectively. Keep all such bits
unchanged through later operations.
A new name starts with no earlier bits.
Pieces of an old gap inherit the bits
even when a scan or later join no
longer reads them. In an interval new
gaps can thus have rank zero and old
nonempty bit sets rank one.

At a binding step, for each index s,
form the union Vₛ of the bit sets of
the gaps where s is placed. Require
for every pair of bits that a left
bit in Vₛ implies its right bit in Vₛ.
For an old mark to be paid at s,
require also that all its bits are
in Vₛ. Use the ordinary comparisons
and profile requirement too. These
rules give exactly the support check
provided that the following convention
is available.

* With a mark one can put an optional
  copy of its paying letter immediately
  before it in the readings. The two
  sites occur together on the words
  used for the earlier bit tests.
  In particular no earlier cut separates
  their readings leaving the copy in
  an extra tested word. It suffices
  that this can be done for a given
  winning history **before** thinning
  placements.
* On the tracks, placements affect
  a scan only through the first
  occurrences of its indices. Unread
  portions and repeated placements do
  not emit names or affect conditions
  except for these finite label tests.
  Placement in an unread gap is allowed.

Here is the proof. Actual support in L
or R at that join is membership of the
letter at any one of the sites recorded
by the corresponding bit. Repetition and
taking first occurrences of a name do
not affect this membership. Each later
piece of a gap gives a subword of its
filling. Each earlier test is evaluated
on the actual common letter at that
stage, before replacing that letter by
the effect of its own binding action.

In a schedule satisfying the rules,
adding the occurrences at paid marks
does not enlarge Vₛ, by the second
test on bits. Thus Vₛ gives exactly
the required incidence. The bit
implications give all the support
inclusions. Conversely duplicate
each actual payment as indicated.
This gives its bits in the optional
placements without changing actual
support. It also puts the slot
strictly earlier than the paid mark
on every track that reads it.

With r indices, n tracks and f bits,
retain just the first placement on
each track per index and one placement
for every set bit per index. This
uses at most `r(n+f)` placements.
In particular if a needed bit comes
from a site lost at a stop, a placement
there is still kept. The deadline
comparisons and bit sets are unchanged.
Any omitted placement between two
pieces can be followed by a free
split if separate pieces are required
later. This proves the converse.

For marks the smaller the set of
required bits, the weaker the demand.
Removing readings at the join can
only reduce the set of bits added.
An allowed set of profiles can
likewise be enlarged. Under any
fixed map from child colours to
parent colours, the set of parent
profiles inducing one of the allowed
child profiles is monotone in the
child set. These are precisely the
extra monotonicities in section 1.

### Two pitfalls

The bit implication is checked on
the **union**, not on each placement.
For example a join can ask that a
letter appearing in the left child's
test also occur in the right child's
test. Put one occurrence in each.
The singletons fail the first check
on the left and together pass. And
it would not suffice to keep just
the first readings of the paying
index. A right occurrence could
have disappeared from every track
before payment, although its earlier
membership is still needed. The
extra placements for the bits are
important in this case.

This calculation only uses tests on
**sets** of letters after common
substitution. An exact test on the
order of several fillings in different
children would need a different proof.

## 6. Checks and remaining application

Run [the small comparisons](word_joins.py)
with `python3 -B word_joins.py`.

* On two tracks over x,y and one
  mark m, direct concatenation with
  deletion of repeats agrees with the
  first-item order in 1,024 comparisons.
  All 4,900 tested weakenings before
  the join give weakenings after it.
* In the two-child test one common
  member of X,Y must precede both
  marks on both tracks. For each mark
  the **other** member must also precede
  it, either on track one with a B or
  on track two with a C. B,C come from
  a different child. The two separate
  input conditions agree with the direct
  test on all 14,400 cases, including
  1,332 positives. Allowing independent
  choices of X or Y for the two marks
  gives 36 false positives.
* On 76,832 two-index selections with
  two bit implications, retaining the
  label copies preserves every union
  and order tested. Keeping only the
  first placements changes 43,088
  unions, including 5,330 false
  acceptances and 5,550 false rejections
  of the implications.

These are bounded checks of individual
rules. The decision is by the preceding
arguments. To use them for the
[order-five reduction](choice_words.md)
one still needs actual join rules in
this format, the hypothesis on the
optional copy in section 5 and a test
for the ordinary insertions. In
particular a check of support inclusion
must not stand in for a required
positive test of an argument.

## 7. An interval may change its labels repeatedly

We strengthen the theorem by dropping
the rank condition on **new** gaps in
a block. We still require all residual
pieces to have the old label, even
the first, and no change to unselected
gaps. There is still one parent per
new gap or an initial insertion. The
new label at the site of a selected
gap need not be determined just by
that parent. As already allowed, it
can depend on the whole selection.

This matters for the letter sets of
section 8. The label of a position
we have to trace through a block
could change back and forth without
ever losing a track. We cannot count
such steps by the drop in a finite
rank.

### Descriptions and paths

In [the tracing proof](shared_positions.md#3-the-bounded-changes)
ignore labels in the change count,
but keep them in the finite descriptions.
The number of changes ignoring labels
is at most `b(1+n) + b(b−1)/2`.
Between changes use the finite graph
of descriptions differing just by
the labels on D. An edge is an
admissible step with the indicated
token update. All structural data
of D are fixed, including readers
and orders. There can be loops.
An edge need not be feasible at
every input layout.

We calculate backwards along the
finite paths of this graph. Use
regular expressions built from
edges, empty paths, union,
concatenation and repetition of
paths with both ends at the same
vertex. For example allow intermediate
vertices in a fixed order. To admit
the next vertex add all concatenations
of a path to it, any number of
loops there and a path from it,
with only previously admitted
intermediate vertices in the parts.
This yields expressions for all
finite paths.

For each such expression from one
description to another compute the
preimage of a final pair G,P on D.
The result is a finite disjunction
of pairs on D at the input. The
precise assertions are these.

* The test covers every actual
  path in the expression reaching
  the required pair.
* Each positive answer can be
  realized by a legal path with
  the prescribed endpoints. It
  can use extra steps at a vertex
  that keep the description there.

For a single edge, including a
label change, use [the copy proof](shared_positions.md#5-one-change-with-many-old-debts).
It does not require preservation
of a label on the new D′. It
uses **old** labels on the first
residual pieces in all but the
last copy. Those are precisely
the extra allowed steps. For
an empty path use the same pair.
Union and concatenation of the
computations are immediate.
Only repetition needs proof.

### Repeating a family of loops

Write E for the expression being
repeated, with the same description
at both ends. Every realizing path
for E, including the extra steps,
has two properties.

1. It lifts to any embedding of its
   input preserving D. Replay the
   sequence of selections and use
   their corresponding outputs.
2. From its beginning to its end
   it embeds all old gaps with D
   and all old unpaid marks into
   the resulting configuration.
   For D follow the token. Although
   its label can change **during**
   the path, the final label is
   again the original one. For
   all other gaps follow whole
   residual pieces. Such gaps do
   not become occupied by a token
   along this path, since the
   token groups are fixed and
   move within their own blocks.
   Old marks maintain their
   comparisons to these gaps.

Extra marks do not affect the steps.
Thus one can combine separate loop
runs by the replay proof, comparing
at the common vertex only.

Start two upward sets with the final
G and P respectively. For the current
sets H and T perform the following
updates together.

* Take the already calculated preimage
  for E of H,T. Keep its test on a
  layout with **no marks**, by taking
  the union of the layout tests of
  its alternatives. Add that test to H.
* Take the preimage for E of the
  trivial layout test and T. Keep its
  test on a layout with **one mark**.
  For each alternative take both its
  layout test and its mark test on
  that layout. Include every union
  of the two patterns as in section 3.
  Add the resulting single-mark
  test to T.

Reduce both finite bases by embedding.
Each calculation of a preimage uses
a strictly smaller expression. The
two upward sets stabilize by section 2.
The deadline and label conditions
are preserved, including by the
conjunction with a layout test.

Here is the proof for this iteration.
Membership in H gives a loop run
to G with all new marks paid or
satisfying P. Membership in T gives
a loop run with this property for
the indicated old mark and all new
marks, ignoring G. At the base no
steps are needed. In an update use
the realizing path for E. At its
end combine the previous runs for
the separate new and outstanding
questions by properties 1 and 2.
These paths may be longer than
one traversal of E. They remain
legal paths back to the same
description. Conversely an actual
run of a given number of traversals
of E gives these memberships by
induction on that number. Project
the suffix to no original marks
for the layout question and to
each remaining mark separately
for the other questions. At the
first traversal use coverage for
the indicated preimage. This
establishes both assertions.

At stability, the **one** pair H,T
therefore suffices for repetition.
Use the same replay argument once
more to combine all its positive
single questions. Applying this
calculation between the bounded
changes proves the strengthened
theorem. Arbitrary finite labels
on new gaps are allowed.

## 8. Keeping some lists only as sets

Suppose additional lists of names
are observed only by membership,
and multiplicities in them do not
matter. In an interval require the
following behavior.

* Reading a selected index in such
  a list depends only on whether
  it is used anywhere in that list.
  A table may consult the whole
  selection, including the orders
  on the ordinary tracks. Every
  unselected name and every residual
  piece retains its old memberships.
  An unpaid mark keeps its memberships
  as well.
* New names can have any memberships
  determined by the entry. Membership
  can be present even where the new
  gap's parent was absent in that
  list. The prefix condition on
  ordinary tracks still applies.
* For paying a mark require that
  its index be used on all its
  indicated sets, as well as the
  usual earlier placements on the
  ordered tracks. Further tests
  compatible with weakening are
  allowed.

Keep the membership vector as a
part of the name label. For a mark
removing some memberships is a
weakening. For a gap use equality.
The rules are now exactly within
section 7, using just the ordinary
tracks in the one-parent test. A
gap with no ordered position can
be counted as an initial creation.
At bounded joins new memberships
can be given by unions of old tracks
and old sets. In particular keep
an old mark's new membership only
if some contributing list reads it.
Losing a reading then still weakens
a label. No such list stored only
as a set can be copied in its given
order to an ordered output by this
argument.

In the thinning count in section 5
retain one placement of each index
in each such set too, adding at most
the number of sets times r. An
extra placement immediately before
a mark is needed on the ordered
tracks. On the sets it only has
to be present with the mark.

For example at a before hit
`W (g (λv.U v))` of the
[two-word representation](paired.md#1-what-is-being-read),
U need only be a set in the
individual success test. Any
constant in U loses v if W passes.
At [the inner scan](paired.md#inner-word)
the index tests depend on the
complete first-index list of W.
Once that list is fixed, take the
union of the emissions for the
indices occurring in U. If any
of those indices fails the inner
test, reject. Retain memberships of old
unselected names even when they
are also in the outer word. They
are then redundant if the inner
test is reached. This is exactly
the operation above, with a passing
outer track. A later use of U
by a bounded operator still has
to respect the set convention.


As a further check the script of
section 6 uses the [typed probes](paired.py)
with seed 91671 and the re-entry
example there. It compares the set
calculation to 4,650 normal forms,
including both orders of each
inner list. There are 1,682
successful readings and 378 pairs
of tests with a membership on
both sides of g. This checks the
set rule. It does not check the
general repetition argument.
