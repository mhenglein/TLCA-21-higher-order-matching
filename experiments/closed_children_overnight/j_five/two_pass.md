# A two-pass argument for the simultaneous return bound at J

**Proposed ordinary proof for review.**
The argument here removes the remaining test on
departures from a path to g. Together with the
[decision for the word calculations with stops](cut_bound.md)
in this draft it gives a computable sufficient bound
for the following fixed target. The whole argument,
including that decision, needs independent review.
There is no Lean verification of this result here.

Use one atom o of order one and
`ord(A → B) = max(1 + ord(A), ord(B))`.
Use long αβη normal forms, simultaneous capture-free
substitution and fresh names under all binders.
Consider

```text
g : (o → o) → o
I = λv:o.v
J = λg.g I .
```

**Statement.** For matching at this J with unknowns
of order at most five, a finite input suffices to
compute a number of simultaneous local returns
which, if a solution exists, suffices for some
solution. The same proof gives a decision procedure.
It allows repeated and nested uses of unknowns and
arbitrary duplication by a solution. Use the
[prepared lists](rows.md#3-removing-nesting-from-the-input)
and [open or pure spare conventions](uniform.md#1-scope-and-the-spare).
This is about J of order four, with an identity
child. It does not give such a bound for a variable
target, or for Church two at the same order.

The argument is part of the draft on
[issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).
It uses the project's projection decision based on
Padovani's cellularization in the
[inside queries](cuts.md#1-a-fixed-finite-family-of-global-tests).
It does not use the size bound in Stirling's matching
argument. No claim of priority is made.

## 1. Two different passes

Use [packing](uniform.md) on each prepared list.
Each of q before requests gives one term over b,g
for Y. Convert initial inside tests to before as part of
packing. With `Bₙ = oⁿ → o`, powers listing arguments,
we have

```text
C = B₂ → … → B₂ → o        m ≥ 1 slots
Y : C → o
Y (λu.z) = z .
```

Here z is an independent fresh ground name. The
equation holds at the actual and dark supplies
of Y, the latter obtained by setting g to `λw.b`.
C, Y and an abstraction over Y have orders three,
four and five respectively. A written answer over
Y and b alone asks for `g I` on every input. If
there is an answer there is one of the form
`Yᵈ[T]`, a prefix of d applications to callbacks
binding successive blocks, then a tree of the
bound binary slots with b leaves. There is **no**
assumed bound on d.

* **First pass.** Descend with actual rows and
  actual bound variables. Keep *all* their entries.
  Make local changes. On a path, apart from a
  bounded number of operations, the result will
  have one continuing callback with an aligned
  path on every active row.
* **Second pass.** Start over on this whole result.
  Use one direction per slot per colour only on
  the unbounded sequences of aligned operations.
  Use the word calculation with all the other
  operations as bounded joins.

It would be a problem to use the count of failed
queries directly on symbolic colour extensions.
For instance a test of a dark prefix at a join
can give an older slot a miss, without asking
the earlier body to hit on that assignment. The
[count](path_query.md) uses actual hits or the
actual quiet tests. Those tests are present in
the first pass. In the second pass no such
count is made. The link between the passes is
the stability in section 4.

## 2. First pass with actual entries

Work top down on one successful prefix. Keep an
index t per original request and its **same dark
global** on all its inside descendants. Only the
older locals acquire projections, constant misses
D at b and constant hits H at p. On active before
rows they are quiet, projections or D. Keep every
old entry on going to a child, in particular
through a shift inside. At any cut all current
rows are actual hits of the given written body.
The new body at that cut must retain these hits.

### Comparing two assignments of a fixed body

Here is the elementary pruning fact we use below.
Increasing some old entries from D to projections
cannot change the source of g on a before hit.
It cannot change its path of visits through g
at an application with one dark head and
one source callback. This includes a head
with auxiliary arguments in which the same
old variables are used.

For the source, keep distinct rigid names for
g in the supplies before making the substitutions.
Leave the changed entries as distinct function
variables. If the normal form still reads such
a variable before g, putting D there would
give b. Thus the head g and its mark are
unchanged. The same argument under g preserves
its bound x.

For visits, consider the specialized dark head
and callback separately at the larger assignment.
Lowering the entries to D just replaces subtrees
by b. Indeed normalize with the changed entries
free and follow the indicated projections. This
also holds up to g for the callback reduced by
earlier choices on each path. A cut at a repeated
read is then made at the shortened address.
One may give the retained positions distinct
unary tags and the cut places separate fresh
ground names. A use of any cut on the way
to g in the application would then give that
name in place of g, and would miss at b.
Hence neither the visits up to g nor the
selected g can change. This argument by
substitution on the normal form applies
even when places have been copied and even
to a cut in a head argument passed to the
callback.

### Testing a head

If there are no active rows, leave the expression
as an inside-only term. Otherwise some Y must
remain. If none remains, the ground tree at a
quiet assignment can give only b. At a Y head
check the source on each active row separately.
One can give a different rigid name to every use
of g in the supplies to the head and the argument.
Just one survives in a successful result.
If at any active row the head contributes g,
use a bounded join here. At such a row erase g
in the argument. Preserving its inside positives
suffices by [the sparse argument](sparse.md#2-the-finite-menu).
On the other active rows use the head dark and
take a quiet hit in its argument and the necessary
shifted positives. For every inside row take all
the argument's inside positives. This strictly
reduces the active count in the child.

Henceforth at this head assume the head can
be used dark on every active row. Write y for
the operator with one main callback M, initially
Y itself. We may edit the operator as below.
Already fixed auxiliary arguments of y are kept
in their original syntax, using the dark data
on the active rows. On inside rows they can
use p supplied by the older locals. At every
stage y is productive on a constant main callback
at **all** these data. Use the actual specialized
operator on each row when computing its tests.

On each active row take a [met quiet test](sparse.md#3-one-test-for-a-surviving-application)
δ on M, trimmed to the path through the g and
down to its bound variable. Use the labels of
[the local split](path_split.md#1-the-paths-and-labels).
The path to g is called ρ. A label main means
that every edge of ρ is the first visited child
at that position, called **aligned** below.
The other label (s,j) specifies the first
position on ρ where the selected child j
is different from the first visit.

### A common nonmain label

If every active request has the same nonmain
label (s,j), change this occurrence as follows.
Let F be its block, u a unary and s binary.
For ease of reading write j first and the other
arm k second. Use the reverse order for j second.

```text
M′(F_except_s,u)  = M (F with s := λl r.u l)
Dₖ(F_except_s)    = M (F with s := λl r.r)
y′ N              = y (λF.N (F_except_s, λz.Fₛ z (Dₖ F_except_s))) .
```

Give Dₖ as a separate argument hole in this
operation, with the written term shown, from
now on dark before. Keep M′ as the new main
argument. Inside, for any fixed F the new callback
agrees with M. A constant at s has its old value,
a projection to j has its old effect, and on a
first projection to k the new callback restarts
with s fixed to k. The result is exactly the old
one by the [restart proof](retry.md#3-restarting-on-a-mismatch).
This also holds on shifts. On every δ the choice
is j, so no restart is needed, even under g.
Consequently the old sufficient tests are met
and the edited application succeeds on the
current rows. Productivity follows by ignoring
all supplied arguments of a constant N.

There is one fewer branching slot in M′.
After substitution in the original remaining
prefix only the final local tree was changed,
with a unary in place of s. No call to Y was
added to that prefix. Repeat the test on y′
with its own quiet choices and first visits.
There are at most m edits of this head.

## 3. Which calls are charged?

Use these rules at the resulting operation y.
They are taken before descending into M.

1. **All main.** Keep the whole block. Record
   this as an aligned operation. Do not charge it.
2. **Different labels.** Try the
   [address queries](path_query.md#2-the-query-and-a-blocked-family).
   If they all exist, use the
   [split by two calls](path_split.md). The operation
   has a finite collection of argument holes.
   It uses copies of the original M, the current
   auxiliaries and the witnessing queries.
   On each active row only that label's hole
   need retain g. Apply the sparse rule to
   the whole operation. In each hole keep the
   inside tests and at most one quiet before
   test per active row, exclusively in its own
   labelled hole. Recurse on the corresponding
   proper M in each hole with active requests.
   Leave the other terms as inside-only terms.
   This is a bounded join with a strict loss
   on every branch.
3. **A failed query.** Keep the whole block,
   as in rule 1, but record a blocked family
   from one failed query. Charge this operation
   as a bounded join.

Whenever keeping the whole block, give M each
active assignment extended by δ. Take **all**
positive inside tests of M on the old inside
rows and on every shift of an active assignment.
These are sufficient, together with the quiet
tests. They are met by the original M. They do
not require any other before test. Entering M
binds the full block for the current operation
as actual new variables. Each has its selected
value on each child row. In particular no
changed value for an old projection or an old
hit is permitted on later descents. We will
use both this retention and the fact that
the original M itself hits on each such
inside test.

For all three rules keep old variables as
actual variables on **every** descent in
this pass. Unlabelled holes, even if used
many times in an operator, can keep their
original written expressions with all g
supplies darkened in the comparison at an
active parent. At a designated hole after
a strict loss, the quiet test is the one
chosen by the sparse rule for that operator.
It need not be identified with a test
chosen for an earlier form of the operator.

At unchanged active count the only descents
are the ordinary aligned ones and the charged
raw ones. Apply [the nonrepetition count](path_query.md#5-the-count)
to the latter. At an intervening step a
row can go from active to inside with any
new entries whatsoever. Its earlier entries
are still those of the same old test. The
common path for the count was taken with all
the then older locals and the selected block
free, **even at an edited call**. It is the
path in M, with the effects of earlier edits
in M's syntax, and does not use invariance
of y as those local entries change.
There are at most `5^q` charges between
losses. A sufficient total budget of bounded
joins on each path is therefore

```text
B = q + (q+1) 5^q .
```

Recursive descent at positive active count
uses a strictly shorter original prefix.
Each labelled copy used for this descent
is the proper callback body with any
literal choices and unary proxies already
made. The query and the other auxiliary
holes receive no before obligations.
We thus obtain a finite expression tree
in a vocabulary of fixed operators on
holes. Its uncharged sequences may be
arbitrarily long. The length d of the
starting prefix was not used in B.

All the replacements can be made from
the leaves up. On each active test keep
the indicated source and erase the other
occurrences of g. The children meet the
sufficient lists by induction. Erasing
an entire child at a shift or a nondesignated
hole has no effect on the inside test.
Conversely restoring its supplies can
only improve it. This gives actual success,
including with the indicated erasures,
on the first-pass tree.

## 4. Why the aligned calls stay aligned

This is a necessary step in changing the
order of the arguments. Consider an aligned
call y M at one active row with the old
quiet entries exactly as in the first pass.
On this row let Y₀ be y with its supplied
auxiliaries dark. Write c for the original
specialized main callback, c′ for the one
built from the descendants with their
designated sources retained. Then

* `c′ δ = g I`,
* c′ retains every inside positive of c⁻
  on the shifted data.

In particular `Y₀ c′ = g I` by sufficiency.
The following argument concerns **only the
erased part up to the first g**.

### Recovering the erased tree

For trees with only slots and b, after
reducing repeats, inclusion of inside
positives implies extension at b leaves.
To see this, at the root slot s of the
smaller tree give H to s and D to every
other slot. The larger tree cannot start
at b or a different slot. With one
projection given at s, repeat the test
on each child with the earlier projections
fixed. Repeats were reduced, so there is
no new first use of s there. This proves
the assertion by induction. It uses the
absence of a free p in the erased tree.

Consequently every slot position on ρ
is present in the erasure of c′. At δ
it follows the same choices up to
the old leaf. The old menu is met by c′
and remains sufficient for this fixed head.
By [uniqueness of the endpoints](retry.md#2-the-projection-is-intrinsic-to-the-call)
the new path to its surviving g is the one
at δ. It begins with ρ.

### Can a new slot take the wrong arm?

The end of ρ **can move**. For instance at
`Y₀ a = a R`, with R the second projection,
take

```text
c f  = g (λx.f b x)
c′ f = f b (g I) .
```

Here `δ = R`. The second callback retains
all the first one's shifted hits, trivially.
It gives the required quiet hit. Its path
to g has one more step.

At all the old positions the first choices
are still the same. Tag all positions of
the old erased tree and regard its b leaves
as holes. The normalized word on those tags
ends at just the hole corresponding to the
old g. Substitution of the extensions in
other holes cannot change that word. To be
precise, an extension can use the callback's
slots, so take **function** holes applied to
the slots, and normalize up to the first such
hole. Replacing every hole by constant b
shows that this prefix ends at the selected
hole, since that leaf's tag immediately
precedes it. This proves the assertion through
the last old edge of ρ. Equivalently cut the
new tree at the old leaves, putting a fresh
name at each cut.

Now take **any** new position on the extension
of ρ to the new g, with slot s and direction j
given by δ. In the new erasure replace the
children of this position by separate ground
names. With p at j and b at the others the
callback

* still extends the old erasure, since the
  change is entirely within an old b leaf,
* gives p at δ, because this position lies
  on the new path.

Put `g I` for p. This meets the old sufficient
menu. In particular on shifting, the inserted
`g I` becomes b, still losing none of the old
shifted positives. The application of Y₀
therefore gives `g I`. With the names free
and all other data dark it can give only
b or one of the names. It must give the
name at j. By the
[first-visit argument](first_child.md#what-a-list-of-visits-gives)
this is exactly the first child visited
at the new position. This works at every
new position independently.

Thus **alignment is preserved**. Neither
the length of the head path nor the path
under g has to stay fixed. For a further
increase of quiet incoming entries use the
fixed-body pruning argument of section 2.
There is no such assertion about arbitrary
new inside colours.

## 5. Second pass with words

Use the resulting **completed first-pass
expression** for the rest of the proof.
Keep its operators unexpanded and its
first-pass designations in the comparison.
Use one before colour per original
request. We first explain the transfer to
the word syntax, then its effective bounds.

### Compatibility of incoming choices

In this pass older local slots are either
full globals at a bounded join or are
interpreted at a colour t as

```text
x z₁ … zₙ = uₓ z_{d(x,t)} .
```

Here uₓ is an independent unary. The
chosen index is the same on the shift.
This is a lower calculation, not a test
in the printed witness. Retain it when
going to new colours at a join. A written
before comparison at identities gives a
word pair `W (g (λv.U v))`. Insist also
on its shift. Inside the word is `W b`
or `W p`. All promises are by preservation
of hits on all assignments of the letters,
as in [the word reduction](choice_words.md#1-what-the-words-describe).
Only first occurrences in each word
matter. The order on U can be forgotten.

Maintain on each continuing before colour
that the decorated first-pass expression
at this node hits at identities, and that
its resulting older entries **do not
project oppositely** to their first-pass
entries. This is true initially.
The two quiet assignments therefore have
a common upper assignment, taking all
the projections present on either. A
miss D is below any projection. By
monotonicity both hits persist there.
Application of the pruning argument in
section 2 in both directions shows that
the designated source agrees, and the
visits through g agree at an aligned
call. Here one just cuts older projections
at an already successful calculation.
The marker test of section 4 handled a
**change of body**, which is a different
comparison.

For a bounded operation, include each
older-dependent component among its
argument holes. In particular include the
auxiliaries of an edited y. In a quiet
comparison all supplies are dark except
the specified operator or child source.
At a one-child aligned call we can also
hold the supplied auxiliaries fixed in
the head after evaluating them on that
assignment. They only improve on raising
the assignment.

Take the original met menu from the first
pass and the met menu on the new quiet
data. For the latter we may in particular
give I on W and U and D on every other
letter, since this preserves the tagged
success. Both menus are met on the common
upper assignment by the same decorated
holes. For the old menu this uses the
fact that the constructed first-pass
children have met its tests on the
old assignments. When treating an
auxiliary as part of the dark head, a
sufficient menu for the smaller head is
still sufficient for the larger one,
by monotonicity at its other arguments.
Equivalently one can include all its
inside positives at that comparison
as extra tests on the auxiliary.

When the designated source is a callback,
the two quiet tests therefore follow the
same projections on their required paths
by [the two fixed endpoints](retry.md#2-the-projection-is-intrinsic-to-the-call).
Trim the new quiet test. More explicitly,
its path on the lower data is unchanged
at the upper assignment because all earlier
entries it used already projected. All
its retained projections were also given
by the old quiet test. Assign the new
block this trimmed vector when it stays
full, or extend it by directions agreeing
with the old projections when using
unary letters. The child hits on the
chosen quiet test and hence at identities
of its letters. This maintains the
invariant. For a source in the operator
itself take only inside tests on its
arguments. Thus the bounded tree need
never grow beyond its first-pass budget.

Inside assignments at new colours can
be completely unrelated to the old
tests used to count failed queries.
No before label or alignment condition
is imposed on those new inside tests.

### Ordinary aligned operations with auxiliary arguments

Use the [double call on an aligned path](choice_words.md#2-a-comparison-at-one-application)
here. It differs from the bounded splitting
operation of the first pass. In particular
put the diagonal fresh slot **first** as
in that lemma. Use one direction per slot
on each colour, even though the printed
operation passes the whole modified slot.
Before, the directions extend the required
quiet projections as just described. On
other inside colours take the directions
of the successive first visited children
on the erased tree at identities, as
in the lemma. At a slot where no such
direction is required one may choose
any direction. These choices agree on
the shift of a before colour because
the successive first children there
go to the erased g along ρ.

There is one extension of the aligned
lemma to check. Its head here can itself
contain auxiliary arguments affected
by the older letters. For instance the
unary proxy used to remove a common
choice can run a restart on another
arm. Supply these arguments using
their original terms with g erased
for the comparison. They have no new
main slots free. At fixed older
directions normalize with the letters
left as free unaries. On an inside
colour specializing them to I removes
them. On a different assignment, changing
one to a constant cuts a subtree to b
or p. Thus both the head and the
callback can be pruned together.

For precision, mark positions in the
callback at identities including its
leaves. To compare the visits after
pruning, tag also the places where
either specialized open tree will be
cut. In an application, which can copy
these places, replacing the cut tags
by constants ends the visit word at
the first used cut. This follows by
substitution on the normal form. Cuts
in the head can be inside arguments
passed to the callback. The tags in
that head need no access to the
callback's syntax. A cut in the
callback can leave a tagged p leaf
at its position. Reduce repeated
formal slot queries as before. One
can do the reduction on the callback
with the open unary letters present
since cutting at a repeated query
after its first projection has no
additional effect on the choice.
Equivalently do it on the two trees
after specialization. The pruned tree
is a pruning of the reduced larger
one. A cut at a removed repeat then
occurs at the shortened address.
In particular a child actually visited
on the pruning with a given first
direction was first there with that
direction at identities.

On a successful inside assignment use
the actual pruned head throughout
the double-call proof. Its probes and
sufficient cut lists use this same
head. Only agreement along the successive
first children uses the direction chosen
at identities. The just proved prefix
property suffices for it. If the head
itself returns p after a cut there need
be no p endpoint in the callback. On
a before colour, pruning to the I,D
setting preserves the tags through g,
including the designated path, by the
same argument and the before hit.
Use the actual head at that assignment
for the quiet and shifted tests. An
earlier constant hit in W before is
handled by the inside calculation
and substitution of `g I` for p,
as in the aligned lemma.

This proves coverage with those auxiliary
arguments. One can replace them and the
additional copy of the main callback in
the aligned lemma by the
[inside descriptions](choice_words.md#3-small-descriptions-of-the-sides)
on all assignments of their own full
slots, using the shift on before colours.
They may inspect their own slots and
use the older variables. After fixing
the older assignment the erased comparison
at order at most three justifies the
change even in a before context. At a
bounded split it applies also to the
query holes, including all assignments
of the ground holes used to test them.
No arbitrary witnessing expression for
a query is added to the library of
fixed operators.

## 6. Decision and the numerical bound

These are the exact uses of the earlier
word results in this draft.

1. Choose a tree with at most B bounded
   joins per path. Its bounded operations
   may be the original Y, Y with the finite
   edits of section 2 or the
   [split with address queries](path_split.md#2-two-calls)
   using any such edited y. There are
   finitely many slots, edits and argument
   holes per operator. Use the
   [positive join calculation](bounded_choices.md#3-compiling-the-bounded-operators)
   with all the indicated slots retained
   at full types, including ground holes
   or their unary padding. Count one
   branch per **hole**, even when there
   are many uses. The needed supplies
   are the finite actual or dark data.
   Use the indicated single source at
   each active row. After supplying the
   globals all bounded operators have
   order at most four on the holes.
   Their vocabulary is independent of
   the number of older letters. The
   positive menu and dark traversal
   bounds in that calculation therefore
   bound all the child colours as a
   function of the incoming number
   and the operators. Iterate at most B
   times. The same budget bounds the
   number of retained full globals.
2. Intervening operations have one
   continuing child and the fixed forms
   just proved sufficient in section 5.
   Use the [finite side shapes](choice_words.md#3-small-descriptions-of-the-sides)
   with words and marked splits. The
   types of all additional full arguments
   and the number of inside assignments
   of each are bounded. Fixed finite
   query tests suffice. Thus the
   vocabulary apart from the gap and
   mark choices is finite. On the
   **empty probe**, replacing the
   continuing child by a constant z
   gives `y (λF.y (λf.z)) = z`. The
   restart edits preserve this equation
   even with every auxiliary variable
   free. In particular there is no
   initial emission and no initial
   stop. Arbitrary emissions at the
   actual placements, including at
   stops, are allowed. The scan is
   [the ordinary one](paired.md#2-a-single-continuing-child)
   with the [choice and payment rules](bounded_choices.md).
   A before pair has to pass. On an
   inside colour the permitted prefix
   losses end at b. One never uses a
   lost suffix elsewhere as surviving
   information. These are the
   [ordinary prefix conditions](end_calls.md#1-scope-and-word-operations).
3. Use the [interval decision through
   a bounded tree with stops](cut_bound.md),
   with this budget, finite data and
   library. Its use of an Exit test
   was to get a covering syntax of
   this form. Sections 1–5 give that
   syntax by a different argument.
   In particular no tests on the
   unknown d or on the actual chosen
   records of the first pass occur
   in the decision. The tree need
   not reproduce the first pass.
   For soundness, a successful word
   calculation is expanded and tested
   by the earlier positive rules, which
   do not require that a guessed query
   or label came from the proposed
   construction. For completeness a
   successful original prefix gives
   a tree by the first pass and a
   successful calculation by the
   second. This invokes the ordinary
   proofs of the word lemmas. Their
   finite controls alone would not
   imply termination.

Undo packing and the preparation,
including the pure inhabitation check
where appropriate. After a positive
decision one can equivalently enumerate
to find an actual witness to the
original problem. On the original
long bodies let e bound the number of
ground heads on a branch. For L at least
one bounding the number of children of
one row in [the original moves](tokens.md),
and N starting rows, use

```text
N Lᵉ .
```

Indeed the complete original rules
can follow the printed terms and one
row generates at most L descendants
at a step. The same estimate works
across a cut at different depths by
induction on the remaining height.
Sum for simultaneous lists and use
the finite preparation alternatives.
Return zero on rejection. This is
a total computable **sufficient**
bound if the cited arguments hold.
Neither `5^q` nor B bounds the height
of a witness. No efficiency estimate
is intended.

## 7. Checks and review questions

In using the word calculation keep [the piece number
in the prefix filter](piece_filter.md). A name alone
can hide the loss of a later requested occurrence.
Keep one [reference piece through a scan](reference_piece.md).
The first reading can move earlier across a placement.
For [successive intervals](early_cut.md) clear disappearing
old flags at entry, before the lifts and added reservations.

From the repository root, with Python 3.9 or later, run

```sh
cd experiments/closed_children_overnight/j_five
python3 -B path_query.py
python3 -B path_split.py
python3 -B two_pass.py
```

* [Blocked paths](path_query.py). The toy model uses
  two new binary slots and one old one. The same
  dark tree is used throughout each family.
  There are 244 trees and 53,347 families tested.
  The 16,447 blocked families have a common path.
  Replay covers 32,894 quiet tests, 9,416 old
  inside hits and 3,818 additional quiet assignments
  treated as later shifts. In 1,064 quiet tests
  the saved slot itself misses. Replay still works.
  These are local tests. No realizability of all
  families by one simultaneous application is assumed.
* [Labelled calls](path_split.py). Five heads at two
  binary slots and a unary give 587 before hits in
  872 cases tested. All 587 survive, 46 requiring
  a side by the labelling rule, 215 with a nonempty
  path under g. The occurrences of g in the other
  holes are erased. The code exercises 2,047 inside
  successes with four query replies each. It also
  checks four further cases with p in the head.
  A single pair of queries works on the separate
  four-request product, with a failure on each
  request when g is retained only at the wrong
  label.
* [Stability](two_pass.py). Using the
  [joint tables](catalogue.md) of a binary and a
  unary, take the 4,180 before successes at the
  285 productive dark tables. All 16,068
  replacements meeting the old tests retain
  the old first children on the path. In 3,041
  the head path grows. Every new edge takes
  the first visited child, including in the
  1,980 extensions adding a binary slot.
* The same program composes a split with an
  enclosing ordinary operation in two typed
  examples. It checks the common printed term
  on both. Reversing the intended older
  direction fails in each lower comparison.
  Finally it makes the common-label edit
  with the new unary padded to binary. It
  checks the empty probe with the older letters
  free and preservation on 54 assignments,
  before and inside, with the edited head
  itself depending on those letters.

These are tests of parts of the argument.
They implement neither the whole word
decision nor a complete matcher. The
three main review questions are whether
the blocked path is replayable on every
later shift, whether all the menus in the
change of passes keep compatible quiet
entries, and whether the earlier decision
on words covers every placement through
stops and bounded joins.
