# Two words at a surviving g

**Lemma for review.** To read through a call at one
before input, keep a word outside the surviving g and
another under it. The inner test can depend on the whole
outer list of selected slots. The two words can still
be used in the [finite interval calculation](common.md).
This lemma does not require agreement of the erased
global inputs. The [application](colours.md) gives the
hypothesis allowing the interfaces to be made unary.

## 1. What is being read

Use the [two levels](rows.md#1-terms-and-levels) at one
atom o of order one, with arrow order the maximum of
one plus domain order and range order. Write
`S = o → o`, `g : S → o`, `I = λx.x`. Before the
ground objective is `g I`, inside it is p. The spare
is b. Equality is αβη conversion. All substitutions
avoid capture. Terms in a test can have free unary
names, eventually filled by a common substitution.
The only other names left after supplying the globals
are b and possibly g before or p inside.

Use the following forms with the gaps still free.

```text
dark          W b
inside hit    W p
before hit    W (g (λx.U x))
```

Here W and U are words of unary names in composition
order, outermost first. A hit in this display means
one on giving all names I. These are the only possible
forms in the indicated cases. Indeed the long ground
body can start only with unary names before reaching
b,p or g. To give `g I` on identities, its body
under g can have only unary heads before x. The
binder x is fresh for the substitutions.

At each level use the positive order of the two-level
model. In particular a before comparison includes
inside tests after shifting. The displayed forms
need only describe values for these tests, not the
entire open syntax up to conversion. The following
simplifications are valid **under arbitrary later
substitution** in this sense.

* Keep first readings only in each word. At either
  level a unary value is represented by I or a
  constant. If it is a constant at its first use
  no later letter in that word matters.
* In a before pair we may delete from U any letters
  in W. When the inner test matters all letters
  in W projected. A before constant cannot provide
  x. Shifting the pair gives `W b`, independent of
  U. In fact only the set of U letters matters to
  the hit. We retain an order to use the ordinary
  word operations. Redundant copies across the
  two words are harmless.
* A word ending at b can be cut to any prefix
  ending at b. This is a lower bound, including
  at the shifted level. Do not make such cuts on
  the two words of a required before hit or the
  word of a required inside hit.

Use a separate track for each displayed word.
A name can have one reading on each of many tracks.
Identifying names takes minima separately on the
tracks. Splitting into adjacent copies is in one
common order everywhere. These statements follow
also by doing the substitutions in the expressions
above before reducing the words.

## 2. A single continuing child

Consider an operation E over b, fresh unary names w
and a hole `C : Sᵏ → o`. It has ground result. This
is the expression after the other data have been
supplied on one input. It is dark apart from w,C.
There can be many occurrences of C, including in
the arguments of C. At k = 0 use just a ground hole.
There are finitely many such operations in the
application. Keep old unary names disjoint from w.

The child at this input gives one of the forms in
section 1. Select old copies as placements. An index
j on a placement replaces this letter throughout by
the formal argument vⱼ of C. Abstract over all v.
Use W,U also for the resulting streams of old letters
and indices. An index may appear several times.

### Outer word

Use the table at each list ρ of distinct indices

```text
Pρ(z) = E[C := λv.ρ(v) z] .
```

It has a word on w and endpoint z (pass) or b
(stop). Use the [insertion scan](insertion.md#3-read-an-operation-by-a-finite-table)
on W, including the empty probe. This gives the
outer result. In the dark case take endpoint b,
in the inside case p. For a before hit the endpoint
stands for the g head. Require a full pass for
both kinds of hit.

To justify the last rule, temporarily replace the
whole g application of the child by a fresh ground
z. This reads precisely the portion up to g. One
can first leave a fresh head F taking all k slots,
in place of that application. Giving F the constant
z then replaces a first F head by z and cannot
change b into z. The order and first readings in
the outer word are given by the scan. In particular
on a pass **each surviving old letter in W is read**,
in order. When the empty probe stops, the outer
answer is independent of the child. With C free,
the normal form after the initial w word must
already have head b, since a C head would give z
on a constant callback.

### Inner word

In the before case let ρ be the **entire** list
of first indices in W. For each index j test

```text
Rρ,j = E[C := λv.ρ(v) (g (λx.vⱼ x))] .
```

If this fails with w at identity, forbid that
index on U. Otherwise write its inner word on w,
omitting letters already in the outer word. This
is its emission at the first j in U. Copy old
unselected U letters in order and keep first
appearances in the new word. One can also omit
all new w letters already seen on the actual
outer scan. With no indices in U there is no new
inner emission.

**Proof.** Assume the outer scan passes. With
every old letter of W given I, including at its
other uses, leave F free as above and normalize

```text
E[C := λv.ρ(v) (F v₁ ... vₖ)] = V (F L₁ ... Lₖ) .
```

The right head after the w word V is forced by
the pass. Looking at one `Lⱼ = λz.B`, B has only
these possible forms after a word of w letters.

* z gives the required transmission with that
  word.
* b or another F head cannot transmit the fresh
  binder under g. On replacing F by the indicated
  g application, an F head becomes a g head.

This classification is made **after** normalization
with F free. In particular a nested call to C
returning z via a supplied constant function has
already been accounted for. Replacing F by
`λv.g (λx.vⱼ x)` gives exactly the single test
above. Replacing it by the actual child endpoint
`λv.g (λx.U x)` composes those Lⱼ in stream order
with the intervening old U letters. A failing
index prevents a hit even at identity fillings.
Otherwise each Lⱼ contributes its indicated word.
This proves the inner rule at this specialization.

Here is why that suffices. If an outer letter is
constant then the first such one already decides
the before result by the computed outer word.
If none is constant, every old letter from W
was indeed I for this comparison. Occurrences
of such letters elsewhere can be omitted or
retained as in section 1. Dropping repeated
indices within W or within U was justified
for **each input of the child** by the same
unary argument. This equality of values lifts
through E by substitution. We do not contract
repeated applications of a free variable as
an equation of open lambda terms. Finally the
inside shift depends only on the outer scan.
These comparisons prove the rule at both levels.

For n tracks and k slots it suffices to use nk
placements. Keep the first placement of each
index on each track and take the union. Other
placements can be deleted. Each was behind an
identical index wherever read. This holds before
and inside, also when the slot is a constant.
Gaps between kept placements can carry arbitrary
words in the older names.

### Why the outer list matters

Take `K a = λz.a` with z fresh and

```text
E = C I (λx.C (K (w x)) (K b)) .
```

For `C = λu v.u (g (λy.v y))` the result is
`g (λy.w y)`. With `C = λu v.g (λy.v y)` the
inner call instead introduces another g. Thus
the same occurrence of slot 2 under g passes
with outer list 1 and fails with the empty
list. More generally insert old unary letters
to give `C = λu v.a (u (d (g (λy.e (v y)))))`.
The outer word is a d. The inner word before
dropping shared letters is e a w. Omitting a
in the latter is valid. Omitting the use of
slot 1 in computing the table is not.


## 3. A bounded step with several children

At a single step we may have several holes Cᵢ
of the indicated types, each with its own child
diagram. For each input there is at most one
possible source of g or p, either the operation
itself or one of the children. At that input
only this source can contain the indicated
symbol. At the other children the form is dark.
A before or inside hit is required at an input
with a source. The operation can also have
finitely many fresh free names w. Its size
and number of holes are bounded, but the words
in the children are not.

Take disjoint names in separate children.
Fix a bounded selection of slot placements
per child as in section 2, including all keys
on their paths. Make the usual global cuts
at the selected numbers. Each old track has
only boundedly many intervals of unselected
letters between the placements, including
the two end intervals. Do the following on
each input separately.

1. Use one fresh unary marker per interval
   on each child track. Use that marker in
   place of the whole interval, including
   when it might turn out empty. Leave the
   designated indices at their exact places.
2. Normalize the operation on these bounded
   descriptions. Require the indicated form
   in section 1, checked on identities.
   Keep first readings of markers and fresh
   w. In the before case discard repetitions
   of markers across the divider at g, taking
   the outer reading first.
3. Substitute the actual intervals for the
   remaining markers, in this order. Give each
   new w its own line at its first emission
   per track as in a [bounded individual
   step](dense.md#7-bounded-individual-steps-between-intervals).
   Choose the outer copy when a fresh w
   occurs on both words of a before pair.
   Omit any marked interval never read.

A marker stands for an arbitrary unary
composition, including I. Thus evaluating
with the marker and then substituting the
composition is exact on values. In particular
when an under-g calculation needs a child
word twice, the first marker can account
for an entire repeated interval. Intervals
are read **as units**, with no index inside.

### Making a finite diagram

Keep the initial entries, or their pieces
after the global cuts. A single output track
must use any one such piece at most once.
For a child with just one word at this input
this follows from keeping first readings of
its markers. A piece is wholly within one
interval of that track.

Suppose instead the child gives a before
pair. It is the only source of g. Every
old outer interval of this child is read
on the parent's outer word. To see this,
replace the g head by z in that child as
before. All the other supplied expressions
are dark apart from their interval markers
and w. The result has to reach z. At that
invocation the whole outer word of the
child is traversed, including every marker.
No inner marker has yet been used, since
only the erased g argument contains them.
An outer marker can therefore be dropped
from the parent's inner word. The two
tracks of that child cannot send two
pieces of the same entry to the same new
track. Different children have disjoint
base entries. This proves the required
property even when the two tracks in a
child use a common line.

Move each retained interval in its own
order. It is a bounded list of fixed
lines and lists of keys after the cuts.
A shared list still increases on every
track using it. Different tracks can
receive different intervals of a child's
word. For old point types compute the
surviving positions by the comparison
with the cuts and the order of markers,
taking a first reading if needed. An
unread name can be dropped. The orders
and cuts are finite data. For soundness
lift all requested old points together
with the selections. The marker calculation
is valid on this joint family. Split each
new w in its own order for the requested
copies. Conversely a concrete family
determines just such interval cuts. This
proves both directions for an individual
step.

## 4. In an ordinary interval

Allow the outer tracks of dark inputs to
stop. Require all tracks with a source to
pass, using the test of section 2 at the
inner tracks. Assume the empty outer word
of emissions is common to all outer tracks,
with an empty probe that passes everywhere.
A common first gap on the outer tracks alone
serves as a reserve. It is implemented by
putting a unary name around the whole body.
New common initial names are treated as
already read, on the inner tracks too,
by section 1. There is no independent
initial emission on an inner track.
There need be no reserve on an inner
track because it cannot stop.

The [interval proof](common.md#2-decompose-a-concrete-interval)
applies with these changes. We spell out
the dependence between tracks to avoid an
incorrect independence assumption.

* Whether a selection is allowed and what it
  emits are finite tests on the orders of the
  selected indices. Unselected copies pass
  straight through. At a first index in U
  the emission is a table entry depending
  on the final outer index list. At every
  replay all selected orders are preserved,
  including those on the outer track.
* In the projections, only tracks with a stop
  can be shortened. These are dark inputs.
  Their scans depend just on their own
  prefixes. **Neither** member of a before
  pair can be cut. The two complete selected
  orders on that pair are therefore preserved
  when a mark is hidden or a region suppressed.
  This is all the locality required by the
  [projection induction](common.md#4-the-projection-argument).
  In particular if the same placement occurs
  on an inner word and on a stopped reader,
  the latter's clip does not change the
  inner response.
* At a root of the passing calculation the
  colours still record each actual list of
  first emissions. Restoration replays a
  comparison of positions, keeping the full
  orders of the selected names. It does not
  move an index from a before outer word
  to its inner one. The same observation
  applies to the [transport of scripts](offers.md#transport).
  In the proof comparing a physical and
  compact path, guards therefore see the
  same two words of indices at every use.

Consequently we have a finite interval
calculation with an arbitrary number of
such pairs. It takes a finite input
diagram, permits the above steps in any
finite sequence, and returns finitely many
diagrams. The joint realizability and
coverage have exactly the meaning in
[the common case](common.md), using the
lower bounds of section 1 here.

## 5. A join which uses a dark word twice

Let `C = S → S → o` and consider

```text
Y c d = c (λx.d (K x) (K b)) (λx.d I (K x)) .
```

The types of C and `C → C → o` have orders
three and four. At the first input let

```text
c u v = A (u (g (λx.B (v x))))
d u v = D (u (E (v b))) .
```

The outer word is A D and the inner word
B E, after ignoring D the second time.
At the second input exchange the two
roles. Use `Y′ c d = Y d c` and put the g
in the second callback while keeping A,B
in the first and D,E in the second.
The outer word is D A and the inner
word E B. Both words use the same dark
child, with the first of its slots
cutting off the later interval at the
first call. With identity fillings both
answers are `g I`.

The [program](paired.py) uses one term

```text
λy e f A B D E.
  y (λu v.e A u B v) (λu v.f D u E v)
```

of order five. The supplies e,f take
four unary inputs. At the live call use
the displayed g expression, at the other
the displayed dark expression. In the
inside tests take the live expression to
apply all four letters to p.

Run `python3 -B paired.py`. It checks
16,711 comparisons with direct open
normalization, of which 4,541 pass the
before test and 12,170 are blocked.
In 63 generated or specified contexts
the inner answer for some slot depends
on the outer list. It checks 1,600
interval joins, including the two-sided
use of dark words. There are 442 accepted
pairs in that sample, three using dark
letters on both sides. The displayed
example has a separate check, two
swapped orders, four closed rows with
two evaluators and one packed equation
at J. The seeds are 211223 and 211224.
These are bounded checks of the word
operations and no Lean verification is
claimed.
