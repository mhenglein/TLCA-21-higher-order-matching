# Keeping some higher-arity slots through recursive calls

**Mathematical lemma for review at J.** In the [calculation
with unary parameters](colours.md) allow a bounded number d of
steps on **each syntax path** where all the new slots may
instead stay in scope at their original arities. Here d is any
supplied natural number. The resulting finite calculation is
sound and covers this enlarged syntax. There is no bound assumed
on the number of intervening steps with unary interfaces.

The distinction is between new slots kept for arbitrary later
use and the slots internal to a fixed implementation. A kept
slot can be called throughout the rest of the body, at different
arguments and inside other callbacks. There is no fixed list of
uses. [Saving the first selector](cache.md) gives a situation in
which the lemma yields a computable sufficient bound.

### Why this needs a proof

If the earlier variables are all unary, one input to a ground
body gives a word, or two words at a surviving g. A binary slot
has a tree with several possible paths. We make a separate
input to the child calculation for each required test on this
slot. The difficulty is putting the answers together again.
Actual arguments to the slot can contain calls to the very
same child and can remember older ground binders.

Use two calculations. With the source off, recover the
ordered word **up to** the possible source. At each exposed
slot we will use both a test with a pin and one without.
Then with the source on, determine a set of names sufficient
to pass. At g this second calculation requires no order.
A word on the parent can now be a concatenation of several
child words. Section 5 explains how to use those concatenations
in an interval with no bound on its length.

## 1. Syntax and invariant

Use one atom o of order one. Arrows have order the maximum
of one plus domain order and range order. Use αβη equality,
long forms and simultaneous substitution avoiding capture.
Write `S = o → o`, `g : S → o`, `I = λx.x`, `J = λg.g I`.
The goal at ground is `g I` before and p inside. Use the
spare b and the closing and pure inhabitation conventions of
[the two levels](rows.md#1-terms-and-levels). Interpret all
comparisons by preservation of hits including the shift from
before to inside. A dark input has just b, as obtained by
replacing g by `λv.b` and p by b.

Use globals of orders through four. There is a finite library
of [operations with unary interfaces](colours.md#3-a-finite-list-of-operations-for-the-syntax).
Such an operation can have several children, each abstracted
over a bounded number of unary parameters. Besides these use
an additional kind of node

```text
y (λf₁.M₁) ... (λfₖ.Mₖ) .
```

Here y is one global, each fᵢ is a whole list of fresh slots
of types `oˢ → o` for s ≥ 0, and Mᵢ is a ground body. Call
this a promotion. Its children have the variables in their
own list added to their globals. Keep all other variables
including older unary names in scope. Charge one unit of d
to **each** child. Allow arbitrary words of the older unary
names above nodes. Promoting only one chosen child is included
by promoting all and using bounded expressions in the others.
All vocabularies used in a bounded number of promotions are
finite, up to fixed names for these new globals. They may
include further fixed operations using those globals.

We use the [colour invariant](colours.md#6-the-finite-calculation).
A colour requires one of the following on specializing the
globals, with older unary names left free.

```text
dark                  W b
active inside         W p
active before         W (g (λx.U x))
```

There is no direct use of p or g by the body. W and U are
words of the free unary names, outermost first. The promise
is a **lower bound on all assignments** to those names, also
on shifting before. For coverage consider a concrete expression
which succeeds on the active colours when the names are I.
One obtains its displayed forms up to the [word conventions](paired.md#1-what-is-being-read)
and one common substitution of words for the names across
all colours. In particular first repetitions can be discarded,
the order of U is immaterial, and U can repeat letters of W.
This last fact requires that every letter of W passes whenever
the test under g matters.

For the existence direction the unchanged word on a dark
input matters, even when its endpoint is b. The calculation
may also return shorter dark promises. On every output
diagram any finite disjoint demand can be met jointly by a
single expression. As in the unary argument, we only require
that a printed expression be a valid solution in the given
context. The shortcuts with fixed queries do not have to
preserve the input syntax or the accounting of d after
expansion.

## 2. The dark calculation at a promotion

For one parent colour take the dark global tuple. Write Cᵢ
for `λfᵢ.Mᵢ`. Normalize the dark y with placeholders Cᵢ
at its arguments. This gives a fixed finite expression over b
and the Cᵢ, with only ground binders within it. For instance
an argument F to Cᵢ is an abstraction on s new ground variables
and can call any Cⱼ under the abstraction. We compute from its
body **first**, on this finite syntax. Nothing in the
calculation unrolls a recursive definition.

For a subexpression with temporary ground names z, compute a
word on older unary names ending in b or in one of z. The
guarantee is at the inside level, including on all assignments
to z. The variables and b have the indicated empty words.
At a call Cᵢ let the already computed arguments be

```text
Fⱼ = λz′. Aⱼ aⱼ .
```

Here Aⱼ is a word. The endpoint aⱼ is b, a name bound
outside Fⱼ or a member of the fresh block z′ for Fⱼ.
In the last case call it a projection. In particular an
older binder never counts as a projection of this argument.

### Reading a call

Start with an empty partial list σ of projections of slots of
Cᵢ. Give the child its older globals dark. Extend σ by misses at
every other slot. Do the following at each stage.

1. Ask for the child's dark word `Bσ b` on this tuple.
   Append Bσ. It is always permissible to stop at b.
2. To visit an unassigned slot j, ask also for an active
   inside answer `V p` on the same tuple with just j
   changed to the constant p at its arity. Require

   ```text
   support(V) ⊆ support(Bσ).
   ```

   Support means the set of names occurring in a word.
   Append Aⱼ.
3. If aⱼ is b or an older name, end with this endpoint.
   For a projection, give j that projection in σ and
   repeat step 1.

Take first readings in the resulting concatenation, or
keep repetitions as in section 5. There are at most as
many visits as slots. These requests are ordinary inputs
to the child with its extra globals. In particular we use
a **live pin at a promoted slot** on a query even when
the parent input was dark. No such pin is available to
the syntax being synthesized.

### Soundness

Fix an assignment of the older unary names to identities
and constants. Assume all words appended so far passed.
The actual arguments at the assigned slots then dominate
their projections. A hit in Bσ gives a hit even with every
unassigned slot missed. If Bσ passes, all of V passes,
so a constant hit at j suffices. A hit in Aⱼ makes Fⱼ
at least this constant. If Aⱼ passes, either the endpoint
gives the indicated constant independently of the new
arguments, or Fⱼ dominates the stated projection. In the
last case the induction continues. At a first miss there
is no positive obligation. This proves the guarantee,
including when the same child has been used to compute Fⱼ.
Abstraction over the temporary names and the substitution
order justify using argument lower bounds. At the final
ground root the endpoint is b.

Both tests matter. For the body `c f = f b` and an older
unary variable u, `u p` is a valid lower bound on `c (K p)`,
where K denotes a constant function. On `c (K b)`
the actual word is empty. Inserting u there because of
the positive test alone would claim a hit with u constant
p. The support check rejects this inference.

### Coverage

Use the actual expression and its open words. At a given
σ leave unassigned slots free in the child and normalize.
After a unary word the head is b or an unassigned slot.
That initial word is exactly Bσ up to first readings. For
a slot head j, replacing it by the constant p gives exactly
that prefix on p. Use this test, then append the words from
its supplied argument. When the argument transmits one
of its new binders, giving the projection to **every** use
of this slot is correct for the rest of the calculation.
The first reading of Aⱼ has already been paid. Repeating
it later adds nothing. Equivalently, after crossing the
prefix give every letter already read I. This erases
only repetitions. A previously unseen letter cannot then
disappear from the prefix order. One may see this also by
carrying the full repeated word on each restart and taking
first readings at the end. A constant at the first use
would have stopped there already. This proves coverage by
induction on the expression for y and the number of unassigned
slots. It includes first readings inside an argument that
returns an older ground name.

At the root we have the outer word W. Supplying actual p
or g in the globals cannot change the part above that
source in the concrete open form. Erasure of a normal
p or g head replaces the whole head by b and cannot
expose another name. For soundness the dark guarantee thus
obtained always applies on shifting. It also suffices to
supply a before hit at a constant older letter of W. Indeed
`W b` is dark as an abstraction on the older unary names,
of order at most three. Apply the [erased comparison](sparse.md#1-inside-observations-of-an-erased-argument)
to that abstraction, using restoration for the actual
right side. No before success under g has been inferred
from the dark calculation.

## 3. The success test at a promotion

For each **active** parent colour choose a finite sufficient
set of positive tests on the arguments Cᵢ of the actual y.
Use [the finite data](rows.md#2-computing-the-finite-data).
For example try the full sets of positive tests of all
tuples on which y succeeds. At each test add a child
colour with the specified tuple at its new globals.
Keep actual older globals on tests at the parent level.
On shifting a before test use their dark values inside.
The new globals can receive constants as well as projections.
A before constant hit can be represented by `K (g I)`.
All the calls needed in sections 2 and 3 thus ask for finite
lists of the same form as at entry to the lemma. Different
colours can be different tests of **one** child.

On each such test use an active child word or pair. Put
all their letters in a list L, in any one order given by
concatenating the displayed words. For a pair include both
its words. Require the following with W from section 2.

* Inside, require `support(L) ⊆ support(W)`. Return `W p`.
* Before, return `W (g (λx.L x))`. Extra copies of letters
  in W inside L do not matter.

To justify the rule, if a letter of W gives the first
constant hit, section 2 already suffices. Suppose every
letter of W passes. For an inside hit all letters of L
now pass as well. For a before hit on the proposed form,
every letter of L must pass to obtain x. Therefore on
each positive test we have its hit. In this comparison
all other old unary parameters could even be given the
miss. This works also at a shifted test where projected
letters still project. The sufficiency check gives the
desired result. The shift of the proposed before form
was already proved in section 2.

For coverage take the actual specialized body. Give I
just to the letters of W inside or of both W and U before.
Give every other older name the constant b. The actual
output still succeeds. Use the full positive tests of
the child values with this assignment. Each meets its
test also with all letters I. Its actual open word or
pair can only use letters given I, since a constant b
anywhere in those words prevents the corresponding hit.
Thus the inside condition holds. For a before answer this
gives `support(L) ⊆ support(W U)`. Every essential letter
of U outside W was included too. Otherwise making that
one letter constantly b would preserve every selected
test while contradicting the actual answer under g.
This proves coverage with exactly the required supports.

The proof of this last assertion uses the actual words
before they are represented by diagrams. If the path to
this promotion already used [tags](colours.md#4-one-source-per-colour),
first restore the global supplies in its subtree. This
gives the same W by erasure. In a successful form with
free unary names it preserves the whole surviving source
and both words. Indeed in a fully supplied long form
tagging merely cuts some g or p heads to b. It cannot
expose a new surviving source or change the route to x.
Conversely, given an open active child result, tag the
single application from which its source came on this
test. Substitution in the conversion with the letters
left free preserves its words. Independent input colours
can tag different occurrences of a promoted variable.
On reconstruction one restores that variable everywhere.
No uniformity of the tag across the different formal
slot assignments is required.

## 4. Sharing and the support checks

Try the finite choices of section 2, including which slot
to visit, the terminal choices and the menus of section 3.
These determine the enlarged input lists. They precede the
recursive calls on budget d−1. A slot may occur in different
positions in different probes. Every query on a child goes
to the **same** calculation of that child. For fixed choices
of its resulting diagrams take their disjoint product. At
this point treat every component word of every child as
a separate list of positions. The convention for pieces
of one word is given in section 5.

Close the product under splitting and taking first
positions of disjoint points with one common filling.
This is the [finite minimum operation](runs.md#operations-on-these-descriptions)
on the diagram. It includes identifying names from
different children. To keep one output point, at most
one ingredient per winning list is needed. Choose their
bounded joint comparison. All winning positions are
inherited. Conversely one can realize a finite family of
such comparisons by reserving those positions and choosing
the remaining witnesses disjointly, using the extension
property on every line. Discard unused points, including
those with no surviving position, by giving them I.

All support inclusions are now **individual tests on a
point type**. Check membership in a concatenation by
membership in any of its pieces, retaining the first use
when desired. Exclude any type violating an inclusion.
This works for any demand from the restricted diagram.
For coverage, split each chosen child point according to
its promised filling word on the actual older names and
give the same letter to all the resulting copies that
require it. Take their minima. This recovers the actual
supports simultaneously, even when two child descriptions
originally used different aliases for the same letter.
Testing inclusion before these identifications could
lose a solution. After forming the parent display one can
again split names and postpone the final joint filling
as in [the unary invariant](colours.md#precise-invariant-for-the-older-names).

These tests use only projections and constants on the
promoted slots, including on shifted inputs. A computation
requiring exact negative tests of a synthesized child's
open behaviour would need more than the stated promise.
For example, to transmit the identity under g it is not
enough to observe the failure of a probe in one proposed
lower table. We used the separate **positive** menu
of section 3 instead.

## 5. Keeping several pieces in a word

A word can use several child lists, even several lists
from one diagram sharing the same ordered set of keys.
They cannot be replaced by independent orders. Instead
keep a finite concatenation of **pieces** for each word.
Use one track of [the position diagram](faces.md#2-ordered-positions-with-bounded-nesting)
for each piece. In particular each key set still occurs
at most once per track in that construction. An older
name has at most one reading in each piece. It may have
several in a word. This is harmless because the word
has the same value on taking only its first readings.
Take minima separately per piece.

On concatenating, give each appearance of a child piece
a new output track with the very same positions and keys.
A type present there has those positions on all copies.
All copies can be lifted to one old demand. Keep the
positions on every appearance, or drop a whole repeated
appearance of the same piece in the same word. Never
sample several unrelated instances in place of a shared
one. Where a word or piece is discarded, restrict types
to the retained coordinates. As usual extend their finite
demands with unobserved coordinates before applying the
old joint promise. Hidden coincidences within a point
remain allowed.

Here are details checking the [interval lemma for pairs](paired.md#4-in-an-ordinary-interval)
with this convention.

1. A placement gives one index to an entire name.
   Read the ordered pieces of its word in succession.
   Keep the index list between pieces. Repeated indices
   have no effect. The inner probe uses the **whole**
   outer list as before. Unselected names keep their
   occurrences. Put each first emission at its triggering
   placement in its own piece. A track can fail to emit
   because its name has already been emitted earlier
   in that word. This is decided on the bounded selection.
   The scan uses at most the number of pieces times the
   number of indices in placements. A bounded join on
   unary slots cuts pieces at these same placements and
   uses one marker per remaining interval, as in
   [the bounded join](paired.md#3-a-bounded-step-with-several-children).
   Each transported piece or interval costs at most
   one piece per appearance. All counts are effective.
2. Over an ordinary interval keep the same pieces.
   The common front reserve can have a new first piece
   on the outer words. The initial emissions are accounted
   for there as in the [paired calculation](paired.md#4-in-an-ordinary-interval).
   On a dark word with a stop trace its last final
   position. If necessary include a common front copy
   throughout by splitting the reserve. No trace crosses
   between pieces. At a first emission its parent is its
   triggering placement on this same track. Cut this
   word after the mark from the start, dropping all
   pieces to its right. On the marked piece protect
   exactly the prefix through the mark. All earlier
   pieces pass. This is precisely the [prefix reduction](common.md#2-decompose-a-concrete-interval)
   on the concatenated word. Removing occurrences in
   later pieces cannot change a first reading in the
   protected prefix. In the finite calculation
   one may guess the final piece and permit such prefix
   weakenings on dark words.
3. In a fixed stable part only the last retained piece
   of a given dark word can have a marked end. In
   [the projection proof](common.md#4-the-projection-argument)
   each suppression on a marked track drops a suffix,
   so it drops a suffix of the whole word. On each
   other track the selected orders stay unchanged.
   Therefore on any retained event the earlier pieces
   affecting it have exactly the same selected indices.
   The separate inner probes have no shortened outer
   word. This proves the prefix property for all
   projections, including the calculation with no mark
   showing. Marks on one site count actual piece readers.
   Their changes are bounded by the same formula with
   the number of pieces for n.
4. For every passing operation and replay the tests
   use the joint orders of the placements on these
   tracks. Concatenating in the prescribed order gives
   every needed comparison on a word. The [passing
   proof](restore.md) and [transport of the marked
   calculations](offers.md#transport) use no independence
   of the emissions on different readers. When retaining
   first emissions they use the same placement positions
   and readers and the lists given by this joint test.
   An unwanted reading must lose on its own piece if
   kept in a minimum. We need no extra permission for
   losing against an earlier piece. In coverage the
   concrete convention keeps unselected older letters
   on every piece where they occurred. It discards no
   individual reading on the ground that another piece
   would also have worked.

Thus an ordinary interval does not have to multiply
the number of pieces at each step. Bounded intervening
joins and the recursive calls have computable finite
numbers of pieces at their outputs, starting from their
child diagrams. No uniform bound on the length of a
word was used.

## 6. Termination and scope

Use lexicographic induction on

```text
(promotion budget, number of active colours, number of tracked colours).
```

Follow the [colour recursion](colours.md#6-the-finite-calculation).
In a region with no active colour use its dark shortening.
A total separating query uses smaller colour sets.
A promotion can always be a seed with children computed
on the smaller budget, regardless of the possibly larger
sets of colours there. A unary operation which owns a
source or divides the active colours uses smaller active
sets in all its children. With just one child containing
all active sources, a stopping empty probe removes at
least one dark colour. The remaining single-child
operations form an ordinary interval, where section 5
applies. These cases cover every finite successful
syntax. When the budget is zero there is no promotion.
The comparisons of the preceding sections and the
original unary operations prove soundness by the same
induction.

This proves the lemma. It is essential to supply d or
prove a bound for it separately. This lemma by itself
does not decide unrestricted order five at J.

## 7. Checks

Run [promote.py](promote.py) with `python3 -B`.
With seed 211206, 2,160 applications with one to
three callbacks gave the same reduced outer words by
the probe calculation and by typed normalization.
There were 5,577 slot visits, 1,421 with a projection
already recorded at that call. The argument of a
visited slot ended at an older binder 1,253 times.
The longest concatenation had 17 pieces. Repeated
letters in concatenations occurred in 1,303 cases.

For a binary and a unary slot the script takes the
[45 before and 24 inside tables](rows.py) with six
unary names added in the expressions. On four contexts
there are 276 parent tests, 76 before successes and
26 inside successes. The full positive menus and
the support test agreed for all 6,528 masks on these
successes. In 72 cases letters beyond the outer word
were needed and in 39 some positive child test at all
identities disappeared on the required mask. The
last control checks the need for the dark test in
section 2. With seed 915 another 2,000 scans on six
pieces each, including 1,068 stops, agreed with a
single scan. All 12,000 prefixes retained the expected
positions. These are local checks. No implementation
of the entire interval construction, Lean verification
or independent review is claimed.
