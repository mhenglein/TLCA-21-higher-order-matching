# Following a read made only under g

**Update.** [Changing the witness](older.md) removes
the second hypothesis below. The example in section 6
still shows why counting sites in the given answer fails.

**Ordinary return bound for review.** At `J = λg.g (λx.x)`, two
requests can force a saved local selector by using opposite arms at
one written occurrence. An earlier use can disappear on the way to a
later one. This note gives a finite test that prevents just the losses
that matter to this count. It allows many changes of arm on the way
**to** g. There is also a condition on where the surviving g can come
from, or on one of the two inputs.

* With one binary and one unary slot, **251 of 285** productive
  dark tables pass the new test on reads. This includes **all eight**
  tables excluded by the [simple two-slot probe](filtering.md).
  Of the 170 admitting a forced change of branch, 136 pass.
* For example, take any number of such parameters and requests,
  with supplies from the 251. Also allow arbitrary dark parameters
  through order three. Let the only other parameters always supply
  g at the head after their leading lambdas. Then the source
  condition holds and there is a computable sufficient bound.
* More generally the theorem allows multiple callbacks, arbitrary
  arities and an unrestricted initial inside list. With one
  [path input](paths.md#1-a-finite-test-on-each-inside-tuple)
  in each conflicting pair, the condition on sources can be
  dropped.

Here a dark supply has no g or pin. The 251 count concerns **one
local test**, not a new classification of the decision problem.
For the proof in this note check both hypotheses together.
Section 6 shows why just following the late reads can still leave
unboundedly many conflicts. This is a draft for
[issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9)
with [finite checks](late.py). There is no Lean or independent
verification of this argument. The general simultaneous bound at
J remains open here.

## 1. Tests and theorem

Use one atom o of order one. Arrow order is
`max(1+domain order, range order)`. Terms are in long form.
Use αβη conversion and simultaneous substitution avoiding capture.
Write `S = o → o` and `I = λx:o.x`. Then `g : S → o` and J
has order four. Take a [prepared list](rows.md#3-removing-nesting-from-the-input)
for one unknown of order at most five. Its ground body has the
leading parameters, called globals, and a spare b. It cannot use
g or the pin p. The [open and pure conventions](uniform.md#1-scope-and-the-spare)
include the separate check of inhabitation in the pure case.

Each of q **before** requests a supplies the globals over b,g and
requires g I. Its erasure dₐ sets g to `λv.b`. Each **inside**
request supplies them over b,p and requires p. The number of
initial inside requests is r. Leave them inside. A local takes
ground arguments only. On a quiet test it is a projection or a
miss, the constant b. Inside also allow a hit, the constant p.
Comparisons are the [positive comparisons](rows.md#1-terms-and-levels)
on denotable values, including erasure when comparing before.

Write the types of a global y and its arguments as

```text
y : C₁ → ... → Cₖ → o
Cᵢ = B₁ → ... → Bₙ → o                Bⱼ = oˢʲ → o.
```

The list of arities depends on i. Empty lists are allowed. Call
a pair of distinct before requests **eligible** if at some y,i
they can use different projections of the same fresh slot of
argument i. Use exactly the [test for possible directions](sites.md#1-data-and-statement)
there. For clarity, on a take the dark value of y from dₐ.
Require a successful application with g allowed just in argument i.
Take a met sufficient [sparse move](sparse.md#2-the-finite-menu)
with a continuing test on i at a quiet vector δ. Count a direction
in δ if changing just that slot to a miss loses the quiet hit.
Take all such directions on all such applications. The other
request may use a different tuple and move. Let E count eligible
unordered pairs.

### The test on reads

On each request occurring in such a pair, use each dark y and
each successful tuple just described. Denote its arguments by c
and its active argument by cᵢ. Normalize with the formal slots
free, so every argument has a first-order body with possible
occurrences of `g (λx.…)` in cᵢ. Cut **any** set of ground
subtrees in this forest to b, obtaining c′. Write B for the
test of equality to g I, and H for having head g. The latter
is the inside test obtained by replacing every g by `λv.p`.
Let Y be this dark value of y. Require for every met move

```text
H(Y c′) and not B(Y c′)    imply    H(c′ᵢ δ) and not B(c′ᵢ δ).      (1)
```

Here and below Y c′ means application to the whole tuple.
A dark head needs a quiet continuation, since erasing g in
the arguments preserves all shifted tests and leaves no source
of g. Only i can supply it.

### The test on a third request

For distinct a,w write a → w when both of the following are
possible at some **same** y,i.

1. The actual value of y on a gives g I on a tuple of dark
   arguments. Making argument i constantly b loses that hit.
2. The dark value on w gives g I on some before tuple with g
   allowed only in argument i.

Use separate tuples in these tests. For every eligible pair
a,a′ require at least one of the following.

* At least one of dₐ and dₐ′ passes the
  [path test](paths.md#1-a-finite-test-on-each-inside-tuple)
  at all its globals.
* There is no third request w with both a → w and a′ → w.

The second alternative is automatic if every possible source
global has constant erasure at every request. The whole before
list can use the same source symbol in many places. The
condition refers to requests and argument indices, without
a guessed syntax or placement of sources.

### Bound

Put

```text
K = max(1, max over y of ∑ over arguments i of ∏ over slots j in i of (sⱼ+1)).
```

Under these tests the [bounded promotion calculation](promote.md)
needs at most

```text
d = q + q E K                                                       (2)
```

promotions on any syntax path. This gives a computable sufficient
bound on simultaneous local returns in the original rules. A
promotion keeps the slots of an argument at their original arities.
The number of unary names is unrestricted. As in the
[earlier count](sites.md) this is a bound before expanding the
implementations of the operations.

## 2. Effectivity and the descent property

Ordinary positive tests, including those for eligible pairs and
a → w, use the [finite tables](rows.md#2-computing-the-finite-data).
For (1) it matters that the two tuples come from **the same**
terms by cutting subtrees. Here is a direct closure for one
argument.

Above the first g use b and the first-order slots as heads.
Under the first `g (λx.…)` use the same grammar with the
ground x added. Replace every deeper g head and its subtree
by b. This preserves the comparisons in (1). In a test of g I,
a second g in the body cannot return the bound x. On erasure
it disappears and in the head test it is already below a
discarded head. Equivalently, at the second level g has no
positive ground result. The change preserves the tests even
on nonquiet slot assignments by the two-level comparison.
It commutes with taking cuts, ignoring cuts inside discarded
subtrees.

Under g, close the pairs of inside tables, original and cut,
starting with b,b and x,x, where x is the pin. Use the same
slot at a parent in both components with the paired children
in order. Also allow setting the entire second component to
the constant miss. Above g keep triples

```text
(original before including shift, cut before including shift,
 cut with g replaced by λv.p inside).
```

A surviving g node gives the two before tests obtained by
testing its body inside on the shifted slots. Both shifts of
this node miss, and its third component hits. Also include the
constant b triple, the simultaneous slot operations and the
option of cutting the last two components to a miss. For a
dark argument omit the g rule. The sets are finite. Induction
on trees and on additions to the closure gives exactness in
both directions. Combine the argument choices independently.
In particular allowing multiple cuts does not require a bound
on the number of copies of a site.

Every dark global through order three passes (1). Its arguments
can bind only ground slots. On the quiet success the active
argument therefore has g at its root with its own variable x
as body. A cut that keeps this quiet hit leaves that argument
g I. The head of the dark global is an application of this
argument, as another argument with only ground parameters
could at most return one of its ground inputs or b. More
precisely, after substituting all **other** arguments, leave
the active argument free. Each use of this argument is then
an application to ground inputs. A cut in another argument
can stop the route to it at b but cannot select a different
route. A surviving head g in H must still come from this
argument. If the cut removes its g, H is impossible. Thus a
surviving head and a lost hit give exactly the indicated
quiet loss. This reasoning also follows by leaving the active
argument as a fresh rigid symbol and noting that a pruned
projection on ground inputs is the same projection or b.

**Reading a site.** Apply the [tag convention](sites.md#2-marking-and-moving-a-set-of-requests-inside).
Surround any chosen written ground result by a fresh unary tag.
On a successful before request, leaving such tags free gives

```text
W (g (λx.V x))
```

for words W,V. Setting the tags to identity deletes just
these unary nodes. Call a site **late only** when its tag
occurs in V and does not occur in W. Equivalently, setting just
that tag constantly b preserves H and destroys B.

At a dark head, normalize its arguments with the one tag
free and the new slots free. Deleting all copies of the tag
by identity gives the original tuple. Setting it constantly
b cuts a set of ground subtrees of that tuple. This works
also when the site is under further binders or copied into
different branches. Therefore (1) says that a late-only
site is still late only on the continuing quiet child.
In particular it must actually be in that child. At a
local projection the same assertion holds by following
the chosen arm.

This direction of implication matters. A late use in an
extra invocation can vanish entirely on the quiet child.
Section 5 gives such an example.

## 3. Preparing the sites that can be counted

We use the [moving and local replacement rules](sites.md).
Here are details of a preparation needed for the new count.

Start an interval of descent with a fixed nonempty list Q
of surviving before requests, any current inside list and
a successful body. Restart with a new interval on a strict
loss of requests. The older locals are quiet on Q. For
each a in Q, mark the one written global occurrence
supplying the surviving g. Give the occurrences different
rigid names for g before computing this. Identifying the
names in the long form cannot erase a ground head, so
exactly one survives. Erase g at every other occurrence
on this request. Inside use the actual inside values.
These annotations preserve the result and restoration
preserves hits. Keep the marks during this interval.

**Replacing parts without a mark.** At entry replace every
maximal ground subtree containing no mark, below its enclosing
lambdas, by a first-order tree on the available locals, b
and the fixed binary ground queries of the
[inside calculation](cuts.md#1-a-fixed-finite-family-of-global-tests).
For this preparation alone, keep the query implementations
as symbols with their computed tables. They have no local
arguments besides their ground branches.

Indeed ask to preserve every inside hit of this subtree
on the finite pool of inside inputs, including dₐ, and
**all** assignments of its free locals. The old subtree
suffices. The [inside construction](cuts.md#2-a-finite-obstruction)
gives this form of tree, regardless of its size. On dₐ use
the declared choices or misses of the queries, also at
the dark before evaluation. At a subtree with all its
globals erased, the inside tests on dₐ suffice even for
before results on arbitrary slot assignments. A denotable
first-order before entry is a projection or a constant
in the positive comparisons. Replace a constant hit by
the inside constant at p and a miss by the inside miss.
A ground tree over these entries and b then hits inside
exactly when it hit before. This also follows by normalizing
the dark subtree with its locals still free. The shift
itself is among the required inside assignments. Hence the
replacement is sound under all the enclosing applications,
including repeated uses of the subtree. Real implementations
of the queries can be restored at the end. There are no
additional before marks in these first-order trees.

**Active marks really stay on the path.** From any cut in
this interval follow one request to its mark in the prepared
body. Before reaching it, a local follows a projection. A dark
global has g available in only one argument and sends a
quiet continuation to that argument. Otherwise erasing g there
would preserve the hit despite removing its only possible
source. Thus every ancestor global on this path actually has
a successful dark application with g confined to that child.
At the mark itself the arguments have no remaining g for
this request and only shifted tests are needed. These facts
apply to each request separately even where the paths differ.

**Which steps retain a block?** Take the sparse moves as
in [the earlier argument](sites.md#4-keeping-a-block-only-for-a-conflict-at-one-site).
When every child loses a request, allow a promotion and restart
the intervals. Otherwise there is a continuing child for all Q.
On that child's successful body look at each written use of a
fresh branching variable. The before readers of a selected
ground argument are exactly the readers taking its projection
at this occurrence. A conflict means there are readers taking
different arguments.

* If an arm in a conflict is read only by early readers,
  apply the moving rule there. Use a promotion and decrease
  the before count on both new problems. The rule uses a
  separate answer for the proper subset of early readers
  and a unilateral replacement of that site by a fresh
  unary variable in the other problem. Its correctness
  uses the first read **before** g.
* Otherwise for a conflict choose two readers on opposite
  arms which are late only. Use a promotion and charge
  it to that pair and the head at this written position.
  The pair is eligible, since missing that variable at
  the quiet test would kill the read. Each of the two
  selected argument sites is late only. The head itself
  is late only on both requests, since all copies use
  the same respective quiet projections.
* With no conflict use only unary arguments. At each
  occurrence keep its unique selected direction j, choosing
  arbitrarily if unread. Use a unary name implemented by
  the raw slot with the argument in position j and a
  common inside answer on the other arms. An opposed
  projection inside becomes a hit. Before, give the name
  identity at the correct direction and a miss elsewhere.
  Ordinary unary and ground slots also need only unary names.

Within an interval these last changes preserve all surviving
before readings, including their phase. At an unread
application the discarded branches were not read there.
At a read application the same branch is taken. One can
first set the tags of the unused subtrees constantly b,
then delete the retained projections. On no before request
does this introduce or move a g. In particular already
counted heads still have the same late-only witnesses after
these changes. No higher syntax is inserted into the
continuing body by the unary names. The implementations
are outside that body. The changes preserve the first-order
form in every subtree prepared without marks.

## 4. One count at the last charge

Fix a path of the constructed expression and an interval
before the next strict decrease of the before count. Fix
an eligible pair a,a′ in this interval. If it has charges,
take the cut in the continuing body **just after its last
charged promotion**. Consider all the heads charged to this
pair in the interval.

At this cut every one of these heads is present and read
late only on both requests. Indeed it started this way at
its own promotion, and (1) propagates that fact at every
global descent. Local descent and the unary changes preserve
it by section 3. On this path no step yet lost any before
request in the interval. The charged heads are distinct.
Each was bound at a different step, and there was no
copying or identification of retained positions.

They are **pairwise incomparable** in this body. Each now
uses an already assigned local with fixed opposite
projections on a and a′. Any strictly lower position in
its subtree lies in just one arm. Substituting projections
first, that arm disappears on at least one of the two
requests. No later duplication can read it there. Thus
one cover of the charged heads by K chains of ancestors
suffices to bound their number by K.

### With a path input

Take the request passing the path test. Concatenate the
two tag words by putting `λv.v b` for g. All globals use
the dark tuple, with one possible exception at the
marked head, which also uses b alone. The prepared
binary queries are projections or misses on this test.

Recall the [one-exception argument](sites.md#5-counting-the-charges).
At an ordinary global normalize its arguments with slots
free and with distinct temporary names for copies of
tags. All surviving tags are on one path of one such
tree. There is one quiet assignment seeing them together,
by exposing the deepest tag. This uses just the ordinary
supply at the head and applies even with an exceptional
site inside a child.

At the exception each surviving tag in the normalized
forest can still be exposed separately. Turn that tag
into constant p, the others into identities. The result
is p. Safety means b at ground and preservation of
safety at functions, on denotable inputs. If no quiet
assignment exposed the tag, every argument would be
safe, since the safe slot values are precisely misses
and projections. The supplied head over b preserves
safety by induction, a contradiction. Thus at most K
choices of child and quiet assignment cover the tags.
Undo temporary names. In each written child there is
now no exception, so each such choice reads a chain by
the [path lemma](paths.md#why-this-tests-arbitrary-terms).
Induction down to the exception, including the single
choices at local heads, gives the K chains at the cut.

### With no common third request

For each of a,a′ separately, follow the quiet steps
from this cut to its own mark, keeping the same body
and using no further replacements. By (1) every charged
head is still read late only there. In particular every
such head lies **strictly below both marks**. Each mark
is a global and the charged heads are locals. The marks
are comparable since there is a common descendant.
Take the deeper mark, either one if equal.

Every argument of this mark containing a charged head
is in the first-order form prepared in section 3.
To see this, suppose a mark for w were in that
argument. It would be a third request. At the mark
for a, cut the entire argument containing that charged
head to a constant b. This loses the before hit.
Indeed cutting the read head already loses it, and
cutting the whole argument is a further decrease.
The application for a has dark arguments, since this is
its mark. The mark for w lies in that same argument
of this application. On w the application uses the
dark head successfully with g confined to this argument,
by the path to w's mark. Hence a → w. Repeating the
reason at the mark for a′ gives a′ → w. This contradicts
the test. Marks cannot have been removed earlier in
the interval, since all their requests still succeed
and there is no other possible source for them.
The indicated argument therefore had no mark at entry
and retained its first-order form.

Now apply the safety argument at the deeper mark itself,
on its owner's request. Only cover the tags of the
charged heads. In their arguments a quiet assignment
reads just one chain, since the syntax consists of
assigned first-order locals, the binary queries and b.
Even a nonpassing dark global elsewhere causes no problem.
The K choices again suffice.

### Finishing the bound

There are at most E K charges in an interval, at most q
nonempty intervals on a path and at most q promotions
paid for by strict decreases. This proves (2). The
construction terminates on an existing witness. Restart
the preparation only on a strict decrease. Within an
interval, descending past a global removes a higher
application and introduces none into the continuing body.
At a local or query descend in the syntax. Use the
before count, remaining global applications and syntax
size in that order, treating the prepared queries as
primitive. Inside-only children finish separately.

The finite operations needed with (2) are those in
[the construction with unary names](sites.md#6-from-syntax-to-returns)
and the binary queries of section 3. A first-order tree
can have any size. Use repeated nodes for these queries
and the local applications. In the fixed implementations
of the unary changes, choose common inside answers and
side answers in the [bounded form apart from words](colours.md#3-a-finite-list-of-operations-for-the-syntax).
Here only the promoted slots and a single new block
augment the fixed finite part of their context. Thus
the [bounded promotion lemma](promote.md) gives a
terminating search. Soundness uses the expanded terms
on the original inputs. The decorations, cuts and tags
are only for proving coverage.

On a positive result print and normalize the expanded
answer. Use the separate pure inhabitation test also on
empty lists, replacing the spare in the pure case as in
the preparation. If h is the height in ground heads,
take m ≥ 1 bounding the total number of child tests
of one [original move](tokens.md) per request. Then

```text
(q+r) mʰ
```

bounds simultaneous local returns in a successful
derivation. Use zero on rejection and take maxima
over the finite preparation. As in the earlier argument
this is a computable sufficient bound via a decision
procedure. It need not bound arbitrary written witnesses.

## 5. One binary and one unary slot

Use `P = o → o → o`, `C = P → S → o`, `Y = C → o`.
Their orders are 2,3,4. Let L and R be the left and
right projections, `K u = λx.u` on fresh x, `Z = K b`
and `D = K Z`. Here K is a term constructor, distinct
from the number in (2).

On the [285 productive dark tables](catalogue.md)
the closure in section 2 gives 105 inside pairs and
344 triples above g. Forgetting the last component
gives 187 pairs. The [calculation](late.py) checks
73,625 triples with successful original application
and choices of met quiet test. It suffices to include
all original shifted hits in a move, since these
are unchanged as requirements when strengthening
a met move and (1) just uses δ. Of 20,406 cases with
the antecedent of (1), 80 fail. In all 80 the cut
quiet test still gives g I.

| [Agreement on branches](catalogue.md#1-the-property-being-tested) | Pass (1) | Fail (1) |
|---|---:|---:|
| Always possible | 115 | 0 |
| Some change forced | 136 | 34 |

Here is an equivalent short test **on this catalogue**,
checked by the same finite calculation. Apply the dark
supply to `λf h.f z₁ z₂`. If it returns b, pass.
If it selects hole j, try a callback starting at f,
with `g h` in arm j and `h b` in the other arm.
If this gives g I, require that it still does with
the other arm reduced to b.

* At `y c = c L (λx.c R (K x))`, try `c f h = f (g h) (h b)`.
  The result is g I. Cutting `h b` gives g Z. The quiet
  test on L,I still gives g I. The late read of the
  second arm has vanished.
* At `y c = c L (K (c R Z))`, try `c f h = f (h b) (g I)`.
  The result is g I with a forced change of arm. Cutting
  `h b` loses even the head g. This supply passes (1).
  It fails the path test, since tags in the two arms
  of an f-rooted tree, first `h b` and then b, are
  both read.

### Five requests, one of them without a path guarantee

Take the order-five solution `λy:Y e:C.y e` and
the following supplies. Show the bodies of y and e
after their initial abstractions.

```text
       y c                    e f h
1      c L Z                  g (λx.f x b)
2      c R Z                  g (λx.f b x)
3      c D I                  g h
4      c D (K (c R I))        h (g (λx.f b x))
5      c L (K (c R Z))        f (h b) (g I)
```

All give g I. All five dark y pass (1), the first
four by agreement or the short test. The dark e's
pass by order. On the first four inputs all dark
globals pass the path test. For y at 4 an outer
read of h restarts the very same argument at R,I.
All tags leading to that h lie on the path to the
inner result as well. Starting with f stops at D.
The erased e there reads only h, and the other
cases are direct. Thus each pair has a path input.

At 4 the direct probe on f gives b although f
can transmit after h. Even the [wider selector](filtering.md#a-wider-choice-of-selectors)
would need to select some hole at 4 and the literal
choices at 1 and 2. This is impossible by the
[ground relation](silent.md#3-no-ground-selector-on-the-first-two-inputs).
Relate 4 separately to each of 1 and 2. Either
projection is related to D, Z to the outer constant
at 4, and both constant-b erasures of e to the
erasure at 4. Distinct nonzero hole values would
have to be related on one of these two comparisons.

### Six requests, with the sources separated out

Add the mirror of 5, using `c R (K (c L Z))` and
`f (g I) (h b)`. Use a third global
`d : P → S → o → o` of order three. Write each e
entry above and its mirror as `d f h (e′ f h)`.
Take `e′` to have the g-headed part alone and
use the following d.

```text
1,2,3   d f h w = w
4       d f h w = h w
5       d f h w = f (h b) w
6       d f h w = f w (h b)
```

The solution `λy d e′.y (λf h.d f h (e′ f h))`
again has order five. Here 5 and 6 can take
opposite arms and both fail the path test. But the
only possible source e′ always erases to a constant
miss. Hence there is no edge to a third request.
Both examples can be packed into single equations
by the [product at J](../../../research/fixed_target/child.md#many-tests-one-equation).

## 6. Why keep the test on a third request?

Even when all the dark tables pass (1), the number
of incomparable disputed heads read by the same
two requests in one witness has no uniform bound.
Here are **three fixed inputs** and witnesses of
increasing size. Use globals s,y of type Y, `r : S → o`,
`v : S` and a formal spare of type o supplied with b.
Take `y c = c L (K (c R Z))` throughout.

```text
       s c           r d          v
a      c L Z         g d          I
a′     c R Z         g d          I
w      c L Z         d b          K (g I)
```

For n ≥ 1 write n nested calls of
`s (λwᵢ uᵢ.…)`, using different fresh variables,
ending in `r (λx.D₁(x))`. The bodies are

```text
Dᵢ(x)    = y (λf h.f (wᵢ (h b) (h b)) Dᵢ₊₁(x))
Dₙ₊₁(x) = v x .
```

Each y first selects the left arm. Either choice at
wᵢ calls h. This restarts the same argument on R,Z,
choosing the right arm. Thus all three computations
give g I. At the cut after all the s calls, a and a′
read every wᵢ only under g, with opposite projections.
The wᵢ sites are in incomparable left arms. Cutting
just one of their two argument sites loses the
corresponding reader. Request w reads its selected
sites before g and continues to its own source v.
There are edges from a and a′ to w at r. The
first-order preparation cannot flatten the argument
of r that contains w's mark.

This refutes the count of such sites **in arbitrary
witnesses** without the extra test. The inputs have
the short solution `r v`. The example gives no lower
bound on the least number of promotions or returns.

### Checks

Run from the repository root.

```sh
python3 -B experiments/closed_children_overnight/j_five/late.py
```

Besides the closure and counts above this checks
2,280 typed probe results, 11 individual rows and
two products for section 5, and eight cut and head
tests. For n from 1 through 5 it checks 105 readings
including each individual arm deletion, plus five
products. These finite tests do not verify the
general argument.
