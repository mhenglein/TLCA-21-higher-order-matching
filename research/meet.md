# Combining successful assignments without a bound on sensitivity

**Status on 14 December 2026.** This gives a different grouping
criterion in the argument of [§§223–224](../paper/paper.pdf#page=223).
It applies even to some sets of inputs for which all positions can
affect one test. The criterion, two changes of context and the numeral
example have Lean proofs. The application to the full search below is
a paper argument. **General termination remains open.**

## A test at three assignments

Consider a ground term with a list of variable positions. Each position
can be supplied independently from its own set of values. Fix one
ground output test. Imagine that two assignments both pass. Choose
at each position either the first value or the second value. If every
such choice passes, we can describe all successes by a list of sets,
one per position. When there is any success, an assignment passes
exactly when every one of its entries occurs at that position in
some success. To see this, start with any success and insert the
desired entries one at a time, each from a success witnessing that
entry. Below, *box* means closure under this mixing operation, including
the empty case.

Here is a sufficient test at arbitrary simple types. Use the frame,
alphabet, inside values and comparison budget d of
[§178](../paper/paper.pdf#page=178), with d at least three.
Choose a set D of triples (atom, slot, code) closed under taking
parts as in [CallCode](../formal/CallCode.lean). The set of parts
reachable from a given output test suffices. In the following
relation `Rel(x,y,z)`, all three values must be inside.

* At an atom, every success in D common to y and z must hold at x.
* At an arrow, related triples of inputs must give related triples
  of outputs.

[Lean proves closure](../formal/Meet.lean) under a common derivation
on three rows. For a rigid application, a success at both rows determines
the same two pieces on those rows. Use closure under parts to recover
both pieces in the first row. Quoting a binder uses a common probe and
the body test one slot later. In the derivation rule for a lambda, open
the body at the **three** chosen arguments. No assumption that every
inside value has a term is needed.

Call a set paired if `Rel(x,y,x)` holds for every ordered pair of
members. The last two entries can be exchanged. In particular any two
values that arise by reflecting prefixes are paired if they are inside.
A singleton inside set is paired, by closure applied to the derivation
of its single member. In each case this is a finite check on the
frame for fixed d.

## Getting all the selected successes

A tape gives the raw choices for the positions. At each label, each
given column either has a fixed inside value or decodes one position
with range in a paired set. Each variable reads one fixed
position across labels or is tape-independent. Several variables
may read the same position. Given any two tapes, take a third made by choosing between
them independently at each position. At each given, its value on the
third tape is one of the two values. Closure gives the relation on
the results of the same derivation at these three rows.

A valid call uses the same inside arguments at all three rows. The
relation thus gives a box for each success in D. More generally, fix
the target test G in D. A selected success can be tested by one
inside continuation at G. Apply that continuation on all three rows.
Hence every selected success gives a box **even without asking whether
its specific call belongs to D**. See
[`Meet.selected_box`](../formal/MeetGrid.lean). The tester is part of
the definition of selection. We need no procedure to turn it into
a term.

## Merging positions

Use a common finite raw alphabet S and a finite set J of predicates
on the tapes. Include labels, calls and success codes in J as
needed. Let every predicate be a box. The profile of a position
records for every predicate the subset of S occurring there on
some successful tape. There are at most

```text
N = 2 ^ (|J| · |S|)
```

profiles. No bound on the length of the tape enters. Replacing the
entry at any position by the entry at another position of the same
profile preserves every success. This works for simultaneous changes,
by the box property. An unsuccessful tape can become successful.
The goal is to preserve positive observations.

Classify positions by **type and decoder at all labels**. Within each
class and each profile use a single representative. Prefer a position
read by a variable whenever any is read. [The merging theorem](../formal/MeetBox.lean)
produces an idempotent map f from positions to representatives, with
at most N fixed positions per class. The formal bound uses the count
of the table of Boolean functions on J and S. Use duplicate-free
tables for the displayed count, or the formal bound directly.

[Under a lambda](../formal/MeetBind.lean) reserve more than N
positions of the required type with its prescribed decoder at every
label. Merge only this list, treating each position outside it as a
separate class. There is a position i outside the image of f. In
the body premise read all older variables from the tape precomposed
with f. Read the new variable from i on the original tape. To test
the resulting abstraction on the old assignment, change i to a raw
input decoding to the desired argument. The precomposed tape does
not see this change. The relevant success is preserved for that very
argument by its profile. One renaming of the body redirects older
readers to variables at their representatives. It works under every
label, tape and argument. The new variable remains bound. The proof
requires each older variable to be independent of the reserved list
or a reader using the same decoder at one of its positions.

[After changing labels](../formal/MeetRestore.lean), previously
different patterns can have identical decoders. Classify by the new
decoders. Use one representative per profile within each class, again
preferring a reader. A term answering the tests on the merged tapes
now answers the original tests after a single renaming. Here the
finite budget is required per class **after** the change of labels.
The formal premise allows any idempotent map respecting the classes
and the count of representatives. It suffices to answer the original
successes at the precomposed tapes in that premise.

## Application to the stopping argument

The following modification of [§224](../paper/paper.pdf#page=224)
is on paper. For each deep type take any finite cover of its inside
values by nonempty paired sets, including singletons if needed.
Take D to contain the original goal triple and close it under
parts. Alternatively use the [fixed ground test](../formal/RootStable.lean).
In this version, after applying the inside tester for a selected bit,
apply the fixed opening query to its result. Use
[`Meet.ask_three`](../formal/Meet.lean) with this query and D
containing the resulting ground triple. This explicitly handles
arrow goals. The cover may depend on the comparison budget.
At a critical type a group specifies a label and a set from the
cover per function argument, and asks for one term covering all
selected successes at that label on this product. Ground arguments and slots
are free to vary. The all-passive test for quotation is separate.

For the unnamed component in [§223](../paper/paper.pdf#page=223),
let M be at least the maximum length of the full query lists over
its palette. If a negative input escapes all finite checks, there
is a permanent critical column without support on which **every list
of at most M such groups** has a common term. The number of all groups
is at most M times the product of the numbers of covering sets at the
function argument types of this critical type. The cover can overlap.
This count can exceed the bound for disjoint classes in §223.

Here are the details of the change to the induction.

1. Reserve M labels. A pattern specifies a nonempty set per label,
   using a single canonical surjection per type and subset from
   a common finite raw alphabet large enough for every inside subset.
   Composing labels then preserves the decoder exactly. Supply
   more than N independent positions per admissible pattern and
   more than N ordinary passive positions per type. Nondeep leading
   function parameters use designated singleton patterns. Include all potential
   patterns when bounding the grid, as in
   [§§198–199](../paper/paper.pdf#page=198). For J take all combinations
   of a label, a full query and a pool code at the type being
   considered. Invalid or unselected predicates are empty. Take
   the maximum N over palette types. This fixes the grid size
   **before** d. Choose d at least that size and at least three.
   Apply the permanence argument for the larger derivation budget
   exactly as in §224.
2. Each position at a given label ranges through a paired set.
   This includes ordinary passive readings. Lowering a pulled
   derivation to d on the grid gives the box property above.
   At a lambda apply the binder construction to the column
   **before** supplying its input. The index in J already specifies
   its whole query. Reindex the body premise by f on the older
   readings and give the fresh reading to the new binder. This is
   allowed since the induction runs on the original derivation
   with all row maps respecting the types and permitted patterns.
3. In the argument premise of a supported application, assign
   each group in the requested short list a separate new label.
   Map it to the old label of that group. Pad unused labels by
   repeating a request or use a spare term for an empty list.
   Recompute profiles for these pulled predicates. Use the merging
   theorem on the composed patterns. Use the ordinary positions when the new
   decoder coincides with the ordinary one. The type and the whole
   decoder agree in that case. There is room to assign
   one fresh coordinate per representative. An old position reads
   the fresh coordinate assigned to its representative. This
   defines a map from new rows to old rows under which all variables
   are admissible. Every tape precomposed with f can be obtained
   this way, by supplying each fresh coordinate the representative's
   old entry. Apply the induction hypothesis to the argument
   subderivation with this map. Select the prescribed argument
   sets in the new test, which is permitted since the argument
   domains are deep. Restore the old variables by the renaming
   above. Only the argument **column** needs the box property.
   In steps 2 and 3 the induction works for each permitted reindexing,
   supplying the premises of the two Lean lemmas before selecting
   a particular map.
4. The reflected and supported head cases, the quote test, and
   abstraction back to the root work as in §224. At the root take
   one label per valid call. Use a covering set containing each
   actual deep input, and singleton patterns for the other leading
   function arguments. Support on all critical columns would
   give one closed term preserving all the selected successes,
   contradicting the choice of unnamed component.

This proves the modified necessary condition for a missed negative.
The earlier averaging step that fixes a common tape cannot be
imported just from box closure. In particular one nonempty box may
occupy just one point of a very large product.

## Example with unbounded sensitivity

Take the test for `F a` at a single slot and include all constant
codes at that slot. For an inside unary function f and inside input x,
success on any of these tests after two applications of f implies
the same success after one.

For a constant use [the leaf calculation](../formal/StarUnary.lean).
Suppose the result after two applications is `F a`. If the result
after one missed it, that result could not yield any leaf at
the slot either, by the same calculation. Thus replacing it by x
would preserve all the chosen successes there, vacuously. Applying
f preserves these tests by [locality](../formal/CallCode.lean).
This gives the missing success after one application.

[The numeral proof](../formal/MeetNumeral.lean) uses just this
implication and a single slot per result sort. In particular **all
positive Church numerals are paired** at the test for `F a`.
For any positive exponents k and l, apply the triple (k,l,k) to
related unary functions and related arguments. Suppose the last two
experiments with l and k iterations give the same selected reply.
When k is one, reduce l to one by the implication above. Otherwise
reduce the last experiment to k−1 and use induction on k. The
first and third values at k−1 now have that same reply. Insert
the second value at l−1 between them. This triple satisfies the
relation because any common observed reply with the third value
must be the reply already obtained, at the same slot. Apply the
three functions once more to finish.

[The exact form of the predicate](../formal/MeetConjunction.lean)
is particularly simple. On a finite product of positive numerals,
each axis can have its own list of possible numbers. Given any
derivation using those coordinates and arbitrary fixed inside values,
fix a valid call with one of the indicated tests. Its success set is
empty or is specified by a conjunction of requirements that certain
coordinates be **one**. Indeed, success after at least two iterations
implies success at every positive exponent. To extend a run, compare
two consecutive successful values and apply f again. The single slot
suffices. This transfers through the derivation. A coordinate admitting
any exponent above one in a successful assignment therefore admits
them all. Apply the box property. As usual the derivation must fit the
budget. For an ordinary term the three rows can be tested directly.

This proves positive merging on the family from
[§213](../paper/paper.pdf#page=213). In that family changing **any**
one of arbitrarily many ones to two loses the same test. One cannot
discard all but a bounded set of positions while permitting arbitrary
new values elsewhere.

## Two limits

[Lean checks](../formal/MeetLimits.lean) both examples by conversion.

* Change the target to `F (F a)`. In the product of two numeral
  choices from one and two, evaluate `p (q F) a`. The two mixed
  choices succeed, but taking one at both positions fails.
* Keep `F a` and let each input be identity or the unary constant
  returning `F a`. Apply a word containing each input to `a`.
  Success means at least one input is the constant. A renaming
  preserving all successes must hit **every** position. Set just
  the omitted position to the constant to see the loss.

In the second example composition can combine all the unary inputs.
The next question is whether such a substitution can preserve all
required outputs **at once**, including labels where the very same
variables receive functions with different effects. The general
question of realizing all groups simultaneously remains open.
