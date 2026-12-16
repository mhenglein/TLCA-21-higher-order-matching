# Shared insertions at the ends and within one block

**Ordinary stopping theorem for review at order five.** A
shared name read late in the [reverse search](insertion.md)
is harmless if the scan stops as soon as the name appears.
The name can then sit at the end of the output. It can even
sit at the start on some inputs and at the end on others.

We also allow shared names in the middle. We give a finite
test for each step. It asks if the new positions can be
kept in blocks, each belonging to one old name across all
the input words. A single operation need not have a fixed
blocking for all placements. In constructing a block we
can also use simultaneous unary tests to stop selected
tracks early. Under the test there is a computable bound
on simultaneous local returns.

One consequence is a type and syntax condition in
[section 5](#5-an-input-condition-with-arbitrary-re-entry).
A parameter may take one main callback with arbitrarily
many unary or ground slots and any number of additional
arguments of order at most two. We restrict **how those
additional arguments are used on the erased inside inputs**.
The callback itself can be used repeatedly. There is no
restriction on how many inputs can read across branches.
Other parameters can pass a different test, and parameters
that cannot precede the source do not need to pass.

## 1. Recall the search

Use one atom o of order one, arrow order
`max(1+domain order, range order)`, αβη equality, long
forms and capture-free simultaneous substitution. Write
`S = o → o`, `I = λx.x`, `K z = λu.z`, `H = K p`
and `Z = K b`. The target `J = λg.g I` has order four.
The unknown has order at most five.

Use q ≥ 1 before requests with one common tuple d after
erasing g, and r inside inputs t in T with the
[preparation and finite last-call list](source.md).
Remember all leading variables as globals. The answer has
a spare b. The added h is b before and p inside, implemented
by a solution of the inside requests alone. Reject if there
is none. These are conditions at **one prepared list**.
Keep the separate [pure and unrestricted conventions](rows.md#1-terms-and-levels).

In the [reverse search](insertion.md#1-input-and-meaning-of-a-state)
a name stands for a gap to fill with a unary word.
Each track t has a word of distinct such names and an
endpoint b or p. Initial descriptions succeed before with
all gaps I. A step puts an earlier operation E around the
description. On d, with its own gaps w all I and h = b, E
returns `C I ... I` for its continuation C. It binds k
unary slots, k ≤ K₀ for an input bound K₀. There are at
most B new operation gaps. Use the [finite enumeration](insertion.md#2-a-finite-set-of-operations).
Keep the optional common front gap at every boundary,
including the start.

At each old gap a choose a reduced word on the k indices.
Split a around that word into fresh pieces, one more than
the number of indices, using the very same choices on
all tracks. In total at most rK₀ index occurrences are
needed, retaining only first uses on at least one track
before any truncations. Call an old name **selected** if
its choice is nonempty.

The [finite scan](insertion.md#3-read-an-operation-by-a-finite-table)
first emits the initial word on w, then copies the fresh
pieces and reads indices. At the first reading of each
index it can emit more w's. A probe for the index prefix
so far has a word on w and a final z (continue), b or p
(stop). Keep only first appearances throughout. At a stop
truncate the output with the indicated endpoint. The scan
is proved by comparison on **all** assignments I,H,Z to
the gap names, so re-entry and copying are allowed.

Use [at most r live steps](insertion.md#mark-at-most-r-steps)
anywhere. For every other step use the dark table,
with `t° = t[p:=b]` and h = b in E only. Its probes can
end only in z or b. Discard redundant dark operations by
[the earlier direct substitution test](insertion.md#remove-a-dark-step-by-a-direct-substitution).
Use the [finite unary library Γ](insertion.md#free-unary-operations)
with identity at d, including I and representatives of
all feasible positive prescriptions on T. Composition of
these operations is allowed. Only finitely many vectors
of I,H,Z can result. As in that construction, dark
evaluation is a proof device. Printing a witness restores
the actual inputs.

## 2. The finite test

For each remaining dark operation try every placement of
the chosen indices on the selected old names. That is,
enumerate up to rK₀ names with their reduced nonempty
choices, total length at most rK₀. On each track specify
which of these names are present and in what order.
Check the first-use restriction of section 1. This allows
the empty selection.

### Keep spaces for the rest of the input

Mark on each track the intervals before, between and
after its selected names by separate formal places. In
the absence of selected names use one place. Each place
stands for the whole interval of **unselected** names,
which might be empty. The same unselected name can occur
on other tracks. We make no choice at it. Run the scan
retaining these places as single tokens exactly where the
corresponding intervals would go. Retain the distinction
between each piece of a selected name and each new w.
Keep the additional common front gap separate for now.

### Optional simultaneous stops

For each new w and each piece of a selected name, we may
put a word of Γ **just before** it in the output. Use one
choice per name across all tracks. Ignore the places when
checking this rule. On each track the first nonidentity
chosen operation, if any, must be H. In that case remove
the position with that operation and all that follows it,
ending at p. If there is no such operation leave the
track unchanged. One may always try identities alone.

This is a substitution at the new free gaps, not a test
on the syntax of future fillings. A word on a track
ending at the new p dominates the old value on **every**
assignment. All operations up to the change have the
same arguments except for replacing a ground suffix by
the greatest inside value. Earlier H's can protect
against a later Z. There is no condition on a chosen
operation at a position the track never reads. Before,
the substitution preserves the identities.

### Check the surviving blocks

Call a track reset if no place and no piece of any old
name survives. It keeps at most B fresh w's and the
extra front gap. For every other track apply the following
test on the displayed tokens. Choose one assignment of
each w, shared across these tracks, to **outside** or
to one of the selected old names. Ignore w's with no
occurrence here.

* Outside names occur only in a prefix and a suffix.
  They can be in either one, even with a different
  choice on another track.
* Give a piece of a selected old name that name as
  owner. Give each remaining w its chosen owner. Each
  place is its own separate owner. After removing the
  outside prefix and suffix and coalescing adjacent
  equal owners, the owner list must be a subsequence
  of the original list of selected names and places
  on that track.

Require a passing choice of simultaneous stops and owners
for **every** placement. The choices are finite. A surviving
w used on just one track can always be put with the
selected name that caused it to be read, or outside for
the initial word. A shared w emitted for the first time
with a stop on every track that reads it can be outside
at the end. In applying these observations together note
that at a stop several w's can be emitted. If all the new
ones there may be placed outside, take the **whole**
remaining output there to be outside. The actual block
test handles possible interleavings of different kinds.
The extra common front gap is always outside.

The use of places is conservative. A placement is checked
even when no actual state with that pattern occurs, and
an empty interval may still have a place. Passing suffices.
In particular **every** table passing the [earlier test](insertion.md#test-on-the-remaining-dark-tables)
passes this one. Put the initial names outside at the front
and the private names at the event that produces them.

## 3. Why a passing test preserves every necessary run

A true state supplies the selected-name pattern used in
section 2. Fix any successful sequence in the reverse
search. On a dark step insert any passing choice of the
Γ words. An interval with no chosen index cannot affect
the probes or these words. Thus the calculation of section 2
really applies on the actual tracks.

The change can only increase the value of the current
description on every assignment to its gaps. This is
enough even if later steps had been chosen for its
**previous** words. For precision, keep those later
fillings as syntactic compositions, putting I at a new
unused gap if necessary. In a later step use monotonicity
under the abstraction over its new indices and under E.
Thus the old success is retained. The changed words could
make an index occurrence unnecessary in the later step.
Take first occurrences afresh, combining the two adjacent
fillings where an occurrence is deleted, as in
[the split bound](insertion.md#4-the-step-only-splits-a-bounded-number-of-gaps).
This only changes comparisons at the indicated inside
assignments. At d the erased index acts as identity. Repeat
for the finite number of steps. This proves completeness
with a fixed passing choice per finite pattern. Conversely
each extra Γ word has a common implementation, expanded
without capture. Therefore the lifted search is sound.

Compare states by deletion of whole names with exact
track incidence and order and equality of endpoint bits,
as in [the predecessor argument](insertion.md#5-a-bounded-predecessor-calculation).
Lifting to a larger state inserts no indices at the extra
names. The selected pattern, the chosen operations, the
output stops and all the old matched occurrences are
unchanged. Likewise in the predecessor calculation, retain
all selected old names and the parents of every requested
old piece. Dropping the rest preserves these choices
because the test uses formal places even when empty.
Consequently **m + rK₀** still bounds the number of old
names needed for predecessors of the upward set of a
state with m names. The terminal basis still needs at
most r names.

## 4. Termination with blocks

Set `M = max(2, rK₀+B+2)`. Present a tuple by a finite
tree with at most M children at each node. Each leaf
denotes one name with a nonempty set of tracks. At each
internal node each track permutes the children and reads
their words in that order. Allow a separate empty tree.
Leaves omitted by a track do not contribute. Singleton
branches can be contracted. The presentation is a certificate,
not part of the search state.

We use the following properties from
[the tree comparison](orders.md#4-comparing-two-templates-and-stopping)
and [the labelled argument](insertion.md#7-why-the-saturation-stops-under-this-test).
We give the details about substitutions of trees because
the bound M on node degree must stay fixed through many
steps. As in that argument say a class has the labelled
property if even after labelling its names by elements of
an arbitrary well-quasi-order, any infinite sequence has
an earlier member fitting in a later one with increasing
labels. In comparisons, fitting preserves exact incidence
and order. Heredity of a class permits dropping arbitrary
occurrences, also on individual tracks.

1. The tree class has the labelled property. At a leaf
   compare the track set by equality and the label by its
   order. At an internal node compare the finite permutation
   data by equality and recurse on corresponding children.
   Also permit fitting in a descendant. Such an embedding
   gives the required injection of names. For the
   increasing-pair argument, choose successive trees
   smallest by node count subject to a bad infinite
   continuation. Their proper subtrees cannot admit a
   bad sequence. Otherwise take one with strictly increasing
   parent indices by passing to a subsequence and splice it
   at the first parent. A comparison from the retained
   prefix to a subtree would have worked into its parent.
   This contradicts minimality. An infinite subsequence of
   leaves is impossible by their labels. On an infinite
   subsequence with identical internal root data, the
   child tuples have an increasing pair by finite products,
   again a contradiction.
2. For a hereditary class R with the labelled property,
   replace each name by a tree on tracks contained in its
   old incidence set. Use distinct names for different
   expansions. The resulting class still has the property.
   Label each old name by its labelled expansion under the
   preceding embedding order. The old comparison then
   gives the required injection on all the trees together.
3. Permit a tree with one special leaf standing for the
   entire expanded tuple of part 2. The ordinary leaves
   have distinct names disjoint from the expansion. This
   class, denoted U(R), still has the property. In the tree
   argument give the special leaf a separate kind, labelled
   by the expanded tuple under its labelled comparison.
   It must match the other special leaf. Filling that leaf
   with the tuple therefore preserves the comparisons.

These operations preserve heredity, by restricting the
track sets of leaves and omitting empty names. They
preserve decidable membership. In an expansion of n names
at most n old names need have nonempty images. Delete the
others first. Guess the core, the partitions and trees,
omitting empty subtrees and contracting single children.
For the outer tree keep the special leaf even when its
expansion is empty. These bounds make enumeration finite.
One can add unused tracks by taking empty readings, and
the classes include the old class via trivial trees.

On any collection of nonreset tracks, one dark step as
certified in section 2 is a simultaneous replacement of
leaves by trees and a wrapping of the tuple by one tree.
For each selected old name take as children all its pieces
and all w's it owns, at most `rK₀+1+B` names. Assign
each its actual surviving track set, contained in the
old one by the subsequence test. Any order of those read
on a track can be extended to a permutation of all
children. Each unselected name is just kept on a subset
of its tracks or lost. Use the same construction with
one special child for the old tuple and at most B+1
outside names, including the extra gap. This realizes
both ends in any of the permitted orders. Expanding
again is just substitution at leaves, and wrapping again
adds ancestors to the special leaf. Thus U(R) is closed
under these steps on collections of nonreset tracks.
The same certificate restricts to a smaller collection.

For completeness, take R₀ to be U of the class bounded
by the maximum starting size including the common front
gap. With no starts reject. For Rⱼ₊₁ apply part 2 to Rⱼ,
then insert at most B+1 arbitrary new names at arbitrary
positions, then apply U. The bounded insertion preserves
the labelled property. Pass to fixed incidence and order
of the inserted names, recording their labels separately.
Color each old name by the number of inserted names before
it on each of its tracks. Compare these finite colors
by equality, as in [the earlier proof](insertion.md#7-why-the-saturation-stops-under-this-test).
Heredity and recognition follow by deletion and guessing.
These constructions are made on each track set.

With j live steps used, require the restriction to every
track set S′ to be in R at index j + |S′| there. The
invariant holds initially, and a live step fits the single
increase by the indicated bounded insertion after splitting.
In a dark step on S′ let A be its tracks not reset.
For A = S′ use closure. Otherwise take the old restriction
to A, extend by empty tracks to S′, split each old name
and insert the at most B+1 fresh names. This gives the
new tuple on S′ since no old occurrence survives on a
reset track. It belongs at index at most
`j + |A| + 1 ≤ j + |S′|`. This reasoning is valid even
if a formal place kept a track classified as nonreset
when no actual old name survived there.

The invariant is hereditary and effective. Its full-track
condition gives the labelled property, hence the
increasing-pair property with trivial labels. Use the
saturation with the predecessor bound of section 3,
separate finite controls for j = 0,...,r, and exact
endpoint bits. Keep just invariant states. Deleting
whole names preserves the invariant, and the proved
closure lets any lifted step stay in the required class.
Each strict increase would supply a new state with no
earlier new state fitting in it. There cannot be infinitely
many such increases. This proves termination.

If no start succeeds return zero. Otherwise reconstruct
a witness within the finite round number, expand all
implementations and normalize. As in
[the last-call bound](source.md#bound-in-the-original-rules),
with ground head depth D and K′ ≥ 1 bounding the original
single-source tests per row and child, `(q+r)(K′)^D`
bounds the number of simultaneous rows in some original
derivation. This includes all local returns. The
different initial lists for a nested equation still
require the [usual finite choice](rows.md#3-removing-nesting-from-the-input).

## 5. An input condition with arbitrary re-entry

Here is a simple condition not requiring an enumeration of
placements. It can be combined head by head with the
[one-exception condition](insertion.md#8-a-simpler-input-condition).
As there, ignore any global that cannot satisfy the open
transmission test of a preceding operation.

**Corollary.** Permit a global y with one main callback
taking any number of unary and ground inputs. Let all
other arguments have order at most two. On every dark
inside supply `y(t°)`, require that **every application
of these other formal arguments is to copies of b** in
long form. A zero-argument use is allowed. There is no
restriction on the number of occurrences or on the
uses of the main callback. No corresponding restriction
is made at d. All globals of order at most three may be
used as well.

### Zero new inputs

For clarity, k = 0 always passes the direct substitution
test. Then E has a ground hole z instead of a functional
continuation. On d, h = b and w all identities, E is z.
Choose a common expression preserving this test and all
positive tests on the actual T for every assignment to
the w's and z. This uses [the inside decision tree](cuts.md#2-a-finite-obstruction)
with locals w, h and z, and the global binary queries.
It works because E itself passes these demands. Test
the open z at d by giving it p. The other tests give
z either b or p.

Follow the path chosen on d. It can end only at z.
Replace every side branch by h. On T this is top, and
on d these branches are not taken. The remaining path
is a word of the w's and unary operations over just
globals, b and h, each identity at d. The latter are
binary queries with h in the unselected hole. Replace
each by its equal or better representative from Γ.
We have the required word L₀, since success for dark E
implies success for actual E. This argument uses no
bound on the length needed for a unary implementation.

The same reasoning on the empty and one-index probes
and the [two-probe lemma](probes.md#3-the-two-probes)
gives the test at k = 1. Indeed take the two probes
of the actual operation with the w's free, apply the
preceding word construction to each, then compare on
arbitrary w entries.

### Positive numbers of new inputs

An earlier operation with k ≥ 1 must continue in the
main callback. Each other argument has only ground
binders. In the argument tree of that callback, supply
a fixed dark track and simplify the binary queries.
A query either cuts the subtree or keeps one child.
The remaining f heads are unary or ground. Thus if
C is reached, **all** surviving gaps of this argument
are on the path to C. On an active track they are
initial, by the [constant substitution at a tag](insertion.md#8-a-simpler-input-condition).
A ground f or a cut to b before the leaf cannot give
an active track.

Now take a gap in one of the other arguments. If its
first appearance in a probe is not initial, that probe
must stop. Indeed specialize this other argument on its
actual inputs, all b. With its own unary gaps still free,
its output is a word ending in b. It is independent of
C and of the probe endpoint z. A use of any of its
gaps in the final ground word therefore ends the word
at b. More explicitly, replace **each whole call** of
this formal argument in the dark supply by its already
specialized ground word before substituting the main
callback. Every read copy still has b at the end of that
word. This uses the syntactic assumption on the inputs,
including calls under binders.

Consequently all first appearances are initial or at
a stop. Assign every w outside. Tracks with no old
places left use the reset rule. This proves the block
test with no additional unary operations. Higher heads
of order at most three cannot bind a new unary and
were covered by k = 0.

For instance either A table in
[the two-step example](insertion.md#9-an-example-with-different-exceptions)
can be used on *many* inside tracks at once. Its side
argument f occurs only at `f b`. In that example the
late reading was private. The present proof also handles
a shared one, irrespective of the orders in which
the indices are supplied.

## 6. A limit with two opposite orders

This finite test is not automatic. Use
`C₀ = S → S → o` and a global `y : S → C₀ → o`.
Its order is four. Give y the following dark values on
d and two inside inputs t,s respectively.

```text
D f c = c I f
P f c = c (λx.c I f) Z
Q f c = c Z (λx.c f I) .
```

A source e of type C₀ may have before value
`λu v.g (λx.u (v x))`, t value `λu v.u (v p)`
and s value `λu v.v (u p)`. Give h the usual b,p,p.
There are no other globals. Thus the order of the
unknown is five and the erasure of e on d gives b.
The other arguments in section 5 here receive genuine
continuation variables through c. The closed-input
hypothesis does not apply.

Take E to be `y w C` with the two unary inputs of C
left available. The notation allows extra empty gaps
in the operation trees. At d with w = I it gives
`C I I`. Here are the probes for a fresh z.

| Indices | t | s |
|---|---|---|
| empty | z | z |
| 1 | z | b |
| 2 | b | z |
| 12 | w z | b |
| 21 | b | w z |

Use two old names a,c. On t read ac and on s read ca.
Insert 1 at a and 2 at c. The surviving pieces and w are

```text
t   a₀ a₁ c₀ w c₁
s   c₀ c₁ a₀ w a₁ .
```

Thus w must belong to c on t and to a on s. It cannot
be outside. Empty extra gaps of the operation may be
ignored for this observation. In literal syntax take
the argument f to be `λz.w z` and the other argument
`λu v.C u v`. If a gap is offered above the C leaf,
it is read initially on both tracks. It changes neither
order displayed above.

### No simultaneous stop or direct deletion fixes this step

Every unary operation over the globals, h and b giving
I at d has these restrictions.

1. It cannot give H at t.
2. If neither t nor s misses, both are I.

For the first, P is below D inside on arbitrary denotable
f,c. In the probe table P agrees with D on the empty
word, 1 and 12, and is least on the other words.
Replace P by D at t, improving the input. After erasing
p the resulting tuple dominates d, since e at d is least.
So a unary giving I on d is I on this improved erasure
and also before erasing p. A constant would erase to a
constant. Thus the original t result cannot be H.

For the second use [the relation excluding (p,p,p)](joint.md#3-a-relation-excluding-every-first-order-split)
on d,t,s. At e the d entry misses. At y the triples of
first and second arguments to the three callbacks have
forms `(I,_,Z)` and `(_,Z,_)`. Each is related, even
with arbitrary denotable values in the remaining slots.
The callback relation now suffices. The spare and h
preserve the relation. Consequently an operation giving
I at d and not missing on either other coordinate cannot
give a constant hit on either one.

In particular no composition chosen before any name
can give H on t. It can give H on s only with Z on t.
Every name is shared, so there is no first successful
simultaneous stop. The same is true with extra initial
gaps present on both tracks.

For [direct deletion](insertion.md#remove-a-dark-step-by-a-direct-substitution)
suppose L₀,L₁,L₂ were words in Γ and w. Set any extra
initial gap to I. At w = Z the empty word with endpoint
p forces L₀ to transmit p on both inputs. Thus it uses
no w. A prefix shielding against Z would have to be H
on both. So L₀ gives I on both. The word 1 on p at t
forces L₁ to transmit p with w = Z there. By restriction
1 it too has no w, and gives I at t. The word 2 on p
at s forces L₂ to transmit p there with w = Z. But the
word 12 on b at t with w = H now requires L₂ to give
H at t. It must therefore use w. Its prefix before the
first w must then give H at s to pass the preceding Z
test, hence Z on t. This contradicts the required hit.
With extra w gaps above the leaf set those to I in
this argument as well.

This only excludes the indicated local edits for one
step. The example list with e is solvable by `e I I`
in the context and also has the [two-input bound](one.md).
There is no negative conclusion about a solution bound
or even a necessity of the displayed step.

## 7. Checks and next question

Run `python3 -B blocks.py` here. The [program](blocks.py)
checks 3,600 placements with two tracks, two indices used
at separate selected names and one new operation gap.
It finds 3,426 block certificates and 174 failures of that
test without extra unary stops. These are local tests on
the displayed finite tables, including resets and missing
selected names. They are not input verdicts.

For section 6 it computes the probes from typed open terms.
It checks all 3,375 triples of unary word behaviours on
a superset of the allowed Γ vectors and 3,125 simultaneous
stop assignments. During development an assertion intended
for operations in Γ also excluded the value H of the
**free** variable w. The check now only excludes H at t
when w itself is Z or I. The script also checks six rows
with two evaluators and two packed equations directly.
These computations do not verify the stopping theorem or
enumerate all operations of the reverse search.

The remaining case for this method includes a name
inserted between pieces of **different** old names on
two tracks. In section 6 the new location is the later
of two chosen names in each order. One question is whether
this kind of insertion can be handled by closing under
coordinatewise maximum, without keeping all orders of
every new copy. The preceding general test leaves that
question open.
