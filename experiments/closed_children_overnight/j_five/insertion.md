# Work backwards from the source by inserting letters

**Ordinary equivalence for review.** With one common erasure
before, the [last-call list](source.md) extends to an exact
search in the opposite direction to the row search. A state
is **one word per starting inside input** and one endpoint
bit per word. No history of arguments or local rows is
retained. There are finitely many operation tables, all
computed from the initial input. A step chooses places in
the words, then inserts letters and possibly cuts off a
suffix. Each step adds at most a fixed number of names.

This gives a reduction of the remaining stopping question,
including crossing orders and several callbacks. Linear
growth per step does **not** bound the length of a run. A
[finite test](#6-a-stopping-theorem-with-a-finite-test)
on the tables does give a bound. In particular it suffices
that [at each possible preceding head](#8-a-simpler-input-condition),
at most one dark inside supply reads across branches.
The exceptional input can differ from head to head.
No Lean verification is claimed.

## 1. Input and meaning of a state

Use [the conventions and preparation](source.md#1-setting-and-route).
We recall the restrictions. The target is `J = λg.g I` at
order four. Use one atom o of order one, arrow order
`max(1+domain order, range order)`, long forms and αβη
conversion with capture-free simultaneous substitution.
The unknown has order at most five. All leading parameters
are globals. The q ≥ 1 before inputs have the same long
tuple d when g is erased to `λu.b`. Each wants `g I`.
The r different inside inputs t in T have supplies in b,p
and want p. The spare is b and the fresh pin is p. As
before, check the inside list alone and use its solution
to implement h given b at d and p on T. Write S for the
unary ground type, I for identity, H,Z for the unary
constants at p,b.

Use one distinct unary name for each gap. A description
A is a ground expression with the globals, b, h and the
gaps free. In its before evaluation one site has the
original supplies and all others use d. With gaps I the
description succeeds before. In its inside evaluation all
sites use t. Normalize it on t leaving the gaps free,
drop repeated letters after their first occurrence and
keep the endpoint b or p. These r words with endpoints
are its **state**. Forget any name never read. Record
sharing between words and order within a word, up to
simultaneous renaming.

This observation is exact for arbitrary assignments I,H,Z
of the free names inside. Conversely these assignments
distinguish any two different reduced words with endpoints.
Use identities for different endpoints. For a name present
on only one side use the constant opposite the common
endpoint there and identities elsewhere. If the sets of
names coincide, two names in opposite order can carry
opposite constants. This includes empty words. The
assignments are denotable, so the
[substitution property](rows.md#1-terms-and-levels)
applies through all further operations.

Start with the finitely many surviving descriptions from
[the argument tree bound](source.md#2-bound-the-argument-trees-independently-of-k).
The start list need not pass the consistency test. A state
accepts when **every endpoint is p**. Indeed one may fill
every remaining gap with I. With T empty this is vacuous.

## 2. A finite set of operations

An operation E uses the globals, h, b, fresh unary gaps w
of its own and **one distinguished leaf** containing C.
Write k for the number of new unary arguments of C. Its
type is `Sᵏ → o` with k = 0 allowed. Do not confuse the
gaps w in the operation with the gaps in the current state.
Before, all the globals in E use d. Require the following
open equality, checked by normalization.

```text
E on d with w = I and h = b     =     C I ... I .          (1)
```

To enumerate E, take one global y applied to all its
arguments. Also allow the fixed operation `λz:o.z` as y.
Choose one continuing argument and write its leading
variables as fᵢ of ground arities nᵢ. Choose any subset
of the positive-arity f's with one coordinate chosen in
each. In their order make k unary terms vᵢ by applying
that f to a fresh ground input in the chosen coordinate,
h in all others, and abstracting the input. At a single
leaf of this argument allow

```text
C v₁ ... vₖ .
```

The tree for each argument is over its own f's, b, h and
the fixed binary queries of the last-call list. Put fresh
unary gaps above its nodes, including leaves. Each gap
occurs at just one node in this representation. For an
argument with arities nᵢ allow at most

```text
2 (r+1) ∏ᵢ (nᵢ+2) + 1                                     (2)
```

non-gap heads along any path, including a final b or the
distinguished leaf. Keep only operations passing (1).
This is a finite enumeration, even with ground arguments
or no positive arities. Let K bound k, and B bound the
number of gaps in any of these operations. Both are
computable before the search.

### Why this enumeration suffices

Start with a successful answer and use the
[clear-cut factorization](transmission.md#3-preparing-one-before-path)
and [common moves](probes.md#1-erasure-and-common-before-tests)
up to its marked source, exactly as in the last-call
proof. Each preceding part consists of an ordinary step,
first-order splits, their side answers and the new unary
implementations. Abstract the body at its exit over the
new unary variables as C. A step on an older unary name
can use the additional identity operation with that name
above the leaf. A step at a global has the indicated
root y. Such a part transmits **every** c over b,g
passing `c I ... I = g I`. Hence (1) with older unary
variables I by [open transmission](transmission.md#2-a-context-which-transmits-an-arbitrary-answer).
We justify that the size cutoff need not lose this
property or the needed inside hits.

* For the other arguments use the [last-call lemma](source.md#2-bound-the-argument-trees-independently-of-k).
  Apply the same lemma to every side answer off the path
  to C, abstracting the f's of its surrounding argument.
  This preserves all positive inside tests for arbitrary
  assignments to the f's, with the older names I at d
  and arbitrary on T. An answer using a substituted
  projection is taken **after** substitution.
* The path itself already uses only binary queries,
  f heads and older unary heads. Bound it independently
  of the latter. Run down it with the possible pairs
  (input, tuple of f entries), using all projections and
  constants for f inside and treating older unaries as
  identities. At each query or f, keep only the pairs
  selecting the path child. If **all** remaining pairs
  select it, skip the head for this argument. Otherwise
  the pair count strictly decreases. The before test
  on the continuing argument uses a tuple δ of projections
  and misses. The pair (d,δ) reaches the leaf, so it is
  never lost. For arbitrary older unary assignments an
  earlier constant can only stop this path sooner. A
  skipped head thus preserves the inside computation
  on all the required arguments, for arbitrary inside C.
* In the before test with δ the same leaf is reached
  and its unary arguments are I. All extra obligations
  of the sparse move are positive inside tests, preserved
  by the preceding comparisons. That move still suffices
  for every c passing the before test. In particular
  (1) follows again. At first-order roots just take the
  selected projection. The inside comparisons on T give
  preservation through the whole part by monotonicity.

There are at most `(r+1)∏(nᵢ+2)` non-unary-choice
heads on the path, excluding the leaf and ignoring older
unary names. A side answer needs that many more plus
possibly a final b. This proves (2). Collect each
remaining chain of older names into its single gap.
All the replacements hold on every needed assignment,
so apply them successively from the source back to the
root, keeping the older names free until their binding
part. Each gap in this choice still stands for a word
of the unary variables previously in scope.

## 3. Read an operation by a finite table

For each t and each word ρ without repetitions on the k
argument indices, compute the open ground normal form

```text
Pρ(z) = E[C := λv₁ ... vₖ.ρ(v) z]                         (3)
```

over b,p, the operation's own unary gaps w and a fresh
ground z. Use t in E and h = p. It is a word on the w's,
ending in z, b or p. Retain first occurrences. A z endpoint
means continue, either other endpoint means stop. Include
the empty ρ. These tables use **no current state**.

At a step choose, for each current gap a, a word αₐ on
the k indices, without repetitions. Replace the gap, in
all words reading it, by

```text
xₐ₀ i₁ xₐ₁ i₂ ... iₛ xₐₛ       if αₐ = i₁ ... iₛ .          (4)
```

All x's are fresh gaps. The same a gets the same string
on all tracks. On each track do the following.

1. Start with ρ empty and output the w word of (3). If
   it stops, keep that endpoint and finish.
2. At an x output x. At an index already in ρ do nothing.
   At any other index append it to ρ and output the
   corresponding w word in (3). If it stops, finish
   with that endpoint.
3. At the old endpoint keep it. In the output keep first
   occurrences of all names, as always.

### Correctness with re-entry

The intended expression is the preceding part E with C
set to the abstraction over v of A after (4). The x's
are unary parameters. At each gap substitute the unary
composition specified by (4). At d all the new gaps are
given I, so (1) restores the old evaluation with gaps I.

Fix one t and assign I,H,Z arbitrarily to each x and w.
For the resulting unary probes on ρ, a constant answer
persists on every extension of ρ by the
[prefix lemma](joint.md#2-exact-probes-for-a-prefix-of-a-word).
Dropping a repeated index does not change the probe,
since every denotable unary is I,H or Z.

Read (4) expanded in the old word. At the first x that
is a constant, say at z₀, the whole argument C now
agrees with `λv.ρ(v) z₀`, where ρ is the list of first
indices so far. With no such x take z₀ to be the old
endpoint and use the full list. Thus the actual result
is exactly `Pρ(z₀)`. The earlier probes in the scan do
not affect this result. Each either passes its argument
or is already that same constant. This proves the scan
for every assignment, including a stop with no more
indices and k = 0. By section 1 it proves equality of
the reduced words and endpoints. There is no assumption
that E calls C just once after the global supplies act.

## 4. The step only splits a bounded number of gaps

Require a chosen index occurrence in (4) to be its **first**
occurrence on at least one expanded track, before cutting
off suffixes. There is such a choice whenever there was
a successful run, as proved below. This leaves at most
rK occurrences across all the αₐ combined. It follows that,
writing n for the number of old gap names,

```text
new names in the state ≤ n + rK + B .                       (5)
```

At a removed occurrence the two surrounding unary gaps
merge. Gaps can carry arbitrary words in the older unary
names in the existence proof. Merging uses concatenation.
The order of the first indices in each track is unchanged.
For a formal check, assign arbitrary older values I,H,Z.
The removed occurrence follows the **very same** index on
each reading and thus does not matter on any tuple of
inputs to C. Deletion before substitution in E is valid by
the inside order, and before it just deletes an identity.
For the same reason the original fillings need not use
any index twice in one gap. If a name is never read, its
filling may be dropped. This proves the stated restriction
also for simultaneous readings on many tracks.

**Equivalence.** A successful prepared list gives one of
the start descriptions by the last-call proof. It comes
with unspecified fillings by words on all earlier unary
variables. Peel off the last preceding part. In each such
word separate its uses of this part's new v's, giving
(4) with the intervening older words as fillings of the
x's. Use the restriction just proved. Section 2 supplies
the part with w filled by older words as well. Section 3
then gives the exact state of the resulting description.
The before value with all older variables I is still right.
Iterate. At the outside no older variables remain. Thus
the endpoint on every track is p.

Conversely start with a witnessing syntax for a start
item. Each step of section 3 builds a new syntax for the
new state, with no choice of an earlier filling needed.
Use a fresh C and bind its arguments around the whole
old description after filling the old gaps. Each (4)
uses the corresponding formal unary arguments and the
new free x's. Use E with its new free w's. This is
capture-free and satisfies the same before test by (1).
A gap that becomes unread may be set to I. Finish at
acceptance by filling every gap with I, implementing h
and restoring the globals. Follow [the closing and
inhabitation conventions](source.md#bound-in-the-original-rules)
for pure and unrestricted substitutions.

Thus finite reachability of all p endpoints is equivalent
to the original question with common d. The orders of the
extra variables are at most three. They are eliminated by
substitution and normalization. No new parameter is
present in the resulting witness.

## 5. A bounded predecessor calculation

Compare two states only at equal endpoint bits. Say X fits
in Y if there is one injection of its names into those
of Y, preserving **exactly** which tracks read a name
and preserving their orders. Equivalently, delete whole
names from Y and rename simultaneously to get X. This
is decidable. More names are available for insertion in
the larger state.

A step from X lifts to Y. Use the same choices on matched
names, and empty words on the others. On each track
the sequence of index events is unchanged. New w's
and any stops are therefore the same. Matched names
have the same splittings and surviving occurrences.
All new names not accounted for can be ignored. Thus
the old result fits in the new one. In particular a
set closed upwards has predecessors closed upwards.

**Predecessor bound.** For a requested state with m names,
a basis of the one-step predecessors of its upward closure
is found by trying all predecessor states with at most

```text
m + rK                                                    (6)
```

names. Indeed take a step and one embedding of the request
in the output. Retain every old name giving rise to a
matched x, and every old name whose choice (4) contains
an index. Delete the others. At most m old names are
needed for the first purpose and rK for the second.
The smaller step still has all index events. The matched
w's and the surviving matched x's are unchanged. The
converse is the lifting argument. Renaming names 1 to n
makes each bounded enumeration finite.

Start with r empty words with all p endpoints
as a single generator of acceptance. Repeatedly take the
union with the predecessors, deleting generators above
others. At round n this represents exactly all states
reaching acceptance in at most n steps. Thus membership
of a starting state certifies success. If the upward
set stabilizes and there is no such membership it certifies
failure. A timeout certifies neither. This construction
uses [the idea of first visits to gaps](traversal.md#4-a-computable-stopping-bound)
in a different search, with a common injection for **all**
the words. We have not assumed that all such tuples form
a well-quasi-order.

## 6. A stopping theorem with a finite test

Here are two refinements of the search, followed by the
test. They permit arbitrary operations at a bounded number
of steps.

### Free unary operations

Let Γ be a finite list of unary operations over just
the globals, h and b. Require identity on d. Use at
least I and, for every realizable positive prescription
of I,H,Z on T, include one implementation and record
its actual entries. Use the questions from
[the sufficient test](source.md#sufficient). At **every**
state allow one fresh common gap at the front, before
the whole description. At termination allow a word on
Γ in every remaining gap. The finite closure of vectors
of I,H,Z under composition gives the exact choices. These
are sound additional options. For a finite acceptance basis
try at most r names. In any successful filling retain just
the first constant on each track with one. Delete the
other names. This preserves success including tracks with
no constant. To lift the result, fill all extra names by I.

The extra front gap can be added with each start and each
step, as one of the fresh names in the output, so (5)
increases by one and (6) is unchanged. It may be absent
for r = 0. In the abstract saturation we do not require
a name to be designated as the front one. All abstract
states simply use the same steps and terminal test.

### Mark at most r steps

For each initial t independently, tag p by the part
supplying it in a successful factorization. Include all
the part's implementations and its h. Do this before
inserting the arguments at C and before supplying the
older variables for the part's gaps. Supplying a variable
does not move a tag to the place of use. Leave the final
source unchanged. Normalize the ground answer with the
tags as fresh ground names. Mark the step owning the
answer if it is a tag. There are at most r marked steps
together. As in [the marking proof](transmission.md#5-retain-at-most-r-parts),
erase all p owned by unmarked steps to b. All the successes
survive by substitution in the tagged conversions.

Use at most r **live** steps, with the tables of section 3.
Every other step uses the **dark** version of that operation,
computed with `t° = t[p:=b]` and h = b in the operation
itself, still with w and C free. No such change is made
in the state or in the entries of Γ. The marking proof
gives completeness, starting with identities as fillings at
the root. For soundness restore the actual inputs at every
dark step. This only improves the answer. Compare arbitrary
assignments to the free unary variables and use substitution
at every part, as in section 3. The step count refers to
the tables chosen, not to any physical erasure in the printed
syntax.

### Remove a dark step by a direct substitution

Before testing the remaining dark tables, discard an
operation if the following check succeeds. Seek k+1 words
L₀,...,Lₖ over Γ and the operation's gap names w. Require
on **every** t and every assignment I,H,Z to w that

```text
dark E[C := c] hits    implies    L₀(c L₁ ... Lₖ) hits          (7)
```

for every denotable inside c. Try the reduced words and both
endpoints for c. For the L's the alphabet is finite too,
and no repeated letter is needed. The check is finite.
Identity before is automatic when w = I there.

In the existence proof remove every such step. Substitute
each Lᵢ for the corresponding v in the remaining fillings
and prepend L₀ by using the extra common front gap.
Simultaneously substitute for w the words in scope at the
earlier boundary. This produces just words in older unary
variables and Γ again. With several deletions at the same
boundary concatenate their outside words in the indicated
order. The implication (7) holds even when c itself uses
earlier variables. Fix their entries first. Monotonicity
then propagates the preservation through the retained parts.
This is an argument on the syntax with its fillings before
taking states. It does not assert that the two tables have
identical words. In particular (4) may be chosen afresh
after the edits. The proof of the rK restriction works
unchanged with Γ among the older names.

### Test on the remaining dark tables

In a dark table call a track **active** if the empty probe
ends at z. Otherwise it ends at b and the scan stops even
before the first x. Call that a **reset**. In a table
on a track, call a gap w **possible** if it
occurs in some output on that track, using any reduced
index word in the scan, including the empty word. Call
it **initial** there if it occurs in the output of (3)
for the empty word. Require the following for every dark
operation left after (7).

> Among active tracks, if w is possible on two or more,
> it is initial on every one on which it is possible.

The test is finite. There is no condition on an operation
used as a live step. In particular it may insert a common
name at widely separated positions in different words.

**Theorem.** If this test passes, a computable sufficient
bound on simultaneous local returns exists for the prepared
list. A failed test leaves section 5 available, without
guaranteed termination.

Among the active tracks of a dark step, a fresh name
appearing in more than one output word must have been
written before all the surviving x's in each such word.
Any other fresh name occurs on just one active track
and can be anywhere there. Words from different tracks
can still start with different permutations of the fresh
initial names, and stop at different positions. A reset
track forgets **all** old names. It can contain any of
the fresh names. We account for it separately below.

## 7. Why the saturation stops under this test

Here is the full comparison argument. It also describes
precisely what has to be recognized in the algorithm.
In this section forget the endpoint bits in constructing
classes of word tuples. Allow any bits and compare them
by equality afterwards. A **hereditary** class here allows
deletion of any individual occurrences, with removal of
names that then occur nowhere. We still compare states
only by deletion of whole names, as in section 5.

Use classes having the following stronger property. Even
if each name carries a label from an arbitrary well-quasi-order,
every infinite sequence of labelled members has an earlier
one fitting in a later one, with labels weakly increasing
under the injection. Recall that a well-quasi-order is a
reflexive transitive relation with this increasing-pair
property. We use finite products, finite unions with cases
kept separate, and Higman's lemma for finite sequences
under subsequence with increasing labels. To recall the
argument, each infinite sequence in a well-quasi-order has
an infinite nondecreasing subsequence. Otherwise one could
repeatedly choose an entry with only finitely many later
successors in the remaining sequence and discard them,
giving a bad sequence. More explicitly, discard such entries
and their successors until the remaining sequence has none
of these entries, then choose successive entries with
infinitely many successors in the current subsequence,
reapplying the discard argument within it. This yields
the product fact one coordinate at a time. For the word
fact choose a bad sequence of words, each shortest while
allowing a bad continuation of its prefix. None is empty.
Pass to a subsequence with nondecreasing last letters.
Splice the words of this subsequence with their last letters
removed in place of the tail beginning at the first chosen
word. An increasing pair of the shortened words would
extend to one of the originals. A comparison from the old
prefix to a shortened word would also have worked before.
This contradicts minimality.

Tuples with any fixed bound on the number of names have
the stronger property, by finitely many patterns and a
finite product of labels. They are hereditary. The following
operations preserve the stronger property and heredity.

* **Expansion.** Replace each name by a private list of
  distinct new names, shared between its tracks in that
  order. Keep any subsequence on each track. An empty
  replacement is allowed. For comparison, label the old
  name by the word of pairs (subset of tracks of a new
  name, its label). Use equality on the subsets. An
  increasing pair in this labelling gives the required
  injection on expansions.
* **Concatenation.** Concatenate two tuples track by
  track on disjoint names. Also allow any finite sequence
  of disjoint blocks from a given class. Use respectively
  products and the word fact on labelled blocks.
* **Private insertions.** Insert arbitrary names that
  each occur on one track only. On each old name record,
  for each track reading it, the labels of the inserted
  names immediately preceding it back to the previous
  old name or the start. Use a separate final list for
  each track. These are finite products of words of
  labels. Increasing comparisons preserve the inserted
  orders, including on empty tracks.
* **Bounded insertion.** Insert at most B+1 new names at
  arbitrary positions, independently on the tracks, still
  without repeats in any word. Fix by a subsequence the
  finite incidence and order pattern of the new names.
  Record their labels by a finite product. Also color
  each old name by the number of new names preceding it
  on each of its tracks. Require equality of this finite
  color in addition to the label comparison. This gives
  an embedding respecting all the insertions.

All these classes are effectively recognizable when the
starting classes are. In an expansion with n output names
delete old names with no surviving image first. At most n
old names are now needed. Guess their incidence, orders,
the assignment of the n names to them and the order of
each list. For a sequence of blocks omit empty blocks,
again leaving at most n. For insertions guess the set to
delete and check the remainder. Individual deletions in
the output simply restrict the choices in these operations,
using heredity in the old class when necessary.

For a class R write U(R) for the following class. Start
with an expansion of R. Prepend any finite sequence of
expanded blocks, each block originally having at most
B+1 names. Finally allow private insertions. It includes
R. It is closed under dark steps passing section 6 on
any subset of tracks all active for the step.
Indeed each old name splits into the ordered x's of (4)
with arbitrary suffix losses on the tracks. Replacing
the names of an expansion by further lists is again an
expansion. A private name still gives only private names.
The fresh names shared by two or more tracks can be one
new front block, including the extra common gap. Any
remaining fresh names are private.

Take R₀ to be U of the class bounded by the maximum number
of starting names including the front gap, using zero if
there are no starts. Define Rⱼ₊₁ to be U applied to the
bounded insertion of at most B+1 names into an expansion
of Rⱼ. A live step from Rⱼ always lands in Rⱼ₊₁ by (4)
and (5). Make these definitions on **each subset S of tracks**.
The classes are nested and an empty additional track can
be added at any index by using the same presentation.
With control j for exactly j live steps used, 0 ≤ j ≤ r,
require the following invariant for a tuple of words.

> For every S, the restriction to S is in R at index
> j + |S| on that track set.

It holds at the start. A live step increases j by one
and preserves the invariant by the bounded insertion
argument. For a dark step on S let A be the active tracks
in S. If A = S, use closure under dark steps as above.
Otherwise the old tuple restricted to A belongs at index
j + |A|. Extend it by empty tracks on the rest of S.
The new tuple on S can now be obtained by expansion and
at most B+1 arbitrary insertions. The reset tracks have
**no** old occurrences left. This fits at index
j + |A| + 1 ≤ j + |S|. This accounts even for unboundedly
many resets in succession.

The invariant is decidable and hereditary. With j fixed
it is a subclass of the full-track class at index j+r,
so it retains the increasing-pair property. No assumption
that every permitted tuple is reachable is required.

Do the saturation of section 5 in these classes with equal
control for comparisons. Include both permitted kinds of
step and the terminal test of section 6. The finite bases
still work. The restrictions are decidable and hereditary,
and successors stay in the indicated classes.
The bound (6) uses only deletions of whole names. If there
were infinitely many strict increases, choose one newly
included member at each. An increasing pair would put
the later one in an already included upward set. This
contradicts the stronger property, with trivial labels
and finitely many controls. Hence the saturation stops.

On success enumerate a run up to the reported round number
and reconstruct as in section 4, expanding Γ as well.
If D is the resulting ground head depth and K′ the bound
on original single-source tests per row and child, use
`(q+r)(K′)^D` as in [the previous bound](source.md#bound-in-the-original-rules).
On failure use zero. These are sufficient bounds for
some successful derivation when one exists.

## 8. A simpler input condition

**Corollary.** For each parameter y that can head a continuing
operation of section 2, at most one of the r dark supplies
`y(t°)` need fail the [test for two incomparable tags](paths.md#1-a-finite-test-on-each-inside-tuple).
The exception can depend on y. No test is needed at a
parameter that can only be the source or occur off the
continuing path. For example, a head always giving b on d
cannot satisfy (1). One can also omit heads for which all
their operations have already been removed by (7).

For clarity the test concerns one **individual supply** of
the parameter applied to a forest of argument trees over
their own f's and b,p. Two fresh unary tags at incomparable
positions must never both occur in the resulting ground
word. The linked finite closure on the four sets of tags
decides this. Compare [the earlier tree condition](orders.md#2-two-families-of-orders),
where the exception was common to all globals.

**Proof.** On an active track a call of C is reached. In
fact setting C to the constant at z and all w to I gives
z. A gap above the distinguished leaf is therefore initial
on every active track. Otherwise replacing its whole subtree
by b would leave the result z, although the only possible
source of z was in that subtree. So any gap that can be
delayed on an active track is incomparable with the leaf
in the written operation.

Suppose this same gap is possible on any active track.
There is a word ρ for which the probe reads it. Set the
endpoint of the probe to b, which preserves all unary tags.
Insert a second tag a just around the distinguished leaf.
This does not lose the gap, since setting a to I gives the
original word. The tag a must survive as well. Otherwise
replacing a by the constant at a new ground name z and
all the w by I would still give b. But this replacement
turns the leaf into z and is exactly the empty probe with
all w set to I, giving z by activity. This argument works
even when the supplied operation makes several calls in
different environments.

For the test forest substitute `λv.ρ(v) b` for C and set
all w except the indicated gap to I. At this dark input
the binary queries with their branch holes free are
projections or constant b. Thus either they delete sites
or they keep them at the same ancestry relations. The
resulting trees have just the allowed first-order f heads,
b and the two incomparable tags. Both survive, so the
supply fails the test. Under the corollary this can happen
on at most one track. This proves the condition of section 6.

## 9. An example with different exceptions

Use `S = o → o`, `C = S → S → o` and two parameters
`y₁,y₂ : S → C → o`, plus `e : S → S → S → o` and
`w : S`. The order of their abstraction to a ground
answer is five. Let `K x = λz.x`. Here are the possible
y operations applied to f,c.

```text
D f c = c I f
A f c = c (λx.c I (K (f b))) Z
L f c = c I Z
R f c = c Z I
```

| Input | y₁ | y₂ | e u v₁ v₂ | w |
|---|---|---|---|---|
| before | D | D | `g (λx.u (v₁ (v₂ x)))` | I |
| t₁ | A | L | `u (v₁ b)` | H |
| t₂ | L | A | `u (v₂ b)` | H |
| s | L | L | `u p` | Z |
| r′ | R | R | `v₁ (v₂ p)` | Z |

At d the value of e is constantly b, hence e cannot
head an operation transmitting C. The supplies L,R
read only one path. A can read the two arguments, seen
by tagging the result of f and the body of `c = λu v.u (v b)`.
Thus y₁ and y₂ have different exceptional tracks. The
corollary applies. A witness is

```text
y₁ w (λu₁ v₁.y₂ w (λu₂ v₂.e (λz.u₁ (u₂ z)) v₁ v₂)) .
```

Start with three gap names a,c₁,c₂ in `e a c₁ c₂`.
The tᵢ word is acᵢ on b, the s and r′ words are a
and c₁c₂ respectively on p. Use the dark operation
`E[C′] = y₂ w₂ C′` with a gap w₂. Put its first index
in a and its second in c₂. On t₂ the probes on the
empty word and the first index pass. The probe on 12
gives `w₂ b` and stops. Thus this is a genuinely
**delayed** insertion, private to t₂. On t₁ only the
first index is read and passes. On s and r′ only the
required index is read and passes. Next use the
corresponding step for y₁, inserting its first index
in the space **before** the previous first index and
its second index in the space for c₁. On t₁ this
produces `w₁ b` up to unused gaps. On t₂ the previous
insertion survives. At the end set both w₁ and w₂ to
the available w and all unused gaps to I.

This example has no source-first answer. On d,t₁,s and
on d,t₁,r′ use the relation excluding (p,p,p) as in
[the single-operation example](joint.md#5-four-requests-with-a-dark-higher-head).
The same proof applies to y₁. For y₂ the triples of
arguments to its callbacks are (I,I,I) and (f,Z,Z)
on the first group, (I,I,Z) and (f,Z,I) on the second,
where f denotes the first argument on d. All are related.
The e triple is related since its entry at d always
misses, and w is related on both groups. Thus first-order
operations cannot split the groups before reaching e.
All three arguments of e must be I at d. The first
must transmit p at s. The second must transmit p at r′
because it is the outer operation on that input. Neither
can be H on t₁ by the two relations on (p,b,p). Thus
the composition on b cannot hit at t₁. Nothing about
the third argument at r′ is needed.

In an earlier attempt the other y on a t row ignored f
and gave its callback I,I. That choice would have needed
(f,I,I) to be related on the second group, which fails
when f = H. Using L and separate v arguments removes
that premise.

## 10. Checks and remaining gap

Run `python3 -B insertion.py` in this directory.
The [program](insertion.py) checks the two-step
reconstruction, 15 typed rows on the witness and omissions
with two evaluators, and three packed equations by
normalization. It compares the scan to open normalization
in 6,138 cases, including 682 resets. It tests 2,250 small
steps, 700 merges, 9,914 predecessor restrictions and
6,750 lifts. The rK term of (6) with m = 0 can be needed
even with one index. Two disjoint one-letter bad words
and the operation `c H` on both tracks need both old names
to force two good endpoints in one step.

The script tests the key calculations. It does not generate
the full operation set, implement unrestricted saturation
or check the general proofs mechanically. In particular,
two active tracks may both delay a shared insertion. Then
the argument placing new shared letters at the front fails.
A decisive next step would be to compare predecessor bases
despite those delayed insertions, or to show that another
effective replacement can remove them. Distinct before
erasures would also require a separate argument.
