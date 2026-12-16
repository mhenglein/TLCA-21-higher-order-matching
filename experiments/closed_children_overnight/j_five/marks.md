# Mark positions instead of retaining all the orders

**Ordinary decision theorem for review.** At the order-four
target `J = λg.g (λx.x)` with unknowns through order five, use
one common erasure before. The [reverse search](insertion.md)
stores a word on each of r inside inputs. A word can be
arbitrarily long. Different inputs can read the same names
in different orders. [Forgetting order](protect.md#6-why-forgetting-order-is-only-a-necessary-test)
can change the answer even on two inputs.

Here is a finite test on **individual inputs**. For an input
passing it we need only

* at most `r + r² K` marked positions in order and
* which names lie in each of the intervening regions, with
  **no ordering inside a region**.

K is a computable bound on the number of unary slots in a
step. There is no further restriction on stops or on the
number of calls of a continuation in the supplies.
A new name can be shared by many inputs, appear at
different positions on
them, appear for the first time at a stop, or occur in
lists ordered differently on different inputs.

**Result.** If all but at most one input pass, the list
has a decision and a computable sufficient bound on
simultaneous local returns. Section 6 permits more exceptions.
No bound on the number of inputs or parameters is required.
The displayed number bounds marks in this decision. The
bound in the original rules follows by reconstruction. This
is not a decision for arbitrary order-five inputs at J.

**Reason.** Work backwards from *requirements* on words.
Mark the positions at which order matters. At an ordinary
step each required mark comes from at most one old position.
This even works at the end of a word cut by the operation.
A bounded number of other steps can use more marks.
A marked occurrence can transmit an arbitrarily long list
of earlier requirements in its unmarked regions. Termination
uses the subsequence order on one remaining fully ordered
word, with a finite label for each position.

## 1. Exact search

Take the [two levels](rows.md#1-terms-and-levels) on one atom
o of order one, arrow order `max(1+domain order,range order)`.
Use αβη conversion, long normal forms and simultaneous
capture-free substitution. In one prepared list for an
unknown, with global parameters of order at most four, the
q ≥ 1 before inputs demand `g I`. Erase `g : (o → o) → o`
to `λu.b` and normalize. Require one common tuple d.
Inside inputs t in T demand the fresh ground pin p.
Let r = |T|. Allow the spare b and, after the inside-only
check, h given b at d and p inside. A solution of that check
implements h. No actual solution writes g or p. Put
`S = o → o`, `I = λx.x`, `H = λx.p` and `Z = λx.b`.

Here are the rules we use from the
[exact reduction](insertion.md#2-a-finite-set-of-operations).

1. Use the [finite starting tuples](source.md#2-bound-the-argument-trees-independently-of-k).
   A state is a word per input, called a track, ending in
   b or p. Keep only first occurrences of unary gap names
   within each word. The same name has the same filling
   everywhere. Track orders can disagree. Also allow one new
   common name at the front of each state, including a start.
2. A step takes an earlier operation E with k ≤ K indices
   and its own fresh names w. At d with its own names I
   it must give `C I ... I` by open equality, where
   `C : Sᵏ → o` is the continuation. Use the
   [finite tables](insertion.md#3-read-an-operation-by-a-finite-table)
   on reduced words of indices. To compute the table at ρ,
   give C the term `λv₁ ... vₖ.ρ(v) z`. It yields a word of
   w's ending at the fresh variable z (pass), b or p (stop).
3. Assign to each old name a word of distinct indices,
   retaining at most rK index occurrences **in total**.
   Each old name x expands into an alternating sequence of
   old pieces and indices, starting and ending with a piece.
   A piece is named by x and its piece number. Make the
   same expansion everywhere x is read.
4. Scan separately on each track. Emit the empty probe first.
   Read the expansion, copying old pieces. At the first
   occurrence of each index extend the reduced prefix ρ
   and emit the table result. At a stop set the endpoint
   as indicated and discard the unread suffix. Otherwise
   preserve the old endpoint. Again keep first occurrences
   only. In particular a probe emits only those fresh names
   not yet seen. The extra front name is separate from the
   empty probe and always precedes it.
5. At most r steps are live, using the actual inside
   supplies. All other steps are dark, erasing p to b in
   E, including h, leaving the old state and gap names
   unchanged. Dark stops give b. See
   [marking the suppliers of pins](insertion.md#mark-at-most-r-steps).
   This marking of **steps** is separate from marking
   **positions** below. The total bound rK in part 3 can
   always be achieved since only first uses of indices
   matter. We allow redundant placements within that bound.
6. At termination give each remaining name a unary
   implementation from the finite library
   [Γ and its composition closure](insertion.md#free-unary-operations),
   identity at d, with entries I,H,Z on T. The first
   nonidentity in a word gives the answer. Otherwise take
   the endpoint. Demand p on all tracks.

All these operations are on the shared names, before their
fillings are known. This is why it matters that the scan
proof uses arbitrary assignments to the free gaps, including
in a repeated call. A smaller list of operations is permitted
when proved sufficient for existence, for example the
[reduced family](dense.md#9-a-family-of-order-five-inputs).
No index restriction will be imposed on the number of uses
of a binder in a candidate answer.

## 2. What a single input has to remember

Choose a set P of tracks for the test. Let A be the other
tracks. For every dark operation and every track in P do the
following finite check on the **scan of the indices alone**,
including the empty probe. Ignore old pieces. Count initial
w's among the names already seen. A reduced index word
passes if the whole scan on it has no stop.

1. If one permutation of an index set F passes, then
   **every** permutation of F passes. On all of them the
   **set** of emitted names must be the same. Their order
   can differ.
2. From a passing F take one extra index i outside F.
   The list of names first emitted at this event, **in
   order**, must be independent of the preceding permutation
   of F. Include the case of a stop at i. Whether it stops
   is already fixed by 1 and the stop result is b.

There is no restriction for an operation stopping at the
empty probe. Other tracks can have other tests, sets of
emitted names, and completely different orders at one event.
If k ≤ 2 then part 2 is automatic. Part 1 then only has
content at the two orders 12 and 21. In particular it is
automatic if both stop, even if quite different names are
read on the two stops.

**Consequence.** Suppose a region of old names is entered
with a passing set F. If one ordering of that region passes,
then every ordering passes, with the same set of indices
and of fresh names seen by the end. The region emits the
same set of old pieces and new names. Indeed the expanded
region presents the same set of indices, possibly with
repetitions. Retaining first readings through the end of
the region gives a permutation of the same union. Use
part 1 and subtract the names already seen. The fresh
names emitted *inside* that region need not have the
same order relative to the pieces.

Now encounter one particular old name x after such a region.
The entire output **at x** including the copied pieces, any
fresh names, and the position and result of a possible stop
is determined by F at entry to x and the placement in x.
Read x's fixed expansion. A repeated index does nothing.
At a new index apply 1 and 2, updating the set until a stop
or the end. Thus the assertion applies even if x contains
several indices. The front and the empty probe have their
own fixed output independently of the old order.

## 3. Requests

A request specifies a finite set X of names used at least
once in the following data.

* On each track in A give an ordinary reduced word on some
  members of X with its endpoint.
* On each track in P give one of the following two forms.
  A list consists of marked names in order, with disjoint
  unordered sets of other names in the regions before,
  between and after the marks. Empty regions are allowed.
  No name occurs twice on a track.
  * **Full.** Use the whole list, including its final
    region. Require endpoint p.
  * **Prefix.** Use the list through the last mark, with
    **no** region after it. Allow also the empty list with
    no marks. Take b as endpoint of this prefix, and
    disregard any suffix in a word being tested.

A state meets the request if there is **one injection** of
X into its names with these properties. Restrict each A
word to the image. It must be exactly the specified word
with the stated endpoint. On a full P track the same rule
applies up to permuting names within each region. On a
prefix track first choose a prefix and give it endpoint
b, then restrict. One can always cut just after the last
matched mark, or at the start in the empty case.

In particular **absence matters**. If a name is required
on one track but absent on another full track it must
actually be absent there. On a prefix track it may be in
the ignored suffix. A representative of a request has
precisely the listed names and no suffixes, with one of
the finitely many orders chosen within each region. A
request therefore has finitely many representatives.

### Why the prefix convention is safe

Deleting other names corresponds to setting them to I.
Truncating a word after a prefix and giving it endpoint b
weakens the result on every assignment. For an explicit
step argument let one state extend a second by extra names
and, on some P tracks with endpoint b in the second, by
arbitrary suffixes with arbitrary endpoints. This means
that after deleting the extra names the first state has
the prescribed prefixes on those tracks and equality on
the others. Use the same placements on the matched names,
and empty placements on the extras.

On equal tracks all index events are unchanged. On each
prefix track the scan agrees up through that prefix,
ignoring the extra old pieces. If it stops there, the
result agrees all the way, even on an early p. Otherwise
only a b endpoint in the second can still be extended.
First readings on the longer word cannot be moved into
the prefix by an extra suffix. The same comparison
therefore holds after the step on the corresponding old
pieces and fresh outputs. Names invisible in the shorter
state can be left unused. This also proves lifting of a
terminal success by filling extra names by I. In particular
if the shorter state already meets a further request, so
does the extension. A full track in P must have p in the
shorter state, so it cannot be one of the strict prefix
weakenings.

### Terminal requests

Make a finite list using at most r names. Allow all
ordered words on the A tracks. On P mark **every** listed
name. Try one filling per name in Γ. On full tracks check
the terminal result. On a nonempty prefix require that the
last mark is the first H and that all previous entries are
I. Do not accept an empty prefix at this terminal test.

This is exact. Given a successful filling, retain the name
of the first constant on each track with one. On P take
the prefix ending there, or use a full track when there
is none. On A keep the restriction of the full word with
its endpoint, including any retained letters after the
first constant. Every retained name is used on at least
one displayed track. There are at most r names. Conversely
every representative of a passing request succeeds, and
the lifting argument applies. With r=0 the empty requirement
works.

## 4. One step backwards without more marks

Given a desired request D with m names and at most n marks
on each P track, compute predecessors for a specified
operation. Try all input requests R on at most

```text
m + rK names .
```

Allow at most n marks per P track for a dark step and at
most n+rK for a live step. For a proposed R try a **single**
placement in its names respecting the total rK bound.
Check that after this step **every representative** meets
D. One can even insist on the same mapping of D's names to
output names in every check. Call this the predecessor test.
It is finite without any assumption about a bound on m
throughout a search.

**Lemma.** A state admits a step to a state meeting D
exactly when it meets one of these predecessors.

Soundness is the lifting argument of section 3. For
completeness fix an actual step and an injection witnessing
D at its output. The following construction supplies R.

### Keep the necessary old names

Keep every old name whose expansion contains an index and
every parent of an old piece used by the injection.
There are at most rK of the first kind and m of the
second. On A use precisely the restriction to these names
and the true endpoint. The scan on this restriction has
all the same events and needed pieces.

On each P track start with this restriction too. Map
each output occurrence used there to the old name whose
expansion produced it, whether a piece or the first
appearance of a fresh name. A name produced at the
front or by the empty probe has no parent. One fresh
name can have different parents on different tracks.

### Choose input marks on P

For a full output with p from the old endpoint, take a
full input with p. This case uses a scan with no stop.
A full output with p **from a stop** requires a live step.
Use the input prefix ending at the old name containing the
stopping event, or the empty prefix for an initial stop.
For a prefix output, take the input prefix through the
parent of its last mark, or the empty prefix for an empty
output or a last mark in the initial output.

Mark the parent of every required output mark when it
has one, just once if several have the same parent.
For a live step additionally mark **all** retained
names in the chosen portion that have an index. In
particular this marks the parent of a noninitial live
stop giving p. There is no need to mark any other end
of a nonempty input prefix. In the prefix-output case
that end is already a parent of a required mark.
Thus each new nonempty prefix ends at a mark, and the
claimed budgets hold.

Use the actual remaining names between marks as the
unordered sets of R. Ignore old names no longer visible
on any track. No required piece has been lost. If a
chosen index is now invisible everywhere, leaving out
its placement cannot change a visible prefix. Even if
the last retained parent contains several indices, keep
its whole placement. The output prefix can end **within**
its expansion. Treating it as if only a single index
had been put there could give a wrong answer on another
track.

### Check every representative

The actual orders chosen above give one representative
on which the desired mapping still works. On a full
track stopped by a live step, that very stop remains in
the prefix. On a prefix output with a last mark the
entire portion through that mark is unchanged. This
includes an occurrence in the initial output, with
empty input prefix. With an empty prefix output there
is no condition. On the other tracks the required
full order survives restriction to the desired names.

Consider any other order in the unordered regions.
For live steps these regions have no chosen indices.
For a dark step, between the beginning and every
required mark all the **complete intervening regions**
pass in the actual scan. The same holds after the last
mark of a full output when the endpoint is transmitted.
By section 2 every such region still passes and emits
the same **set** of names. At each marked old name the
output itself is unchanged in order, including any
first appearances at a stop. The same assertions hold
for the live case because all index events are in
marked names. The initial output is fixed in either
case.

No complete unordered region can contain a required
output mark, by the choice of parents. It contributes
to at most one unordered region in D. No occurrence
required to be absent on the displayed portion can
move there. Indeed on this portion the regions have
unchanged sets, and the marked expansions and the
initial output are fixed. The only cut **inside** an
expansion is at an exactly reproduced output mark.
An initial stop with no old positions needed causes
no exception. Thus the same mapping into the actual
piece, w and front names works on every representative.

This proves completeness. The argument only marks
positions actually needed for the comparison. In
particular many losses of suffixes at different dark
steps do **not** require one more mark per loss.

## 5. A terminating algorithm

Use a control j = 0,...,r, counting live steps allowed in
what remains of the run. At control j the bound on marks
per P track is

```text
r + j rK .
```

Put the terminal requests at every control. Close backwards
using section 4, from j to j for dark steps and from j to
j+1 for live steps when j < r. Try all operations of the
specified kind. Each round is finite.

Use the following comparison at a fixed control. The form,
mark count and endpoint data on every track must be identical.
For a name record its status on each P track, one of

* absent,
* the h-th mark, or
* an unmarked name in region h.

Use one injection preserving these labels exactly. On A
require exact incidence and preservation of the orders, as
in the [original comparison](insertion.md#5-a-bounded-predecessor-calculation).
In particular every mark of the larger request has to be
used. Delete a request if another retained one fits into
it. Ties require retaining just one.

Every state meeting the larger one meets the smaller one,
by composing injections and using the same prefixes. This
justifies deletion semantically. More precisely, section 4
gives the exact union of one-step predecessors on **all**
concrete states. Thus replacing a list by any sublist
with the same union of satisfying states does not change
the represented predecessor set. The argument does not
require the putative predecessor's witnesses to be unique.

With A empty or a singleton the comparison is a
well-quasi-order. Pass to a subsequence with the same
finite control and mark structure. Encode the names in
order on the one A track as a word of the finite P
labels. Encode the remaining names by another word,
sorted by label. If A is empty all names go to the
second word. Subsequence comparison on both words
implies our comparison. Apply the finite-product and
word facts from [the earlier proof using Higman's
lemma](insertion.md#7-why-the-saturation-stops-under-this-test).
No information about the identities of the infinitely
many possible variable names is needed.

Stop when a round adds no request escaping comparison
with some old one. This must happen. Otherwise the
successive escaping requests would form an infinite
sequence with no increasing pair. The replacements of
older requests by smaller ones preserve this argument
by transitivity. At stabilization the represented union
is closed under predecessors. It includes precisely
the states admitting a finite successful continuation
within the live allowance, by section 4 and induction
on the number of steps.

Test the starting tuples at j=r by the finite injection
test. If none qualifies, return zero as a sufficient
bound. Otherwise a successful run exists within the
number of rounds taken. Obtain one by finite enumeration
to that depth, or keep the step evidence and lift it.
Implement every gap uniformly and eliminate the
implementations and h by substitution. Restore actual
supplies in dark steps and normalize. Use the
[separate inhabitation check and closing convention](source.md#bound-in-the-original-rules)
for pure and unrestricted substitutions. With D the
ground head depth of this witness and M ≥ 1 an upper
bound on tests sent by one original row to a child
in the [single-source rules](tokens.md#2-a-smaller-kind-of-move),

```text
(q+r) M^D
```

bounds simultaneous rows, hence simultaneous local returns,
in some original derivation. For nested left sides the
[finite preparation](rows.md#3-removing-nesting-from-the-input)
still has to cover the relevant lists. Failure of a table
test alone does not reject a list.

## 6. Allow several fully ordered tracks

Here is a more general statement of the order requirement.
One may use any effective family of classes of tuples on
A alone with the following properties, with one class at
each control j.

1. All starting restrictions on A are in the class at r.
   Membership is decidable and preserved by deletion of
   whole names. The classes have the increasing-pair
   property under the A comparison even with extra labels
   from any finite set compared by equality.
2. On these restrictions each dark step stays in its class
   and each live step goes from j > 0 to the class at j−1.
   Use the actual steps, allowing redundant index
   placements and the common front gap.

Restrict requests to those with their A part in its
class, forgetting names with no A occurrence for this
membership test. The well-quasi-order proof uses the
labelled property and the same second word for names
occurring only on P. For correctness, for any concrete
input state in its class, all its successors have A
parts in the required classes, and the predecessor
construction keeps only a restriction of the old A
part. Thus the saturation proof on this invariant still
holds. No test on the order of P names inside a region
is introduced this way.

For example the [class of section 7 of the reverse
search](insertion.md#7-why-the-saturation-stops-under-this-test)
works under its dark-table test applied **just to A**.
In detail, for each remaining dark operation consider
those tracks in A with a passing empty probe. If a fresh
name is possible on at least two of those tracks,
require it to be initial on every such track on which
it can occur. One may choose different exceptional
tracks at different operations. Use the class there
with r−j live steps taken, allowing the stated bounds
for all subsets of A. Its closure proof treats old
pieces as expansions, so additional redundant indices
needed on P cause no difficulty. No operations are
discarded by a test on A alone. Any earlier deletion
of an operation must be licensed on **the full input**.

## 7. A family of order-five inputs

Take any number of globals through order three, or
constantly b on d through order four. Also permit any
number of y's of order four as follows.

```text
C = S → S → o          y : Sⁿ → C → o              n ≥ 1
D f₁ ... fₙ c = c F₁ F₂                            at d .
```

Here each Fᵢ is an arbitrary unary word on the f's,
identity if empty. Require each f to occur at least
once in their union. At one common inside input the
supplies may be arbitrary. On every other input
check the two dark probes 12 and 21 for

```text
y w₁ ... wₙ C′
```

where C′ is the continuation, with all the w's free.
Require that they both stop, or that they both pass
and have the same set of first readings. This is a
test on just the y's. It suffices for the decision
of section 5 with K=2 after the following reduction.

Use [the unary-side-argument reduction](dense.md#9-a-family-of-order-five-inputs)
with the following details for several such arguments.
At a cleared boundary all older locals are unary and
I on d. The source itself uses the general starting
enumeration. A preceding head constantly b on d is
impossible. With a head of order at most three or a
continuation in any f argument, there is no new unary.
At a continuation in c evaluate the f arguments at
d. They give I or Z.

* If all give I, apply the [unary word construction](blocks.md#zero-new-inputs)
  to each of them, with its ground argument as the
  hole. Each can be improved by a word in older
  names and Γ, on all inside evaluations with the
  older names given arbitrary values. All keep the
  identity at d. Use these words in w₁,...,wₙ.
  No calls in the f arguments are assumed linear.
* Otherwise replace the f arguments giving Z by
  `K h`. Other f arguments can again use their words.
  At d each Fᵢ using any replaced f gives Z.
  Replace the corresponding binder in c by `K h` too.
  Keep only the other binders. This preserves the
  before evaluation, since the path being followed
  goes into c and all f arguments are dark before.
  It only improves inside evaluations. At least one
  slot has gone, by the occurrence condition.

As in the cited reduction, these are special cases
of going to the next cleared boundary. They descend
into the actual argument body, with h treated as
one auxiliary name. Remove operations with at most
one remaining index, using the same word construction
and [the two probes](probes.md#3-the-two-probes)
on live supplies **before marking steps**. The probes
are unary expressions transmitting at d, so their
implementations in older words and Γ work simultaneously
on all assignments. What remains uses only the
displayed operations. Section 2 applies as claimed.

For explicit choices let F,G be any unary words on the
f's. Write `K z = λx.z` in the term displays. On the
tested inputs each y may independently use
any of these dark supplies.

```text
c F G
c (λx.c I (K (F b))) Z
c Z (λx.c (K (F b)) I)
c I Z
c Z I .
```

In the first case both 12 and 21 pass and read the
union of the two sets of letters. Their orders may
differ. In the next two cases both stop. The first
of these can emit the whole F for the first time
while stopping on 12, the second on 21. Even the
orders of such lists at **one** event can conflict
across the inputs. The last two supplies stop on
both orders. For the exceptional input one can use
`c Z (λx.c F I)` which passes on 21 but fails on 12.

This includes the case of [opposite readings at a stop](gates.md#7-a-limit-of-the-local-test),
now with arbitrary additional tested inputs and arbitrary
sources constantly b on d. It also includes the
[example requiring a preceding dark head](joint.md#5-four-requests-with-a-dark-higher-head).
No supply of a gate that separates an input from all
others is assumed. The order of the unknown with at
least one such y among its parameters is five.

### Why the test on passing sets matters

Take `Q f c = c Z (λx.c f I)`. On an input with Q let
two old names a,b′ be placed with indices 1 and 2
respectively. Order b′a passes, emitting f, while
ab′ stops at once without f. A full output requiring
just endpoint p and no names has zero marks. It
can be obtained from b′a with old endpoint p.
Treating the input as one unordered region loses this
guarantee for the very same placement. This refutes
the representative argument without the test. It
does not rule out a different placement or a different
termination proof.

There is also a reason to check the *list* in part 2.
Take three indices and the operation

```text
c I I (λx.c (K (f (g x))) (K (g (f x))) I) .
```

Here f,g are the two fresh unary names, with g local to
this display. Every scan passes. Both names occur iff
index 3 and at least one of 1,2 occur. But 123 emits fg
and 213 emits gf at index 3. Thus marking only the third
parent while leaving the two earlier parents in one
region does not fix the order across the new mark.
The calculation permits re-entry. It does not replace
the second occurrence of c by a fresh callback.

## 8. Bounded checks and open step

Run `python3 -B marks.py` in this directory. The
[program](marks.py) uses Python 3.9.6 and typed probes.
It checks thirteen dark tables, the failed tests of
section 7, and the parent-mark argument on 3,600 sampled
placements and requested portions of a track (seed 30012,
up to six names and two indices). It tests **all**
representative orders of the resulting marked portions,
7,395 in total including 3,795 reorderings. There were
1,354 cases using fewer marks, 46 full outputs from
live stops at p and 158 prefix endings at new names
of noninitial b stops. The single-track check permits
redundant index placements, as if needed elsewhere.
It does not run the whole saturation.

The same program checks 21 typed rows by two evaluators
and three packed J products by normalization. Its example
uses `D f g c = c I (λx.f (g x))`, two lists fg,gf at
a stop on 12, a stop on 21, one exceptional input, and
the last two supplies displayed above. In the actual
term both gate parameters are used. Omitting the call
or moving the first gate to the front fails. Those
failures concern the tested terms only.

With multiple inputs that can distinguish the orders
of a passing region, section 4 can require extra marks
even in a dark step. The unresolved question is how to
bound such extra obligations, or keep enough of their
relative order to recover a common witness. This proof
has no Lean or independent review claim.
