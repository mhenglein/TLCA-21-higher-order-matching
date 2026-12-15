# A third functional argument for the exact pair 1 and 3

**Draft ordinary theorem for review.** Let F and G be tuples of
closed pure simply typed terms, with matching types of order at
most four. Use one atom o of order one and
`ord(A → B) = max(1 + ord(A), ord(B))`. Write the type of each
entry as `D₁ → ... → Dₘ → o`. In each callback type

```text
D = (oʳ¹ → o) → ... → (oʳᵏ → o) → o
```

allow up to **three** positive r's. There is no limit on the
number of zeros, the positive arities or m. With `a : o` and
`c : o → o` decide whether one Z satisfies, modulo αβη,

```text
Z F = c a            Z G = c³ a.
```

Z has order at most five. It may duplicate, erase, and nest its
calls without restriction. Extra atoms in a witness can be
identified with o and extra names replaced by constant functions
returning a. The supplies themselves use neither a nor c.
For single inputs the equivalent pure observation uses Church
numerals one and three, by abstracting c and a.

This extends [the two-slot result](three.md). Its prototype
still reports `UNKNOWN` for some cases covered here.
The proof below needs a series of auxiliary tests of unbounded
length. We give a computable sufficient bound for the series
and examples where the least successful length tends to
infinity. The main question always has the fixed outputs
one and three.

## 1. Word tests

Write X for a fresh unary letter, and likewise for other
capital letters. The seed is a. For brevity omit a and write
juxtaposition for composition in outermost-first order. For
each test seek a single ground term over these letters, the
seed and the parameters y which receive the tuples. Call
the y's globals. After supplying F or G the answer must be
the specified word. A witness also works as an operation
with each letter replaced by a unary function and a replaced
by an arbitrary ground term. This follows by simultaneous
substitution in both conversions, since the supplies are
closed and pure. Use fresh binders throughout.

Here are the tests. Use positive exponents for `+` and
nonnegative exponents for `*`. Different exponents need
not be equal. The names B and A stand for two different
letters.

| Test | F | G |
|---|---|---|
| target | `X` | `XXX` |
| strict | `XY` | `XYX` |
| weak | `XY⁺` | `XYX` |
| loose | `X B⁺ A B*` | `X B A⁺ X A*` |

For **chain n**, n ≥ 1, the letters in order of first
appearance on **each** side must be

```text
X, T₁, T₂, ..., Tₙ, A.
```

All must appear. The following are all the extra requirements.

* On F, X and A appear once each. A repeat of Tᵢ must
  wait until the first occurrence of Tᵢ₊₁, where Tₙ₊₁ = A.
* On G, X appears twice and T₁ once. The second X must follow
  the first A.

Thus chain one is loose with the added condition that the B
before the first A appears just once there. If chain n holds
so does chain n+1. Replace Tₙ by the block Tₙ Tₙ₊₁ with a
fresh last letter. This preserves even the G condition for
n = 1. A strict operation gives every chain by replacing Y
by the whole guard list T₁ ... Tₙ A.

The plan is to decide weak, then loose, then the least
successful chain length if one exists, then strict, then
the target. A failure of weak or loose is not used as a
substitute for checking the target.

## 2. Shared trees and the one extra occurrence

Here are the facts we use from
[the first argument](three.md#1-words-and-an-initial-test).
They apply at all arities.

1. Check if a term gives the empty word on just one side.
   If so, all the tests succeed. Replace its step by a
   constant returning the desired nonempty-side answer,
   and its seed by the desired empty-side answer. For
   effectiveness, the [context lemma](unbounded.md#1-one-call-can-minimize-either-coordinate)
   with `i = 0 ⇒ j = 0` and its converse reduces this to
   a single common call. Pairs of output lengths related
   by these tests are preserved by common successor. In
   the single-call search erase repeated visits as below.
   Presence of a letter is unchanged.
2. Otherwise, specialize a ground body on the globals, leaving
   arbitrary local variables of type `oʳ → o` free, including
   the letters. Obtain two first-order trees. On each path
   keep the first occurrence of a variable. At a later
   occurrence follow the same arm it selected earlier on the
   path and omit this head. The two resulting trees agree.
   At a first disagreement set all old heads to their recorded
   projections, one differing new variable to a constant
   returning `X a`, and all others to constants returning a.
   This would distinguish emptiness. This reasoning works
   also after putting fresh unary tags into a common term.
3. A long solution to any listed test must now start at
   some global y. An initial X would leave X present only
   on G in its argument. Set every other letter to
   identity to get a contradiction. At y contract the
   callback bodies by step 2. The **core** is y applied to
   the common trees as actual arguments under their slot
   binders. The heads on a path are distinct slots or
   letters, ending in a or a ground slot. Thus for a fixed
   alphabet the cores form a finite effective list.
4. In the written long F or G entry at y all further
   binders inside its body are ground. Evaluate each call
   of a formal callback leaving enclosing ground variables
   free. Each supplied slot gives a word on its own
   selected argument or a word on a fixed leaf. In the
   latter case it ignores its own arguments. These
   choices, including which leaf is returned, are unchanged
   by contraction. In an invocation an omitted repeat of
   a projecting head would just contribute another copy
   of a prefix already seen. A repeated terminating
   head cannot be reached. Induction up the written
   slot bodies shows that contraction deletes letters and
   preserves all first appearances in order.
5. Each unit of a chosen letter in the core result has
   a multiplicity in the uncontracted result. Trace the
   unit down into each contributing slot prefix until
   reaching its literal. Multiply, along that trace, the
   numbers of visits to the corresponding heads in the
   successive invocations, including the literal. Each
   number is one plus the restored repeats on the path
   taken in that invocation. Add these products over
   the original units. Indeed evaluation adds prefixes,
   using the same prefix multiplicatively for a repeated
   head. This also counts an invocation used in several
   copies of an outer prefix. See the
   [count calculation](three.md#what-a-repeated-test-contributes).

For loose, strict or a chain, deleting repeats preserves
the F conditions and all G conditions except that one X
may disappear. When the core has two X's on G, both have
survived, as have the first visits, so it is already a
solution. Otherwise there is one X on G. For the target,
the remaining case will have two X's on G and need a third.

In each remaining case the G increase is **one**. Exactly
one product in step 5 grew, and one factor in this product
grew from one to two. In one callback take the corresponding
first head x and the gap in its core where that extra copy
was made. Keep only this repeat on G. The resulting word
is a subword of the original answer with both required
X's (all three for the target) and the same first visits.
Thus it still satisfies the G conditions. The repeat on
the chosen path affects only one contributing X factor
over all the invocations. On that visit the repeated
prefix contains exactly one X. Repeating it at the gap
duplicates this X.

If adding this repeat at the same gap on F also works,
a common direct term suffices. Otherwise we have a
**conflict**. We next describe how to test a conflict
without assuming the two callback bodies can be changed
independently.

## 3. Where a repeat is safe

Number the heads on the core path from x to the gap, in
order, as

```text
x = h₀, h₁, ..., hₘ    |    remainder.
```

Cut j is immediately after hⱼ on the indicated arm.
Cut m is the gap. These are proper continuations, so all
these heads have positive arity. For each i write fᵢ for
the unary function obtained from hᵢ by leaving the selected
arm as its hole and keeping all other arms of the core.
The piece before the remainder is `f₀ f₁ ... fₘ`.

Work in the evaluation of the **core** on either side.
Count a visit in the output with each of its uses, by
expanding the finite written calculation of section 2.
Ignore computations that supply no part of the output.
At every contributing invocation reaching cut j, each
hᵢ with i ≤ j emitted a prefix and selected its indicated
arm. Empty prefixes are allowed. Literal heads emit
themselves. A projected slot emits its whole computed
prefix. Test the following for every such invocation.
A head is **live at j** on the given side if repeating its
prefix there would add a forbidden occurrence.

* On F for a chain, this means the prefix contains X or A,
  or contains some Tₗ whose successor has **not yet**
  appeared anywhere in the output up to that cut.
* On F for loose it means the prefix contains X or A.
  On F for strict or the target every letter counts.
* On G count X and T₁ for a chain, X and B for loose,
  X and Y for strict, and X for the target. The one
  chosen extra x at cut m is handled separately.

Liveness is a finite test, for example by retaining
prefix boundaries and expanding the used copies in the
calculation. For fixed i it can only be lost as j
increases. Fewer visits pass a longer segment and more
first occurrences may have been seen. Say **active**
for live at cut m. For interposed heads, meaning i > 0,
the following rules apply.

**Forced waits.** If hᵢ is live at j on F, its actual F
callback cannot have repeated it after its first visit
and through cut j, including repeats just before the
next fresh head. The offending invocation would receive
the same forbidden extra letter. No earlier extra copies
can bring a missing first occurrence forward, since each
copies a prefix already seen. On G the same statement
holds for an interposed head, even if it carries X.
Otherwise the contribution would raise a second factor
or product, or would repeat a letter required just once.
In a conflict x itself is active on F. It occurs once
on the actual F path up to the gap and twice on the G
path. The second x in G follows all first visits on
this segment.

**Extraction.** Read the original argument body of y
before supplying globals. Set its path variables up to
the gap to the selected projections, prefixing chosen
ones with fresh letters or blocks. This includes old
literal letters, of arity one. Set all other variables
to constants returning a. This reads both actual paths
up to and including repeats in the gap. The next new
variable stops the computation, or a already ends it.
In particular, mark x with X. Mark one interposed head
active on both sides with Y if there is one. The result
is the strict operation. It has fewer written global
occurrences than the original solution. The replacements
add no globals, keep at most one argument and avoid
capture. Replacing a letter by a fixed word does not
copy the ground argument. These observations also apply
to all smaller terms extracted below.

**Insertion.** Partition the piece into consecutive
blocks and substitute the corresponding unary functions
for letters in a known operation. Give the remainder
to its seed. The first pass through the blocks is in
their original order. On a call that leaves the path,
a function at the exit ignores its hole, so subsequent
blocks are not read. Before that exit or on a complete
pass, a repeated block is harmless if all its heads are
no longer live when it repeats. In particular this test
must be made at the earliest cut where a repetition
can occur, even on calls that leave later.

Here is a justification under re-entry. In a surviving
invocation the first copy of each repeated block must
have passed through. Its selected slots still project as
before. Their prefixes may themselves have acquired
repeats in deeper written calls. Induct from those deeper
calls. Every such prefix has the same support of letters,
in the same first-appearance order, and the same final
leaf choice. An extra copy therefore contains only letters
already present in the old block. If the block is safe
at its repeat cut, these letters are all allowed there.
For F any required earlier first appearances have already
happened on the retained first pass. Extra copies have
no effect on where first appearances occur relative to
the retained pieces. On G one exception is the intended
additional x at cut m. Among all the uses in the core it
adds one X in exactly one place. Its X-bearing prefix
cannot already contain another use of the chosen change
adding X. That would have given two contributing factors
in the old product. No other safe copy can contain X
at all. Thus the added X stays at the required position
relative to first appearances. This proves the insertion
rule, including copies inside copied arguments.

### Two useful cases at any arity

The weak operation is decidable by
[the weak test](three.md#4-the-two-guard-questions).
In brief, for a smallest witness count global occurrences.
If needed after contraction, one extra x supplies the
second X in `XYX`. In a conflict the intervening Y comes
from an interposed head active on G. The repeated prefix
has no Y since there is only one Y. Extract x and this
head to get a smaller weak witness, a contradiction.
It suffices to try cores and one direct repeat.

If no interposed head is active on G, doubling the whole
piece on G and using it once on F works. A doubling
operation `X,XX` is available in the target case from
its core. In the other conflicts below there will be
a G-active interposed head. Whenever there is one,
marking it and x gives a weak operation. If every
F-active interposed head precedes every G-active one,
split just before the first G-active head. Apply weak
to the prefix starting at x and the remaining suffix.
On G the prefix reappears after the gap, giving just
the intended cost. On F any extra suffix comes after
a full pass and is safe.

### Deciding loose, without an arity bound

If a conflict has an interposed head active on both
sides, the smaller strict operation gives a smaller
loose one by replacing Y by B A. If a G-active head
precedes a distinct F-active head, mark those two
with B and A respectively, and x with X. Forced waits
give a smaller loose operation. Otherwise the preceding
split works. Thus for a loose witness with the fewest
global occurrences we need only try cores, a direct
repeat or insertion of one already computed weak
operation with a split. This is a finite decision.
In this argument and for a chain, B or T₁ must be
emitted between the two copies of X on G. It is
emitted once. It cannot belong to the copied prefix,
so some interposed head is active on G.

## 4. The shape of a conflict for a chain

Fix n. If a head is active on both sides, extract a
smaller strict operation and hence a smaller chain n.
The following reductions handle the other cases.

### A literal x

If x is literal it is X. There is exactly one X in each
core output, and on both sides the invocation at this
node reaches the gap. Every position on the segment is
therefore reached exactly once on either side, counting
uses in the output. Every route to it passes x. Mark
the cuts with different unary tags in the common core.
They each occur once. By section 2 all first appearances
in these tagged words occur in the same order.

On G all guard letters first occur between x and the
gap, because we could insert the second X there. Thus
each guard first appears in the prefix of one interposed
head, the same head on both sides. Extract a smaller
chain n by giving each such head its block of first
appearances, in order. Indeed T₁ is protected on G
and A on F. For Tᵢ on F, either its successor lies in
the same block or the carrying head is live up to the
cut just before the head carrying its successor. In
the latter case that head cannot repeat before the
successor. This proves all the waits. The same argument
gives a smaller strict operation in the strict question,
with just one guard Y.

### A slot x

There are now at most **two** other functional slots
on the path, and possibly many literal letters. The
G-active heads among h₁,...,hₘ form a nonempty consecutive
interval b,...,p. Also, for every i > p the head hᵢ
is already safe on G immediately after itself. We
verify both assertions.

* If T₁ occurs literally on this segment, its occurrence
  consumes the only T₁ in the G core. There is just one
  surviving use of the part of the segment through that
  literal. The X was emitted at x on that use. There
  cannot be any other G-active interposed head, nor any
  G cost after T₁ on a partial pass.
* Otherwise the G-active heads are slots. No literal X
  can occur there since the unique X is already paid at
  x. Any literal other than X or T₁ must come after the
  first X and T₁ in the G core output. No head following
  such a literal can carry either of those unique letters,
  even on a partial pass. Thus all G-active heads precede
  every literal. If there are two, they are consecutive.
  If a slot follows the last active one before the first
  literal, this is the last remaining slot. Any use of
  it taking its indicated arm must pass all the remaining
  literal heads to reach the gap. Inactivity there proves
  safety immediately after the slot.

Here a G charge at x means the prefix on the particular
use chosen in section 2. An interposed head on another
use may also carry the core X, by a nested calculation.
The argument did not exclude this possibility.

Absorb the positions before b, including x, into a unary
block f. When f repeats after the whole segment on G,
it makes exactly the intended change. If there is no
F-active head from b onward, use weak as in section 3.
Otherwise at least one F-active head follows p. The
next section covers precisely this case.

## 5. A finite sequence of cuts or a smaller chain

For b ≤ i ≤ m, let eᵢ be the first cut j ≥ i where
hᵢ is safe on F, or m+1 if it stays live through the
gap. Thus eᵢ = i is possible. Compute

```text
r₀ = p
rₖ₊₁ = max { eᵢ | b ≤ i ≤ rₖ }     while rₖ ≤ m.
```

These integers cannot decrease. Stop at equality or
on reaching m+1.

**Equality.** Suppose the sequence stabilizes at r.
Every head from b through r is safe on F at cut r.
We have r < m since an F-active head follows p and
could not be included at equality. Use the loose
operation on three blocks

```text
X  ↦  f
B  ↦  b through r
A  ↦  r+1 through m.
```

On F the middle block may already repeat at cut r,
where we checked it. On G the last block may repeat
and every one of its heads is safe by section 4. The
first block repeats only after the whole segment on G.

**Reaching m+1.** Suppose r₍d+1₎ = m+1 for the first
time. We have d ≥ 1 since none of b,...,p is active
on F. Until m+1 the steps are strictly increasing.
There are indices

```text
b ≤ i₁ ≤ p,   i₁ < i₂ < ... < i_d < w ≤ m
iⱼ₊₁ ≤ e_(iⱼ),   w ≤ e_(i_d),   e_w = m+1.
```

Indeed an edge from i can reach any strictly later
index up to eᵢ. Starting at all indices b through p,
the set reached in at most k edges is the entire
interval through rₖ, capped at m. This follows by
induction from the maximum. The first F-active head
reachable by these edges needs d edges.

Extract from the original callback by placing X at x,
Tⱼ at h with index iⱼ, and A at the head indexed by
w. This gives **chain d** with fewer global occurrences.
On F each marked T head is live through the cut just
before its successor, and the last marked A is active.
On G the first marked T head is active and X repeats
after all marked heads. These are exactly the conditions
from section 1.

Conversely **any** witness of chain d, possibly from
another global, allows the required insertion. Use the
following contiguous nonempty blocks.

```text
X   ↦  f
T₁  ↦  b through r₀
Tⱼ  ↦  r_(j−2)+1 through r_(j−1)     for 2 ≤ j ≤ d
A   ↦  r_(d−1)+1 through m.
```

For j < d every position of block Tⱼ becomes safe on
F by cut rⱼ, the end of block Tⱼ₊₁. For T_d every
position is safe by cut r_d ≤ m, so certainly by the
end of A. Each repeat waits at least this long.
This also covers d = 1. On G every position after p
can safely repeat immediately after itself. T₁ does
not repeat and the second f follows the first A.
Section 3 therefore proves the insertion, including
all exits before the final cut.

It is important that the same number d works in the
two directions. A chain whose length is **larger** than
d can permit unwanted early repeats in this insertion.

## 6. Why finitely many chain lengths suffice

Call the following the **initial candidates** for a chain.
Try cores, one direct repeat and the insertions using
weak and loose above, whenever the respective operations
exist. For any fixed n this is a finite search. One
computed witness per operation suffices. Always test
the actual resulting term by normalization.

**Lemma.** If any chain is possible, at least one is
possible by an initial candidate with a bounded number
of T letters. The bound depends only on the input types.

First choose a witness with the fewest written global
occurrences **over all lengths n ≥ 1**. This is valid
without knowing n. None of the smaller extractions is
possible. In particular the last case of section 5
would yield a smaller witness even if d were larger
than n. So an initial candidate works at some length.

Here is an explicit bound on a length of an initial
success. For each D let u be its number of functional
slots and R the maximum of one and the slot arities.
Put

```text
N(D) = 1 + R + ... + Rᵘ
L = 2 (6 + max_y sum_{D in the arguments of y} N(D)).
```

Use zero for an empty maximum. In a callback core,
ignore literal unary letters. Its remaining tree has
at most N(D) nodes including its leaves. Along any
path there are at most u branching or unary functional
slot nodes, followed by a ground slot or a. Thus
before splitting the core, the literal letters occur
in at most N(D) consecutive runs, one before each
remaining node.

Regard the initial candidate as a template. An
operation takes the disjoint pieces of **one** path
as unary functions and the remaining subtree as its
seed. Keep one copy of each such piece as an argument
of the operation. The operation can then use the
argument repeatedly. A direct repeat is also of this
form, with the uniform word `U V U` on both sides,
U for the first head and V for the rest of the
segment. This produces the same effect since a
repeated head can only take its previously selected
arm. The start of the segment, at most two internal
cuts and its end can split runs. The allowance of six
extra runs is sufficient. No T letter is hard-coded
in these operations. They use only their function
arguments, seed and globals.

Tag every literal **site** of the template by a
different unary name in place of its letter. These
are sites of the pieces before duplication. By
section 2 the order of first surviving sites is the
same on the two sides. For each required letter keep
just the first site that supplies it and set all its
other sites to identity. This retains every first
appearance in order. X and A have single sites since
they occur once on F, and both occurrences of X on G
come from that site. Indeed a second surviving site
on G would also survive on F. The same argument
protects T₁. Deleting repeats cannot break any wait.
For an initial direct repeat the shared U argument
above is essential to this accounting.

Now each nonempty retained run is a fixed block
emitted intact whenever used. There is no application
of a variable slot between its letters. Its first
surviving copy introduces all its letters together
because their sites are unique. Its T letters are
therefore consecutive in the order of first visits.
Keep only the first and last T of each run, if present,
and renumber. For a newly adjacent pair in a run the
second occurs in its first complete copy before any
repeat of the first. Across runs the old adjacency
at each boundary is retained, including the wait for
A. All conditions on G persist. T₁ remains, and the
new length is at most L. This operation deletes only
literal heads. The resulting core and split are still
initial candidates, allowing a piece made empty by
deletion to be identity. If the selected x is literal
it is X and is retained. This proves the lemma.

### The finite computation

1. Test the initial candidates at lengths 1 through
   L. Include identity pieces in these tests. If
   none works there is no successful chain.
2. Otherwise store the successful witnesses. Extend
   any shorter chain to every longer one through L
   by the substitution in section 1. Thus chain L
   is available.
3. To add an unmarked length n ≤ L, also try inserting
   any known chain d as in section 5 into any core for
   n. Enumerate consecutive partitions with nonempty
   T and A blocks. Only d less than the segment length
   is needed. For d > L expand chain L. Check the
   results on both inputs. Iterate, adding witnesses
   and closing upward through L, until nothing changes.

All searches are finite and there are at most L additions
of new lengths. A success comes with a checked term.
For completeness, if any achievable length through L
is absent at closure choose an absent witness with
the fewest global occurrences over the missing lengths.
Any smaller witness extracted for the same length is
impossible. An extracted chain d in section 5 either
has length above L, is already stored, or contradicts
this minimality. In the first two cases the required
insertion was tried. All other possible successes
already occur among the initial candidates. This
contradiction proves completeness. Lengths beyond L
were settled by the lemma and upward closure.

The use of a minimum over all lengths at the first
step is different from using a minimum over the
remaining missing lengths at the end. A recursion
merely seeking chain d from chain n has no reason
to decrease the length.

## 7. Returning to strict and the fixed outputs

For strict consider a solution with the fewest
globals. The literal case for x was handled in
section 4. For slot x an interposed literal can
only be Y. It then contributes on both sides
through the gap and gives a smaller strict operation.
In the target case the one extra X calculation
starts from core counts 1 and 2. If x is a slot,
there cannot be an interposed literal. The F visit
through the gap is already using the only X at x.

Thus in both remaining conflicts there are at most
two interposed heads. If one is active on both
sides we have strict by extraction, impossible by
minimality for strict, and usable for the target
once strict has been decided. If all F-active heads
precede all G-active heads, section 3 applies.
The sole remaining pattern has two heads, the first
active only on G and the second active only on F.

* If the first is already safe on F immediately
  after itself, use loose on x and these two heads.
  All repeats of the second head on G are safe
  since it ends the segment.
* Otherwise extraction gives chain one. On F the
  first head has to wait until the second, and the
  second cannot repeat. On G the first cannot repeat
  and x repeats only after both. Use the computed
  chain-one witness on these three heads. It gives
  exactly the needed waits.

This decides strict by the finite alternatives just
given, then handles the slot case for the target.
For completeness recall its other cases from
[the pair proof](three.md#5-deciding-the-pair).
Minimize global occurrences among target witnesses.

* Core count three on G is a direct success.
* With count one the unique unit is multiplied by
  three. Only one factor changes, since three is
  prime. At the later of the two repeat positions
  insert two copies of the head. If the F count
  changes, the original callback has one visit on
  F and three on G through that gap. Marking this
  head alone gives a smaller target witness.
  Otherwise the direct insertion works. Any other
  affected G factor would already have changed at
  that later repeat in the actual witness.
* With count two and literal x, if no intervening
  G cost survives through the gap, use doubling.
  Otherwise the G visit with that cost already
  uses one X at the literal and another through
  the intervening head. This exhausts the two
  units. Exactly one such visit reaches the gap
  and the intervening cost is one. Repeat that
  head instead. It contributes nothing on F through
  the gap because the literal uses the sole F unit.

The initial emptiness test, core trials, checked
insertions and finite chain computation thus decide
the stated target. The proof uses three functional
slots in section 4 and here. With more slots,
G-active positions may be separated, and an
intervening slot can matter on G on a partial
pass even if it is inactive at the full gap.
Section 5 did not allow arbitrary such repetitions.

## 8. Arbitrarily long least chains

There is no constant bound on the least successful
length for arbitrary inputs. This is about the
auxiliary tests, not a lower bound for every way
of deciding the original pair.

For k ≥ 1 use the following two pure word functions.
Their arguments are unary steps `x, t₁, ..., tₖ, v`
and a ground seed. Each displayed word is applied
to that seed.

```text
Fₖ   x t₁ (t₂ t₁) (t₃ t₂) ... (tₖ tₖ₋₁) v tₖ
Gₖ   x t₁ (t₂ t₂) (t₃ t₃) ... (tₖ tₖ)   v x v
```

For k = 1 these read `x t₁ v t₁` and `x t₁ v x v`.
They give chain k directly. Their type has order
three. Add an ignored leading argument of type
`(o → o) → o` for order four and an order-five
observer.

**Claim.** No chain j with 1 ≤ j < k is possible,
even using arbitrary repeated nested calls.

First, the two word functions cannot distinguish
empty from nonempty. For identical closed unary
arguments over one letter and a, each step gives a
prefix and either projects or returns a constant.
Both words encounter the steps in the same order
of first appearance. They stop at the same first
constant, or both reach the seed. In particular
the same set of steps is used and the seed is used
on both sides or neither. The empty-word context
test in section 2 now applies. In any open step
body, after supplying globals the two prefixes
therefore have the same support and the same final
leaf choice. A different final leaf could be tested
by assigning just one leaf a marked value, after
erasing the letter prefixes.

Take a smallest chain j witness for this single
global. At its outermost call, count the appearances
of X. All X's must come from one step's prefix
or from the seed. There is only one X on F, and
presence in each prefix or the seed agrees across
the two sides. If both G copies are already in
one use of that prefix or seed, then **all** guards
are first seen there, between those copies. Their
presence also agrees on F. Outside that piece an
earlier use cannot emit any guard, since any
nonempty prefix before X on G is forbidden.
Retaining just the indicated step body with its
ground argument set to a, or just the seed, gives
a smaller witness. The F waits still hold since
all first visits are retained.

Thus one step is used once on F and twice on G,
and emits one X per use. To separate the copies,
all the guards must first appear between them.
A step repeated consecutively on G cannot do this.
For v the intervening x has already appeared, so
cannot supply a new guard. The duplicated step must
therefore be x. In particular no step can be a
constant, since all first visits to steps occur
before the second x on G. The seed is reached
too late to supply a first guard. No guard can
come from the duplicated x itself unless it also
occurs between the copies and is allowed to repeat.

More precisely T₁ occurs once on G, so it must
come from t₁. A occurs once on F, so it can come
only from v or x among the steps. It cannot come
from x since A must follow T₁ at its first
appearance. No intervening T letter can come
from x either since its first visit would precede
T₁. Thus the first A comes from v.

In F the second t₁ occurs before v if k > 1.
T₂ must already have appeared by that repeat of
T₁, unless T₁ is the last guard, in which case
A would already be needed. In general the first
Tᵢ for i ≤ j must come from some tₕ with h ≤ i.
Induct from T₁. Before the second use of such
tₕ only steps up through tₕ₊₁ have appeared after
x, since h ≤ j < k. This forces the first
Tᵢ₊₁ by then if i < j. At i = j the second
occurrence instead requires A before v. This is
impossible. It proves the claim.

For example `x t u t v u` and `x t u u v x v`
give chain two but cannot give chain one. Replacing
the first word by `x t t v` and the second by
`x t v x v`, with just steps x,t,v, gives loose
but no chain of any length. In the latter case
T₁ must again come from t. Its immediate repeat
forces every subsequent T letter to come from
the same step before the second t, leaving the
last T repeated before v. These examples explain
why just checking loose, or guessing that chain
one follows from some chain, would be insufficient.

## 9. Evidence and limits

Run from the repository root.

```sh
python3 -B experiments/closed_children_overnight/j_five/chains.py
```

**PASS with Python 3.9.6.** The [bounded checks](chains.py)
compare the successive cuts to direct shortest-path tests
on 95,560 small arrays with a consecutive G block. Of
these, 76,960 have a finite distance to an F-active head.
The code places a sample operation at the computed cuts
and checks its expanded words at every prefix. It also
checks 54 typed chain witnesses and extensions, 1,004
proper nonempty subsequences in the family, 84 examples
of compressing runs and 270 typed substitutions with
three functional slots including early exits.

These are tests of specific steps, not an implementation
of the full decision algorithm. The negative family
result uses the argument for arbitrary witnesses above.
The proof builds on the local [contraction and product
arguments](three.md) and
[comparison on common arguments](unbounded.md).
No Lean run, full replay or independent review is claimed.

A useful next check at larger arities is to handle
**both** sides waiting on early exits. If two positions
active on G have a slot between them, a repeat of that
slot may be expensive on F before it is safe to finish
the first block. Conversely an F block may need to wait
on G. The one sequence of maxima in section 5 uses
exactly the property proved in section 4.
