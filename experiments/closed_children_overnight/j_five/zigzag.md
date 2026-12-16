# Two long readings and one short prefix

**Ordinary obstruction to a stopping rule at J.** Even if
no **three** inside inputs can be separated pairwise by
ground queries, the comparison by substitution in
[the word argument](lags.md) need not be a well-quasi-order.
It can fail on a sequence with just **two** long words
and a one-letter prefix of one of them. The cuts are
reachable from one fixed list of eight requests. There is
one before request, and the arguments and bodies use one
atom.

There is a quantitative version. For the fixed bodies
below, compressing by replacing unary variables by words
needs exactly **n+3 inside rows** at size n, n ≥ 2. We
allow a fresh common implementation for the ground endpoint
even in this count. A different body can use three rows.
These are results about a proposed compression, **not**
lower bounds for solving the original instance. They do not
show an infinite bad branch.

### Why two long words matter

At a cut with one before request, the
[unary conversion](one.md#3-replace-old-locals-by-unary-tests)
makes the old locals unary letters, identity before, with
a separate ground h. On each inside input, after supplying
the globals but leaving these names free, a ground body
becomes a word of unary letters ending in b, p or h. Take
first occurrences. With the usual h=p on inside rows,
mark an ending at p or h by a final symbol ✓. Leave a
b ending unmarked. A prefix order on these strings includes
the final symbol.

Two incomparable strings give a separating ground query on
their inputs. Indeed, replace all common initial letters
by identities, and the two differing next letters by constants
at different ground holes. A final ✓ instead of a letter
can promise either hole via p, or via h set to the desired
hole. Give all other letters identity. This uses the
[binary promises](cuts.md#1-a-fixed-finite-family-of-global-tests),
where a pin p counts for either choice. Thus if no triple
is pairwise separable, all strings are prefixes of at most
two maximal strings.

For two inside inputs there is a
[three-row compression](one.md#4-three-inside-rows-suffice).
It is tempting to count just the maximal strings instead of
the inputs. In this note the extra input ends at b, so its
one required letter cannot be postponed. That single
constraint changes the result.

## 1. Inputs and bodies

Use the [two-level conventions](rows.md#1-terms-and-levels)
for `J = λg.g I`. Use long forms and αβη equality, with
capture-free substitution. The order of o is one, that of
an arrow the maximum of one plus the domain order and the
range order. Put

```text
S = o → o                P = o → o → o
C = P → S → P → o → o
y : C → o
r : S → (S → o) → o
u : (P → S → o) → o .
```

All three globals have order four. Abstracting them and the
locals in a ground body gives an unknown of order five.
I,L,R are the identity and the two binary projections, K
forms a unary constant, `Z = K b`, `D = K Z`. Write H for
`K p` inside. Use b for a ground spare, g for the before
name and p for the inside pin. The body does not have g
or p available.

Always use `r v k = k v`. Take these four assignments.

| Input | y applied to c | u applied to e |
|---|---|---|
| q, before | `g (λx.c L I L (c R I L x))` | `e L I` |
| A, inside | `c L I R b` | `e L (λx.e D (K x))` |
| B, inside | `c R I R b` | same as A |
| F, inside | `c L Z D b` | same as A |

The erased q has y constantly b. On the inside supplies
F ≤ A by the positive order, as Z ≤ I and D ≤ R. All
three assignments are dark, over b alone. A query selecting
one hole on F must select that same hole on A. Give only
that hole p and use monotonicity. Thus F,A cannot be
separated. The first slot of c does separate A from B
and F from B.

Take old unary names aᵢ,bᵢ for `1 ≤ i ≤ n+1`, distinct
from the spare, and one ground h. Use these words on them,
in outside-first order. Do **not** include h as a letter.

```text
Aₙ = a₁ (a₂ b₁) (a₃ b₂) ... (aₙ₊₁ bₙ)
Bₙ = b₁ (b₂ a₁) (b₃ a₂) ... (bₙ₊₁ aₙ)
Fₙ = a₁ .
```

Give all unary locals identity at q, h the miss, and
require `g I`. On each of the three inside inputs include
one row per letter in its word. Give all preceding letters
I, that letter H and all other letters Z. Give h the miss.
In addition, on A and B include an endpoint row with I on
the whole word, Z outside and a hit at h. All inside rows
require p. These are **exact** rows, each with one source.

For reachability we also allow additional rows differing
by changing some Z's to I, leaving the exact rows present.
Optional binary locals have L on q, L or D inside. They
are unused in the displayed bodies.

Use this particular term Mₙ. Write A′ for Aₙ without its
first letter. An expression W(z) applies a word to z.

```text
y (λf v k z. f (a₁ (v (A′(k z h)))) (Bₙ(k z h))) .
```

At q the two calls check Aₙ followed by Bₙ on the fresh
variable. At A,B the words end in h. At F only a₁ is read
on b because v is Z. The term passes every stated row.
If needed, first use an alias for every letter d by writing
`r (λx.d x) (λw.rest)` and using w in all its places.
Doing this outside y makes **one written site** per original
unary name. Inlining r gives exactly the same term.

## 2. Comparing two sizes

Use the cut of size n with the indicated old names and
inputs. Take the displayed body of size m, m ≥ 2. Replace
each of **its** unary names by an arbitrary unary term over
the old context, the three globals and b. A replacement
is common to all uses of a name. Allow the ground endpoint
of the body a new arbitrary ground implementation too.
Keep the globals in place.

**Claim.** Such a substitution makes Mₘ work at size n
if and only if `m ≤ n`. In particular no earlier cut
of the increasing sequence can take a solution of a
later cut by a substitution that works for *every* solution
of that later cut. The displayed body there would fail.
One can also require implementations to respect q's
entries on the unary and binary locals.

### Reduction to printing words

First improve the inside binary locals to L and u to its
q supply. This preserves every required inside hit. For u
the inner unary `λx.e D (K x)` is Z, I or H. In the H
case `e D Z` hits, hence so does `e L I`. The other
cases follow directly by monotonicity.

With these changes r and u are uniform and can be
inlined. Normalize a unary implementation on a fresh
variable z with the old unary names, h and y free.
It has a word on the old names followed by z,h,b or
a y head. On q, every implemented unary is read on the
way to the fresh binder in g. A nonprojection would
give a fixed head b or g instead of that binder. In
particular not even a different call of y may return
that binder, since y itself starts with g. Therefore
**every** implementation is a word ending at z. This
word is shared across the three inside inputs. This
applies even if the original implementation used other
arguments or re-entry.

Read the Aₘ and Bₘ positions in order. At each print
its word of old names, then keep first occurrences.
The results must be **prefixes** of Aₙ and Bₙ. An
outside letter fails the endpoint row. At the first
difference from the required order the row for the
required next letter would see a miss first. Neither
failure could be rescued by changing h. A proper prefix
is permitted, since the new h could supply all remaining
inside hits. Finally at the single F position the word
must **start with a₁**. No other old letter can lead
on that row. The empty word would give b there.

Conversely these requirements suffice. Implement h by
an answer to the old inside rows alone, for instance
the old Mₙ with its original h. This is a substitution
of an old term for a new name. It does not refer to
itself. Before, the endpoint argument is ignored by k.
Inside, a prefix either reaches the old hit or transmits
the implemented endpoint, and F uses a₁.

### A forced sequence of positions

Call a position shared if its name occurs in both long
words. In the **printing** words of size m only position
`2m` of either word is private. Number from one. Set

```text
xᵢ = aᵢ for i odd, bᵢ for i even
Tᵢ = A  for i odd, B  for i even
p₁ = 1,    pᵢ = 2i−2   for i ≥ 2 .
```

Here pᵢ denotes a position, unrelated to the pin p.
In its own track Tᵢ the old xᵢ has position pᵢ.
Suppose m ≥ n. For `1 ≤ i ≤ n+1` let sᵢ be the
position of Tᵢ at size m that first prints the old
xᵢ. We prove these positions exist with `sᵢ ≤ pᵢ`.

F forces `s₁ = 1`. Suppose `i ≤ n` and the claim
holds through i. The position sᵢ is shared, since it
is strictly before `2m`. The same block of output
is printed at its other position tᵢ in Tᵢ₊₁. On that
track xᵢ₊₁ must appear **before** xᵢ. It cannot
first appear earlier *within the same block*. That
would place it before the first xᵢ on Tᵢ, where it
is later or absent. Thus `sᵢ₊₁ < tᵢ`. For i=1 the
other position is 3, giving `s₂ ≤ 2`. In general
a shared position moves forward by at most three
places on changing tracks, by the displayed words.
Hence for i ≥ 2

```text
sᵢ₊₁ ≤ tᵢ−1 ≤ sᵢ+2 ≤ pᵢ+2 = pᵢ₊₁ .
```

But xₙ₊₁ is private in the **required** words.
No shared block can print it. So
`2m = sₙ₊₁ ≤ 2n`. This proves impossibility for m>n.
When m=n, every bound must be tight, by working
back from the last one. The first printing of each
xᵢ in Tᵢ then occurs precisely in the block for xᵢ.

### Constructions and an example

Suppose `m ≤ n`. Of the printing letters retain only
`x₁,...,xₘ₊₁`. Give every other letter the empty word.
For x₁ print a₁. For i ≥ 2 print the prefix of Tᵢ
at size n through position `2i−1`. It ends in
`xᵢ xᵢ₋₁`.

For example at m=n=4 the nonempty replacements are

| Printing letter | Old word |
|---|---|
| a₁ | a₁ |
| b₂ | b₁ b₂ a₁ |
| a₃ | a₁ a₂ b₁ a₃ b₂ |
| b₄ | b₁ b₂ a₁ b₃ a₂ b₄ a₃ |
| a₅ | a₁ a₂ b₁ a₃ b₂ a₄ b₃ a₅ b₄ |

On each track the blocks in their own track order
give increasing prefixes. An xᵢ printed on the
**other** track occurs immediately after xᵢ₊₁ there,
for i ≤ m. Every letter printed by xᵢ has already
appeared in that preceding prefix, so it adds nothing.
Thus after retaining first occurrences the outputs
are the desired prefixes. The F test also holds.
This proves the claim.

## 3. The exact count for a fixed body

Here is the precise compression problem, allowing a
change of alphabet. Start with the displayed Mₙ and
its old cut.

1. Replace each unary letter by any word on any finite
   set of new unary names. Use the same word at all
   its uses. Include a new ground endpoint h′ in place
   of h. Keep the rest of the term unchanged.
2. Keep q with every new unary I and h′ missed. Give
   the new body inside rows on A,B,F with arbitrary
   entries Z,I,H at the new unary names, and arbitrary
   ground entries b,p at h′. The new body must succeed.
3. Give each new name a common implementation over the
   old context as in section 2. Require identity for
   the unaries on q. On each old inside row these
   implemented entries must dominate some new row of
   the same input. Use the inside order `Z ≤ I ≤ H`.
   This is the [usual reconstruction test](one.md#5-the-decision-and-the-bounds).
   It certifies **any** solution of the new tests.

**Minimum.** Exactly n+3 new inside rows are necessary
and sufficient. The number of new variables has no
prescribed bound.

**Lower bound.** Each old endpoint row, one on A
and one on B, needs a new row of its input with no
usable unary hit and reaching h′. Indeed, improve the
extra binary locals and u as above. Every implemented
unary is a word on the old unaries, all of which are
I or Z on that old row. Thus no implemented unary can
dominate H on that row. Its corresponding new test must
reach h′. It must ask for a hit there.

On every new row reaching a unary hit before stopping,
record the **one block** of the size n body in which
its first hit occurs. Replace all unrecorded blocks
by identity. Every new test still works, because only
identities were deleted before its stopping point.
Before, identities still suffice. Substitute the old
implementations now. By domination the old rows all
succeed. This is a substitution of section 2 at m=n
where only recorded blocks can be nonempty. By tightness
at least n+1 different blocks must have been recorded.
Together with the two endpoint tests this gives n+3.
The argument counts blocks even if a new variable is used
in several of them.

**Upper bound.** Use just one new unary per retained
block in the construction at m=n. Implement it by the
displayed prefix for that block. Delete all the other
blocks, and implement h′ by a common inside answer.
Use these tests, all unspecified entries missed.

* On F require a hit at the a₁ block.
* For every i from 2 through n+1 use Tᵢ with a hit
  at the xᵢ block and identity at all retained blocks
  earlier on that track.
* On each of A and B put identity on the retained
  blocks in its word and require a hit at h′.

The new body passes by inspection. To check domination,
consider a row of either long track. Take the first
**own-track** block from i ≥ 2 whose prefix reaches
the old hit. It exists if that hit occurs in the total
printed prefix. This includes a hit at the very first
a₁ on A, since block x₃ is present for n ≥ 2.
The selected prefix gives a hit and all earlier blocks
give identities or hits. If there is no such block,
all blocks on the track pass and h′ hits. The same
argument covers the extra rows since replacing Z by I
can only help. The F hit is immediate. This proves
the count.

**Changing the body.** For the very same cuts one
unary d and h′ suffice with three inside tests.

```text
y (λf v k z. f (d (v (k z h′))) (k z h′)) .
```

Use `d=I` on q. Require `d=I` and a hit at h′ on A,
just a hit at h′ on B, and just a hit at d on F.
Implement d by a₁ and h′ by a common old inside
answer. On A the first old letter never misses.
The implementation works on all rows. Thus the
unbounded count above concerns preserving the fixed
body up to the stated edits.

## 4. Reachable from eight requests

Use the [insertion moves](lags.md#3-reachability-even-after-dropping-redundant-tests-per-move)
at u in the [single-source rules](tokens.md). Start with
the two words restricted to `a₁,b₁`, hence `a₁ b₁`
and `b₁ a₁`, and the one-letter F. These give three
rows each on A,B including the endpoints, one on F,
and the before request. The initial locals may be
leading first-order and ground parameters. The
[J product](../../../research/fixed_target/child.md#many-tests-one-equation)
combines the list into one pure equation if desired.

Fix the desired final size n. Introduce the remaining
unary letters in increasing index order, a before b.
Each step creates a binary and a unary in the argument
of u. Maintain the restricted target orders, counting
the endpoint as a final index on A and B.

* On q continue with L,I.
* On an inside row, when the new letter precedes the
  index of its hit on that track, continue with L,I,
  and also send a return at D,H erasing the old hit.
* Otherwise continue just with L,Z.

These are sufficient inclusion-minimal moves by the
[calculation on the same u](lags.md#3-reachability-even-after-dropping-redundant-tests-per-move).
For clarity the return forces `λx.e D (K x)` to
transmit p. L,I then suffices. Without the return
`e f v = f (v p) b` passes L,I and fails the real
application. Without L,I the argument `e f v = v b`
passes D,H and fails. The single L,Z test suffices
by monotonicity. No empty test suffices.

The old exact rows stay exact at their own indices.
Each new return has all earlier unary letters I.
A return from the exact row just after the insertion
is exact at the new letter. Such a row always exists
when required because of the endpoints. No new letter
needs to be inserted on F. All other returns differ
only by extra identities and the binary entries.
Hence the displayed cuts are reachable, and every
choice extends to a solution by the body construction.

This produces different branches from one start.
In particular a letter that will be private has to
be treated differently on the other track. It does
not give an infinite path of incomparable residuals.
The results are consistent with the
[bound from the erased before input](transmission.md)
on this example. That bound can discard calls before
they create the displayed cuts.

## 5. Checks and remaining question

Run from the repository root on Python 3.9.6 with no packages.

```sh
python3 -B experiments/closed_children_overnight/j_five/zigzag.py
```

[The script](zigzag.py) checks the allowable outputs by a
version of [the decreasing table](lags.md#4-deciding-the-word-comparison).
For each printing letter allow only old letters present on
all tracks using it. A letter can be emitted only after its
earlier letters on every such track have been emitted in
the block or allowed earlier. Iterate to a fixed point.
Every real output survives each round. The script checks
the resulting block words directly for prefix validity.
It obtains exactly `m ≤ n` on 81 pairs of sizes two
through ten, and rejection on 63 single omissions of
required blocks at equal sizes.

The typed checks generate the reached lists and verify
domination for the n+3 and three-row constructions. For
n = 2,3,4,5,6,8 they compare 961 passing rows and 12
failing controls by long normalization and the separate
three-value evaluator. They also normalize 35 small products
at J. At n=8 there are 60 reached inside rows, 11 tests
in the fixed-body edit and three in the changed body.

The general statements are ordinary arguments for review.
There is no Lean verification. The unresolved comparison
is whether one can always change the body, or compare
**along a single necessary path**, to get a computable
bound without the present restrictions on the inputs.
