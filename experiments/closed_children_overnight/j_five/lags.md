# A comparison of cuts fails on three inside inputs

**Draft ordinary obstruction at order five.** A tempting stopping
rule is to compare a large cut with an earlier one. If every solution
of the large cut can be used at the smaller one by substituting for
its locals, it may be possible to stop following the branch.

There is **no well-quasi-order** on all reachable lists justifying
this comparison by the single substitution of section 1. Here this
means an infinite family with no comparison between different
members in either direction. The lists are reachable from **one**
fixed start, with one before test and three other inside tuples,
even with inclusion-minimal individual moves. They are on different
branches. The result does not rule out a comparison just along
one branch. Indeed a short solution of the start is available.

The obstruction uses a delayed occurrence of a shared variable.
Two positions with a delay of two force the ends of an interval
to match. Unit delays in between then force adjacency, even though
each variable can be replaced by an entire word, or deleted.
Compare [the bound on one fixed body](triangle.md) and
[the two-traversal example](traversal.md#5-a-real-obstruction-with-two-different-traversals).
Here one can decide each individual word comparison by a least
finite closure, given in section 4.

## 1. The lists and the comparison

Use the [two-level conventions](rows.md#1-terms-and-levels).
The one atom o has order 1 and arrows have order
`max(1 + domain order, range order)`. Set
`S = o → o`, `P = o → o → o`, `L,R` its projections,
`K z = λu.z`, `D = K (K b)`, `Z = K b` and `I z = z`.
Here b is the spare. Use αβη equality and simultaneous
capture-free substitution.

Each list has unary local variables and some optional binary
locals. Its before request q gives them all I and L respectively,
with goal `g I`. Inside use three fixed tuples A,B,C of the
globals. The goal is p. The solver has no direct access to
the private names g,p. These are the global parameters.

```text
y : (P → P → o → o) → o        order 4
r : S → (S → o) → o            order 4
u : (P → S → o) → o            order 4
```

On all four tuples `r z k = k z`. Use the following other supplies.

| Tuple | y applied to c | u applied to c |
|---|---|---|
| q | `g (λw. c L L w)` | `c L I` |
| A | `c L L b` | `c L (λw. c D (K w))` |
| B | `c L R b` | same as A |
| C | `c R L b` | same as A |

A track is a word W of distinct unary local names. For every
letter in W make an inside row of that tuple, giving the
earlier letters I, that letter constant p and every other
unary letter Z. These are the **exact rows**. Allow additional
rows of the same kinds with some of the Z changed to I.
Binary locals can get L or D inside. Each inside row has just
one source.

Consider a source list with words W and a proposed replacement
list with words V. By a comparison we mean that the body of
**any** solution on V, with one fixed implementation substituted
for each local of V, solves W. Leave the globals in place.
The implementations can use all the globals, old locals
of W and the spare. Require each to give its prescribed projection
on q. This includes certificates associating every old inside
row to a dominated new one as in [the one-before proof](one.md).
We also treat the weaker requirement of success on a particular
written solution below.

**A necessary word condition.** For each letter of V, choose
a word over the letters of W, possibly empty, shared on all
tracks. Read along each V track, printing those words.
After retaining first occurrences, the corresponding W
must be a prefix of what was printed. Extra letters after
the required prefix are harmless.

To see necessity, use this particular solution on V.

```text
y (λf k z. f (k (V_A z) (V_B z)) (V_C z))
```

Here a word acts by composition with the first letter outermost.
The binary locals need not be used. At q every word transmits
z and on the three inside tuples y chooses the indicated
track, which hits on all its rows. One may even give every
unary local a **single written occurrence**. Before y bind
one alias per letter d by `r (λw. d w) (λv. rest)` and
use v in its places. Inline r to recover the expression.
In particular different replacements chosen at individual
written occurrences of d in this variant still have to
work on all its tracks.

In each substituted implementation on W, improve the inside
binary locals to L and u to `λc.c L I`. These changes preserve
success. For u, after grounding an inside c the operation
`λw.c D (K w)` is Z, I or constant p. In the last case
`c D Z` hits, which implies `c L I` hits. In the other two
cases monotonicity suffices. This proves the improvement on
denotable arguments. The other global operations are as stated.

Now supply r,u and the binary locals, and normalize each
unary implementation on a fresh ground input with y and
the old unary names free. The result is a word on those
names ending in b, that input, or a y head. The projection
condition on q forces the input. Indeed the y head gives g
there and all unary names are identity. Thus the same word
is used on every improved inside row. On each exact row
of W, an earlier forbidden letter would give b, and the
required hit letter has to occur. These are precisely the
claimed prefix requirements.

For lists with just the exact unary rows and no binary locals,
the condition is also sufficient. Implement by the words.
For the row of a desired old letter, take its first printed
occurrence and the V letter printing it. The earlier V
letters all give identity and this one gives constant p.
Thus the V row for that letter is dominated. The projections
on q are automatic. Additional rows or columns do not enter
the necessity argument.

## 2. The family

For N ≥ 5 there are `3N+1` unary names. Use these three words.

```text
A    x₁ a₁ x₂ a₂ ... x_N a_N h
B    x₁ b₁ x₂ b₂ ... x_N b_N h
C    a₁ b₁ a₂ b₂ ... a_N b_N h       with x letters inserted
```

The bᵢ here are letters, distinct from the spare b.
Place xᵢ on C immediately after the pair with index
`i + δᵢ`, before h, and break ties by increasing i.
Let δ₁ and δ_{N−2} be 2, let δ_N be 0, and set the
other delays to 1. The x letters are in increasing order
on each track. For instance C at N = 5 is

```text
a₁ b₁ a₂ b₂ a₃ b₃ x₁ x₂ a₄ b₄ a₅ b₅ x₃ x₄ x₅ h.
```

**Proposition.** Words at size M can print the required
prefixes at size N only if M = N.

Write Xⱼ,Aⱼ,Bⱼ,H for the letters at M, with delays Δⱼ.
Use xᵢ,aᵢ,bᵢ,h for what must be printed. A round j at M
uses Xⱼ then Aⱼ on the first track and Xⱼ then Bⱼ on
the second.

**First shared occurrence.** The first xᵢ on tracks A and B
must be printed at the same occurrence within the word for
some Xⱼ. Indeed take its earliest printing on either of
the two tracks, by round, with Xⱼ first and Aⱼ before Bⱼ
to break ties. Until then both tracks are unfinished and
neither can have printed aᵢ or bᵢ. Each needs xᵢ before
its own one, and the other letter is forbidden.

If this first printing is in Aⱼ, track C sees it there too.
But C requires aᵢ before xᵢ. Every earlier C position is
from a previous round, or in the earlier part of this same
Aⱼ word. None can have printed aᵢ. The case of Bⱼ is
the same, including the earlier Aⱼ on C. In either case
an earlier xᵢ on C would itself already have required aᵢ.
The common final H cannot be the first place either. Both
tracks would still need xᵢ and then different letters aᵢ
and bᵢ, each forbidden to the other until it finishes.
The repetitions allowed before a new letter cannot supply
this difference from a common remaining word.

Denote the resulting index j by rᵢ. The preceding argument
and the differing next letters also give

```text
r₁ < r₂ < ... < r_N.
```

Indeed between the first xᵢ and the first xᵢ₊₁, track A
needs aᵢ and B needs bᵢ. They cannot be supplied within
one shared X word.

**Delay inequality.** Put k = i + δᵢ. Then

```text
r_k ≤ rᵢ + Δ_{rᵢ}.
```

On C the word at X_{rᵢ} prints xᵢ, so some earlier
printing on C, possibly within that word, must have
supplied a_k. Every such printing comes from a round
at most `rᵢ + Δ_{rᵢ}` by the insertion rule. If r_k
were greater, neither A nor B would have seen x_k
in any of those rounds. Thus neither could yet print
a_k. This contradicts its appearance on C.

For i = 1 and N−2 the left side requires an increase of
at least two. Only two indices on the M side have delay
two, so necessarily

```text
r₁ = 1             r_{N−2} = M−2.
```

The inequality at 1 gives r₂ = 2 and r₃ = 3. From there
until N−2 every intervening increase has to be one.
Thus r_{N−2} = N−2 and M = N. Identity gives the converse.

## 3. Reachability, even after dropping redundant tests per move

Use [the single-source rules](tokens.md). Start at the
restrictions of the three words to h and the first two
rounds. They are independent of N. For C the restriction is

```text
a₁ b₁ a₂ b₂ x₁ x₂ h.
```

Take just the exact rows, the indicated q and no binary locals.
These seven unary parameters can be treated as old locals
at the start. Equivalently supply them as leading first-order
parameters. On each inside request the source is its one
hit parameter and erasing it sends that parameter to Z.
The globals of section 1 are the other leading parameters.
This is a fixed list at unknown order five, with 18 rows
including q. As usual the [product](../../../research/fixed_target/child.md)
can package it at J of order four.

Introduce the remaining letters in round order xᵢ,aᵢ,bᵢ.
At each step call u. Its only child introduces one binary
f and one unary v. Use v for the new letter. Restrict the
target tracks to the letters so far. Write a row's **index**
for its hit letter. Use the following moves.

* Before continue with L,I.
* Inside, if the new letter does not occur on the track,
  or occurs after the index, continue with L,Z.
* If the new letter precedes the index, continue with L,I
  and send one fresh return at D,constant p. This erases
  the old hit.

All these individual moves are inclusion-minimal sufficient
moves. For L,Z use monotonicity in the second argument.
For the two-test move the fresh test guarantees
`λw.c D (K w)` is identity or constant p, so L,I suffices
with it. The call on `c f v = f (v p) b` fails despite
passing L,I. The call on `c f v = v b` fails despite
passing the fresh test. No empty move suffices.
For q the single continuation is the given application.
The only fresh test sent uses the one new source required
by the single-source rule. Minimality here concerns deletion
within a move. A different move or a different head may
of course lead to a shorter derivation.

Induct on the insertions. Old indices keep all of their
earlier track letters identity, and an exact row for each
index stays exact on unary columns. A fresh return before
an index has identities on all letters preceding the
insertion, and can have extra identities after it. At
the first old index after the insertion, start with its
exact row. Erasing that index gives exactly the new
prefix, with v a hit. Such an old index exists because
h stays last. The binary entries are D or L. Thus every
cut reached has all the exact rows of its restricted
words and at most the additional rows allowed in section 1.
The body there solves each cut and each choice extends to
a finite successful derivation by the move rule.

None of the large lists has a [mandatory splitting opportunity
of the earlier kind](one.md#2-permitted-splits-and-the-erased-tuple).
Every unary column has a miss on some exact row. Even x₁
misses on the first C row. Every new binary has a D on a
fresh return, surviving by continuation. For a global query
improve u as in section 1. On the erased q, y then always
returns b. A query selecting a hole there must have that
hole at the head after inlining r and the improved u.
It therefore selects that same hole on all three tracks.
Improving u cannot change a previously selected hole at
these dark tuples.

There is a simple reason **not** to infer an infinite
bad branch. The different choices of final size affect
where delayed letters are inserted. On any one path here
one can actually delete a step by giving its fresh locals
L and I. All before and inside continuations used in that
step are covered, and every parent had a continuation.
The fresh tests can then be ignored. This directly gives
a solution of the parent from any solution of that child.
The antichain only rules out a global well-quasi-order
based on the single-substitution comparison.

## 4. Deciding the word comparison

For arbitrary finite tracks of distinct letters within
each track, the prefix condition of section 1 has a finite
test by eliminating impossible outputs. A pair (d,x) means
that the output for new letter d may include old letter x.
Start by allowing **all pairs**. For each d find its possible
outputs as follows, using the previous allowed pairs throughout
one round.

1. Start its word empty. For every track containing d, credit
   all letters allowed at **strictly earlier** positions of
   that track.
2. Append any previously allowed x at d not yet in its word
   if the following holds on each such track. Every old letter
   preceding x there, or the whole old word if x is absent,
   must be credited or already in this word for d.
3. Repeat step 2 until stuck. Retain exactly those pairs at d
   whose x is in this word.

Iterate the rounds to stability. It suffices to check that
every required letter occurs somewhere on its own track.

**Necessity.** In a successful assignment omit repetitions
within each output. All its pairs survive the eliminations.
Induct on rounds. At d each output in the successful assignment
meets the test given the earlier outputs in that same word
and the credits. Indeed at the occurrence considered, even
a repetition on the full track must already have all its
predecessors. If a letter is absent on the required track,
the whole track must precede it. Enabling persists as more
letters are used, so the greedy word cannot omit the first
letter it would miss from that assignment.

**Sufficiency.** At stability use the actual words chosen in
the final round. On each track all credits really occur
strictly earlier, regardless of their order on other tracks.
Every printed letter has all its prerequisites before it.
Thus first occurrences extend the required prefix in order,
and the final coverage test guarantees completion.

Starting with no credits and growing the allowed pairs is
unsound as a **rejection** test. For old tracks xy,yx and
new tracks de,ed, the assignment d ↦ x and e ↦ y works.
An empty start allows no first addition. The two tracks
justify credits in opposite directions. The decreasing
iteration above needs no global order of all output pairs.

## 5. Checks and open point

Run from the root with Python 3.9.6 and no packages.

```sh
python3 -B experiments/closed_children_overnight/j_five/lags.py
```

[The check](lags.py) compares the decreasing closure against
direct substitution on 16,250 pairs of two- or three-track
systems over two letters, including empty tracks. It tests
all 25 ordered pairs M,N from 5 to 9. Only equality succeeds.
It checks the two inside moves, their strict deletions and
the improvement of u on all 24 inside callback tables at
`P → S → o`.

It also builds the actual lists from the same start.
The five sizes have 54,65,76,87,98 inside rows respectively
after identification, keeping the extra rows. At sizes
5,7,9 the solution with aliases passes all positive tests.
There are 240 typed checks including nine negative changes
in total, and nine further products. The typed checks use
a long normalizer and the finite evaluator. These bounded
calculations do not replace the proof or check arbitrary
implementations. No independent review or Lean verification
is claimed.

The open question is whether one can recognize enough
earlier cuts **on a common path**. Section 3 explains why
the obstruction to a well-quasi-order on the full reachable
set does not immediately apply there.
