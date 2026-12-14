# A sharp limit on compressing words by one substitution

**Status on 14 December 2026.** The [change of context in §118](../paper/paper.pdf#page=118)
can compress any one word of unary variables into one function
when the observations have height at most two. At height three
there are words requiring arbitrarily many functions. The same
happens at height two for two opposite readings. These statements
have Lean proofs in the formulations below. All examples have
ordinary terms. **General termination remains open.**

## The allowed change

Take one atom o and write D for `o → o`. The context Γ has n
variables of type D. The word `i j …` sends z to `xᵢ (xⱼ (… z))`.
An encoder E gives terms in Γ for all variables of another
context Δ. A decoder d gives terms in Δ for all variables of Γ.
Substitute the terms of E into those of d, and the resulting tuple
s into the original expression. All occurrences of a given variable
receive the **same** term. Tests supply z after this substitution.

The paper asks whether the new expression preserves all successful
observations of the old one on the inside assignments. A lower
bound needs only specific positive tests. The probes below use
closed terms with rigid symbols `F : D`, `a : o`. All belong to
the inside sets at every comparison budget. The codes for `a`,
`F a` and, when indicated, `F (F a)` occur in the target pool,
at slot zero. Agreement at any such code is equivalent to conversion
to its term by [readback](../formal/FiniteModel.lean). Thus the
paper condition implies the hypotheses of the Lean lower bounds.
The lower bounds even allow arbitrary rigid constants in E and d.

## One word at height two

Use syntactic tree height counting a leaf as one and every application
or lambda as one more than the maximum child height. Take a nonempty
word W. Put its entire composition in one new variable. Decode that
variable at a position j and decode all other letters as identity.
The new reading iterates W as many times as j occurs.

* If some letter occurs once, choose it. This is exact at every type
  of observation.
* If each occurring letter occurs at least H times, choose any one.
  This gives exactly the same successes at all codes of height at
  most H. In particular these cases exhaust all words for H = 2.

Here is the proof of the second claim. Fix a comparison budget of at
least three, any inside unary functions for the letters and an inside
value for z. Suppose a code of height h succeeds on W at z but fails
at another inside endpoint. Along the word there are **fewer than h
occurrences whose functions differ from identity**. For at a
nonidentity function the loss must already occur on its input at a
strictly smaller height, possibly at a different slot. Otherwise pad
the function by one ignored input and use [the three-row
argument](../formal/ForkProjection.lean). It forces the original
function to be identity on the entire carrier. Induct along the
word, taking the same loss through every identity.

If all letters on the word are identities, iteration changes nothing.
Otherwise the count is at least H and each tested success is independent
of the endpoint, in both directions. Apply this to the earlier iterations
of W. The choice of j is uniform over all assignments, atoms, frames
and slots. See [the count](../formal/OrderWordDrop.lean) and
[`one_letter` and `shallow`](../formal/OrderWordPack.lean).
The formal statements describe the decoded functions directly.
The encoder is their ordinary composition.

## Two readings at height two

Read the permutation `1 … n` and also `n … 1`. One ordinary expression
giving both is

```text
λp z. p (x₁ (… (xₙ z))) (xₙ (… (x₁ z)))     p : o → o → o.
```

Test p separately at each projection. Supply z from `a` and `F a`,
each unary variable from identity, F, constant a and constant `F a`.
Require every original success giving `a` or `F a`. Both readings
must use the same encoder and decoder.

1. With all letters identity, the two values of z give different
   answers. Thus every sᵢ must still transmit a change. A
   [logical relation](../formal/OrderWord.lean) implies that sᵢ
   is convertible in Γ to a word Bᵢ acting on its argument. To
   see the form of the relation, interpret ground types as Booleans
   and every constant as ignoring all arguments. Make `a` false
   and `F a` true. Relate two evaluations in that model to a third
   evaluation by normalization. At ground type different Booleans
   require the third run to give a word ending at the fresh ground
   variable. A unary variable extends the word. Rigid constants
   have equal Boolean results. Lift this condition through arrows.
2. In each reading the [concatenated blocks](../formal/OrderWordBlocks.lean)
   must give the exact original permutation. With just one letter F
   and z set to a, the answer `F a` forces one occurrence of that letter.
   To identify the first letter, give it constant `F a` and all
   other letters constant a. Now set the known first letter to
   identity and continue on the tail. This uses positive successes
   only. See [the permutation test](../formal/OrderWordTests.lean).
3. Reversing the order of the blocks already reverses the output.
   Reversing the letters within each block as well gives the same
   result. Match the successive lengths. Each block equals its own
   reverse, hence contains at most one letter since there are no
   repetitions. Total length forces every block to be a singleton.
   Therefore [sᵢ is convertible to xᵢ](../formal/OrderWordForced.lean).

## One reading at height three

Use just the word `1 1 2 2 … n n`. In addition to the tests for
`a` and `F a`, require the original successes giving `F (F a)`
when z is a. The two tests with all letters identity still give
the same block decomposition.

Testing one F at a time requires two copies of each letter.
Since each block is used twice, [each letter occurs once](../formal/OrderWordDouble.lean)
in the list of blocks before doubling them. If two letters share
one block, set the earlier one in the original order to F, the
later one to constant a, and the others to identity. The original
word gives `F (F a)`. The first copy of the shared block already
contains the reset, so [at most one F](../formal/OrderWordReset.lean)
can contribute in the rebuilt word. This is impossible.

Consequently [every old variable is recovered](../formal/OrderWordSingle.lean)
as some sᵢ. We only use surjectivity here.

## Counting function variables

In either case use a different Boolean model. Interpret every
constant by the function ignoring its arguments and returning false.
Assign the original variables independently identity or constant
false. All 2ⁿ assignments must have different images through E,
since the decoder recovers every old variable.

Every ground output of E is false. This follows by [lifting the
predicate of being false](../formal/OrderWordCapacity.lean) through
all types. At a unary arrow between atoms the only allowed maps
are identity and constant false. At each other arrow use the
whole finite table. Let m be any common bound on the number of
bits needed to index the lists used at the arrow types in Δ.
With r function variables in Δ, there are at most 2^(m r)
possible images. Thus

```text
n ≤ m r.
```

Lean proves this for [the two readings](../formal/OrderWordWidth.lean)
and [the single doubled reading](../formal/OrderWordSingle.lean).
For each fixed finite type palette, m is fixed. There is no charge
for ground variables, even if their number is unrestricted.
For the single reading with just o and D in the palette we have
m = 1. [Lean constructs the family at each n](../formal/OrderWordFamily.lean)
and proves the sharp lower bound of n functions. Identity substitution
attains it.

## An exact count for assignment lists

The following calculation is on paper. A sufficient list in §120
fixes assignments to Γ. The final input z may still vary for each
assignment. In the two-type palette o,D with alphabet a,F and
spares, the minimum for the doubled word with n ≥ 2 at target
`F (F a)` is **2n − 1**. Here sufficiency means that every change
through fewer than n functions loses a success on the list.

At the limiting comparison the inside ground values are failure,
`a`, `F a` and `F (F a)`. Indeed a successful closed ground
derivation in the probe world can only use a string of F ending
at a. The spare and any probe always fail. An inside unary value
acts on those four inputs as identity, one or two applications of
F with clipping, or a reset to one of the four ground values.
To see this, use the lambda premise on all four inputs together.
The only new variable is ground. The same syntax argument allows
this as a further terminal. This is the full-list version of the
argument in [§136](../paper/paper.pdf#page=136).

For the upper bound use the assignment of all identities. Then for
each i < n use two more. In the first give F only at i. In the second
also make i+1 constant a. All unmentioned entries are identity.

* The first assignment with z equal to a and `F a` forces the word
  decomposition above.
* Each lone F with z equal to a forces exactly two copies of its letter.
* Use **z equal to `F a`** for each pair, an extra test beyond the
  deep clause of [`Single`](../formal/OrderWordSingle.lean).
  The answer is `F (F a)`. The reset has to occur, since without it
  the result would have three copies of F. Both copies of letter i
  must precede the first reset.

Each of the n letters therefore takes a separate block, in order.
The first n−1 blocks are singletons. The last block can contain any
positive number of copies of the last letter. On the two Boolean
maps used in the counting argument, any positive power is the map
itself. So the same injection forces n functions.

For the lower bound, for each boundary i,i+1 put x and y for the
corresponding unary variables. Replace the segment `x x y y`
by `x y x y` or by `x x y x x y`. Each is a change through
n−1 functions. Store the new half as one function in place of x,
send y to identity and retain the other n−2 functions.

If a reset occurs before this segment the change has no effect.
If x is a reset or identity, both versions give the old result.
For x a positive prefix action, success needs exactly one F in x,
all earlier functions identity and the old input to the pair of x's
equal to a. Thus y is either constant a or identity, in the latter
case with suffix giving a. The first change loses only for constant
a, and the second only for identity. These 2(n−1) necessary kinds of
assignments are disjoint, identified by the first nonidentity
position and its successor. All their successes give `F (F a)`.
The change making the first variable constant `F (F a)` and all
others identity answers all of them. A sufficient list needs at
least one further assignment.

## Scope

The expression must still run on the reconstructed variables.
A free choice of a new whole output could simply store the single
reading as one unary function, or store both orders as two functions
and use p on their applications. Also, allowing intermediate types
to grow with n permits a single continuation encoding of the whole
tuple. For example, make the new variable the function sending k
to `k x₁ … xₙ`. To recover xᵢ at z, supply the continuation applying
its i-th argument to z.

These examples exclude unconditional compression of the states
in §118. In [§120](../paper/paper.pdf#page=120) a path forced by
a negative input escaping all tests consists of **deficient**
states. The examples here are representable throughout. In the
two-reading case p itself supplies a [binary selector](fork.md)
on the two kinds of calls. There is no inference of failure of
simultaneous realization from this lower bound.
