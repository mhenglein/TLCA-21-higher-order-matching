# Exactly which signed differences give a decision at order five?

**Draft ordinary classification for review.** Fix a set B
of integers. Take closed pure terms F,G of the same type
T of order at most four. Is there one closed pure observer
`Z : T → C` giving Church numerals i on F and j on G
with `j−i ∈ B`? Use one atom of order one,
`ord(A → D) = max(1+ord(A),ord(D))`,
`C = (o → o) → o → o` and αβη equality. Z has order
at most five. It may use its input arbitrarily often,
also under binders. There is no restriction on the types
of internal redexes.

**Theorem.** If 0 belongs to B, the answer is always yes.
Otherwise the problem is decidable **if and only if** both
of the following hold.

1. For a positive integer d, it is decidable whether B
   contains a multiple of d.
2. Whenever B contains a multiple of d, it contains
   arbitrarily large positive multiples **and** arbitrarily
   large in magnitude negative multiples of d.

Here B is fixed, with no assumption of periodicity. This
is a classification of the existence of a decision algorithm,
not an algorithm for inferring the two properties from an
arbitrary program for B. [Section 6](#6-periodic-tails-and-examples)
gives a finite test when both tails are periodic. Failure
of the second condition already yields undecidability for
one fixed input type of order four. The common divisor of
all attainable differences can even be given in advance
in that reduction.

| B | Verdict | Reason |
|---|---|---|
| all nonzero integers | decidable | Any nonzero difference suffices. |
| integers congruent to 1 modulo 4 | decidable | The common divisor must be odd. |
| positive and negative powers of two | decidable | The common divisor must be a power of two. |
| `{−1,1}` | undecidable | The allowed multiples of 1 are bounded. |
| positive odd integers together with negative even integers | undecidable | There is no positive allowed multiple of 2. |

For the first row and the decidable examples the common
divisor is taken to be zero for identical observations.
Zero is not a power of two.

The theorem also holds if both lengths must exceed any
fixed lower bound. The actual decision is about a
**difference**, with no prescribed starting length.
It does not decide membership of a prescribed pair
such as `(1,3)`. See [the separate guard argument](chains.md)
for that pair under a type restriction. This note combines
the [finite grid](unbounded.md) and
[Diophantine construction](adjacent.md). No assumption
about decidability of matching is used.

## 1. An additive set of differences

Equivalently test a ground body M over the parameter
y of type T, a fresh `a : o` and `c : o → o`. A closed
ground result is a word `cⁱ a`. To pass from a pure
observer apply its output to c and a. To pass back
abstract y,c,a. The supplies have neither a nor c. This
is essential for composition. See also
[the context correspondence](unbounded.md#6-pure-observations-and-credit).

Let S be the set of all signed differences j−i
obtained on the two inputs. It contains zero by
ignoring y, and is closed under addition. Indeed,
given two ground bodies, replace a in the first by
the second, avoiding capture. Substitute the same
global in both. Substituting the second result for
a in the first conversion adds the lengths on that
side. This also works if the unreduced body had
many copies of a. Prefixing the whole result by
more c's raises both lengths without changing their
difference.

A **direct difference** comes from a single occurrence
`y D₁ ... Dₘ` with the same full list of closed
arguments over a,c on the two sides. There is
no y in the arguments.

**Lemma.** S is exactly the set of finite sums of
direct differences, with repetitions and the empty
sum allowed.

For the nontrivial inclusion let H be the set of
such sums. Compare lengths by `i R j` when `j−i ∈ H`.
This relation is reflexive, transitive and preserved
by a common successor. Thus [comparison on identical
arguments](unbounded.md#1-one-call-can-minimize-either-coordinate)
applies. To recall the proof, lift R at an arrow
by requiring related results on all related closed
arguments. All terms preserve related substitutions
by structural induction. In particular all closed
terms over a,c are self-related. Transitivity lifts
by induction on types, using self-relatedness at the
intermediate argument. Hence comparing functions on
all **identical** full lists suffices. First compare
on that list, then change one list using the function's
self-relatedness. By definition F,G pass all those
direct tests. Every common ground body therefore gives
a difference in H. Addition proves the reverse inclusion.

This lemma has no order restriction. In particular
even complicated nested observers introduce no new
signed differences beyond finite sums. They may
still introduce new **pairs** at given small lengths.

## 2. An effective divisor

Write g for the nonnegative greatest common divisor
of S, with value zero if S contains only zero. For
inputs through order four we can compute g together
with a finite list of direct differences having
that same gcd.

Here is the precise use of the order bound. An argument
of the input has order at most three. Its long body is
a first-order tree over its formal slots of types
`oʳ → o` together with a,c. For each shape assigning
a projection or constant to every slot, the output
length is the sum of its literal count and slot
counts times prefix lengths. It also has a fixed
choice of final seed or terminating slot. Contract a
run whenever the still relevant shapes all choose
the same projection at that head. Within a run all
uses add lengths and can be counted independently,
including c. At a remaining branch every continuing
group of shapes is strictly smaller. This gives finitely
many tree descriptions with free nonnegative integer
run counts and affine counts for each shape. Conversely
all assignments are realizable. The full construction
is in [sections 2 and 3 of the grid proof](unbounded.md#2-a-finite-description-of-one-argument).

After fixing descriptions for a common argument list,
the resulting signed difference is a polynomial with
integer coefficients in the run counts. Use one
variable per run count, **shared** across uses of that
argument. A degree bound D is the maximum, over the
two long inputs, of the number of calls of leading
formals on a syntax path, including inside their
supplied slots. Indeed all other binders are ground.
Induction on the supplied bodies fixes all leaf
choices, independent of counts. A call adds products
of affine usage counts with the prefix lengths of its
slots, increasing the degree bound by one.

For each polynomial it suffices to take the gcd of
its values on the grid `{0,...,D}` in every parameter.
A univariate polynomial of degree at most D has zero
finite difference of order D+1. Thus each value
after the first D+1 is an **integer linear combination**
of the preceding D+1 values, since the last coefficient
in the finite difference is one. Apply this successively
in each variable, or induct on the sum of the coordinates
outside the grid. All values are integer linear combinations
of grid values. The reverse divisibility follows since
every grid value is attained. This includes constant
polynomials and the empty parameter list.

Take the gcd over all descriptions. Section 1 shows
that this is g even for unrestricted observers. Integer
linear combinations here certify divisibility only.
They are not automatically realized by observers,
which compose using **nonnegative** coefficients.

## 3. Sufficiency

Assume `0 ∉ B` and both conditions of the theorem.
If g = 0 answer no. Otherwise ask condition 1 at g.
A negative answer rules out every result.

Suppose B contains a multiple of g. The finitely many
grid values of section 2 generate an additive set
containing **all sufficiently large multiples of g
on at least one side of zero**. To see this, choose
a nonzero grid value. For the argument reverse all
signs if necessary so the chosen value is p > 0.
The residues generated modulo p by nonnegative sums
form a subgroup. Each residue has finite additive
order, so its inverse is also a nonnegative multiple.
The subgroup consists of the multiples of g modulo
p by the gcd identity. For each such residue pick
a realized sum. Adding p repeatedly covers all later
values in that residue. There are only finitely many
residues. Restore the sign if it was reversed.

Condition 2 supplies a member of B in the covered
tail. Hence the answer is yes. Only the question
at g in condition 1 is needed in the algorithm.
For decidable B, a positive answer can be followed
by enumeration of the finite sums with the stored
direct terms until an accepted one is reached. The
argument proves termination. For arbitrary B we
claim a decision of existence only.

## 4. Why the divisibility test is necessary

For each d > 0 use two pure inputs with the respective
bodies below after abstracting unary f,h and a ground z.

```text
F      f (h (fᵈ z))
G      f (h (hᵈ z))
```

On any common closed arguments over a,c, a constant
f or h makes the answers equal. Otherwise f and h
add nonnegative lengths u and v, and the difference
is `d(v−u)`. These direct differences give precisely
`dℤ`, the set of all signed multiples of d. It is
already closed under addition. By section 1 it is
also the set for arbitrary observers. A decision for
the fixed B therefore decides whether B meets `dℤ`.
These inputs already have order three.

## 5. Why unboundedness in both directions is necessary

Suppose `0 ∉ B`, fix d > 0 with `b ∈ B ∩ dℤ`, and
choose a sign σ equal to +1 or −1 for which the
allowed multiples in that direction are bounded.
Choose a nonnegative integer M with

```text
σw ≤ M     for every w in B ∩ dℤ.
```

This includes the case of no members in that
direction. Choose a positive integer K with
`d K > M + |b|`. These are constants for the
chosen B. Their effective recovery from arbitrary
descriptions of B is not needed for this lower bound.

Use the Davis–Putnam–Robinson–Matiyasevich theorem
on natural numbers. A fixed recursively enumerable
nonrecursive set has a polynomial representation,
so after specializing its input we get integer
polynomials P in a fixed number r of unknowns with
undecidable existence of a natural zero. See
[Matiyasevich (1970)](https://www.mathnet.ru/eng/dan35274)
and [the source discussion](adjacent.md#1-source-and-plan).
Add one more natural parameter t and form

```text
D(k,t) = b + σ d (K P(k)² + t).
```

Use the [balanced Church encoding](adjacent.md#3-the-two-terms)
with this signed polynomial. For clarity the essential
details are as follows. Each of the r+1 numerical
arguments N has type C. An arbitrary closed N over a,c
is a word using its step s and c, ending in its seed
or a. On a translation adding w its own increment,
when preserving the seed, is `α + k w` for the
number α of c's and number k of steps in the word.

For a monomial with signed coefficient e begin with
`f^max(−e,0)` and `f^max(e,0)`, and wrap both by
the same list of N's for its variables, including
repeats. Compose the monomial functions in the same
order and apply to a ground parameter z. On the
outside put the common functions `N I` for every
numerical argument, followed by a common outer f.
Here I is the identity. Abstract the N's, f and z.
These are pure inputs at the fixed type with r+1
arguments of type C returning C, of order four.

If f is constant, or a numerical argument drops
its seed, the common outside calls force difference
zero. Otherwise f adds a nonnegative amount w.
At each wrap the same α cancels and the difference
is multiplied by the step count. Thus on **every**
identical argument list the difference is

```text
w D(k,t).
```

Ordinary Church arguments and step c attain D
itself at any chosen tuple. For any fixed k, changing
t from zero to one changes this direct difference
by σd. All direct differences are multiples of d.
By section 1 the promised gcd is exactly d, in
both the positive and negative instances.

If P has a zero use it with t = 0 and w = 1 to
obtain b. If P has no zero then every nonzero
direct difference v has `σv > M`. Any nonempty
sum with a nonzero summand has this property too.
All differences are multiples of d and zero is
excluded by B. Section 1 therefore rules out **every**
observer. This is the required reduction.

For instance, even with gcd one and the promise
that no observer ever gives a negative difference,
asking for the exact difference one is undecidable.
Use `d = b = M = 1`, σ positive and K = 3. All
nonzero values are positive even when a zero of
P exists.

## 6. Periodic tails and examples

Suppose B is given as two periodic tails and finitely
many exceptional values. Use a common period p > 0
on positive and negative magnitudes, a cutoff and
two sets of residues. For a positive divisor d
there are arbitrarily large eligible multiples in
a given tail exactly if some residue in that tail
is divisible by `gcd(d,p)`. Indeed multiples of d
modulo p visit precisely these divisible residues,
each infinitely often. For the negative tail use
magnitudes. Together with the finite part this
decides condition 1.

With `0 ∉ B`, condition 2 for the whole description
can also be decided.

* For every positive divisor e of p test divisibility
  of at least one residue in each tail by e. If
  exactly one tail succeeds, d = e already violates
  condition 2.
* For each nonzero exceptional member w test every
  positive divisor d of its magnitude. Both tails
  must pass at `gcd(d,p)`.

These tests suffice since each hit comes either from
a tail or the finite part. This gives a uniform way
to select the decidable cases and decide them. For
a fixed failing description, section 5 gives the
lower bound. For a nonperiodic example take all
signed powers of two. The positive divisors with
a hit are exactly the powers of two and each has
unbounded hits in both directions. The algorithm
only checks g.

## 7. Lower input orders

When F,G have order at most three, the direct
arguments have order at most two. Choose projections
or constants and arbitrary prefix lengths as in
[the directed comparison](adjacent.md#5-sharp-boundary-for-the-directed-comparison).
For each shape the difference is a linear form with
integer coefficients and nonnegative independent
arguments. Its constant term is zero since F,G are
pure. Thus S has an effective finite set of additive
generators given by the coefficients over all shapes.
Each coefficient is witnessed by giving its argument
length one and all others length zero.

For periodic tails this decides every B at these
lower orders. If the generators have both signs they
give the full group of multiples of their gcd. For
example a positive generator p and a negative one
−q give −p as `(q−1)p + p(−q)`, and symmetrically
for a negative generator. With just one sign and
nonzero generators, use the residue construction of
section 3 on that side. Compute representatives by
search in the finite residue graph. Test the tail
and check finitely many smaller lengths by summing
generators up to the threshold. The all-zero case
is immediate.

This boundary concerns **which differences are
possible**. Keeping both output lengths separately
retains additional information. Neither the fixed
identity target J nor an arbitrary fixed pair of
matching equations is classified by this theorem.

## 8. Examples and checks

Take `D(k) = k²−k`. Its coefficients have gcd one
but its values have gcd two. The following pair
makes the distinction concrete. N has Church type.

```text
F = λN f x. f (N I (N (N I) (N f x)))
G = λN f x. f (N I (N (N f) (N I x)))
```

If N preserves its seed and has k uses of its
step, and f adds w, the difference is `w(k²−k)`.
The common guards give equality in the discarded
cases. Thus every difference is even and
nonnegative. The numeral two with w = 1 attains
two. The exact set of differences is all nonnegative
even integers by section 1. In particular the answer
for numbers congruent to one modulo four is no.
Testing polynomial **coefficients** instead of
values could have given the wrong answer.

From the repository root run

```sh
python3 -B experiments/closed_children_overnight/j_five/differences.py
```

[The code](differences.py) includes a grid gcd
computation `common`, a finite criterion `classify`
for the two periodic tails and a decision function
`decide` on that decidable class. It reuses the typed
enumerator, normalization and word reader from the
earlier tests. All budgets raise on exhaustion.
The quadratic example uses a cap of 35,000 probes
instead of 25,000, which the first trial exhausted.

**PASS with Python 3.9.6.** The six reported grids
contain 39,668 evaluations. The checks also cover
80 nested applications, 1,360 tail descriptions
against explicit periods, 768 signed polynomial
cases with guards and offsets, and 25 compositions
of pure observers. This is bounded evidence for an
ordinary proof, without Lean or independent review.

A useful review should check the change from integer
linear combinations in the gcd test to nonnegative
sums in the witness argument, and the fixed gcd
in the negative reduction. For the ground version, the same classification
survives if c is allowed in the supplies but a is
still absent. Only the seed must be substitutable.
The grid already allows c, and the lower bounds
use pure inputs.

Allowing a as well makes the addition argument
false. At order four take `F = λN.a` and `G = λN.c a`
with N of Church type. In a long ground body over
a,c,y the outer chain of c's ends at a or at
`y D`. In the latter case D is ignored. Thus the
attainable differences are exactly 0 and 1. Their
gcd is one but no nonzero even difference is
attainable. The full criterion for this signature
remains a separate question.
