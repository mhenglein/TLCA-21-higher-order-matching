# Computing all minimal unequal outputs without a preset bound

**Draft ordinary theorem.** Fix two tuples F and G of matching
closed terms over `a : o` and `c : o → o`. Each entry has order
at most four, with `ord(o) = 1` and
`ord(A → B) = max(1 + ord(A), ord(B))`. Use αβη equality.
Compute every minimal pair in the following set, including a
witness for each point.

```text
{ (i,j) | i,j > 0, i ≠ j, some Z gives Z F = cⁱ a and Z G = cʲ a }.
```

Minimality uses the product order and compares only points
of the displayed set. There is **no input bound on i or j**.
The same Z is used on both tuples. It can duplicate, discard
or nest calls, and its order is at most five. Additional atoms
and witness names can be closed as in the [bounded proof](positive.md).

The route is to find two **coordinate minima** by tests with just
one call. Witnesses at those minima put a computable box around
all minimal points. Calls can then be nested inside that box
using the earlier procedure. The one-call tests alone can miss
a minimal point.

For a single pair of pure inputs of order at most four, this
also decides exact Church-numeral agreement in **every** pure
context. See section 6 for the precise order restriction. Compare
[the project's fixed observations](../../../research/fixed_target/observation.md).
These are different tests. For another boundary, see
[requiring a specified positive difference](adjacent.md).
The same grid, with an integer finite-difference argument,
also yields [the gcd and a classification of signed
differences](differences.md).

## 1. One call can minimize either coordinate

A **direct test** chooses one coordinate of the tuple, supplies
it the same closed arguments over a,c on both sides and obtains
two ground outputs. Keep unequal outputs only. If one count
is zero add one to **both** by an outer c. These are positive
unequal pairs attainable by real Z's. Call them direct pairs.

**Lemma.** For each b ≥ 1, there is an attainable positive
unequal pair with first coordinate at most b exactly when there
is such a direct pair. The symmetric assertion holds too.

Use this relation on natural numbers, with x the F length and
y the G length.

```text
x < b       require y = x
x = b       require y = x or y = 0
x > b       allow every y
```

It is reflexive and transitive. In particular at x = b a
step to zero can only be followed by zero. It is preserved
by adding one on both sides. Failure is exactly a difference
that gives a positive unequal pair of first coordinate at most
b after the possible single increment. The exception at
`(b,0)` matters.

Here is the context argument, following the principle used
in the repository's [threshold proof](../../../research/fixed_target/FixedThreshold.lean)
and [two-row reduction](../../../research/fixed_target/interpolation.md).
At ground type compare the two normal lengths by the chosen
relation. At arrow types require related results on every
pair of related **closed terms** of the argument type.
Under related assignments all terms give related results,
by induction on syntax. The generators are a,c. Thus every
closed term is self-related. Transitivity at higher types
follows by induction, using self-relatedness of the intermediate
argument. Equivalently two terms of the same type are related
if they give related results on every *identical* full list
of closed arguments. For sufficiency compare on the same list
first, then change one copy of that list to the related list
by self-relatedness of its function.

In the absence of a direct pair as in the lemma, the entries
of F and G are therefore related. So are the two outputs of
every Z. This rules out all the stated distinctions. The
reverse implication uses the direct term itself. The same
argument works with equality, and with any reflexive transitive
relation on lengths preserved by common successor.

This lemma places **no** order bound on the entries. The
effective search for the direct pairs below does use a bound.

## 2. A finite description of one argument

Normalize one entry of each tuple at a common type
`D₁ → ... → Dₘ → o`. For its direct test choose a closed
argument at each D. Since D has order at most three, a long
argument is

```text
λx₁ ... xₖ. T       xᵢ : oʳⁱ → o
```

where T is a first-order tree on these locals, c and a.
The arities may be zero. To describe a call of this argument,
leave any enclosing ground variables w free and normalize the
inputs to its x's. Each input has a prefix of c's followed by
one of its own arguments, or by a fixed leaf in a,w. Record
only the choice of projection index or constant, initially
ignoring the prefix and the identity of a constant leaf. A
full list of those choices is a **shape**. There are
`∏ᵢ(rᵢ+1)` shapes. A ground slot is always constant.

For one shape follow T. At c continue. At a stop with a.
At xᵢ count a use and either stop with its constant or go
to the selected child. The complete data needed are

1. the final a or the index of the terminating constant slot,
2. the number of literal c's, and
3. the number of uses of each xᵢ, including a terminating use.

The counts give the output length by adding the literal count
to the sum of (number of uses) times (prefix length of that
slot). Keeping the terminating index recovers even a free w.

### Finite trees with run lengths as parameters

Begin with all shapes and pass a group of still active shapes
down a path of T. Where no shape goes use a filler a. Contract
a run consisting only of c and variables at which the whole
group chooses the same projection. Each such head sends the
entire group to one child. Its other arms are irrelevant. For
this run keep one independent natural count per permitted
head, allowing zero. Use any fixed order when putting the run
back. Its contribution to the counts of every passing shape
is unchanged.

At the next node either stop at a or use some xᵢ where the
group does not have a unanimous projection. Assign each child
its projecting shapes and stop the constant choices. Every
nonempty child group is strictly smaller. Recurse there.
Thus there are finitely many trees after contracting the runs,
and they are effectively enumerable. Runs just before a leaf
are included.

For each fixed tree and each shape the final index is now
fixed. All counts are affine polynomials with nonnegative
integer coefficients in the run parameters. Every natural
assignment gives an actual closed typed argument, by filling
the runs. Conversely every closed argument has exactly the
described behavior in one of these families. No claim about
an arbitrary untyped operation on the shapes is needed.

## 3. A finite grid for differences

Give the m common arguments their own disjoint parameter
lists. For a fixed choice of their contracted trees the two
direct lengths are polynomials A,B in the combined list,
with nonnegative integer coefficients. Here is a degree
bound determined by the **supplies**, independent of the
argument trees.

Under the leading lambdas of a supplied entry all other
binders are ground. In its ground syntax count the largest
number of calls of the leading formals along a path,
descending into slot bodies. Use the larger d of these two
bounds for F and G. Terminals and c do not count. A leading
formal of ground type counts as one call.

Induct on the written ground subexpressions. With enclosing
binders still free the result is a fixed leaf a or one of
those binders preceded by a polynomial number of c's.
The degree is at most the path bound for this subexpression.
The base and c cases are immediate. At a formal call, the
slot inductions determine the shape independently of the
parameters. In particular a slot ending at one of its own
binders is a projection even when its prefix happens to be
empty. An enclosing binder gives a constant with an identified
free leaf. Section 2 now picks the result leaf and forms the
length from affine counts times the slot lengths, plus the
affine literal count. This adds at most one to the maximum
slot degree. Copies of one argument always use its **same**
parameters.

For every assignment n with `A(n) ≠ B(n)` there is an assignment
n′ with all of the following properties.

* Each coordinate of n′ is at most the corresponding coordinate
  of n and at most d+1.
* The zero coordinates of n and n′ agree.
* `A(n′) ≠ B(n′)`.

Fix the coordinates already at most d+1. The remaining
polynomial A−B is nonzero since its value at n is nonzero.
It cannot vanish on the entire product of `{1,...,d+1}` for
the other coordinates. This follows by induction on the number
of variables from the univariate root bound, taking coefficients
in the last variable. Choose such a grid point. The same
argument includes d = 0 and a polynomial with no variables.

By nonnegativity, both lengths can only decrease. Whether each
length is zero is preserved, since each monomial keeps the
same zero status. So the optional outer c from section 1 is
unchanged. Thus for every direct pair there is a direct pair
no larger in either coordinate in a computable finite list. This argument preserves inequality,
**not its direction**.

## 4. The algorithm

1. For every coordinate enumerate the common arguments of
   section 2 with run counts from 0 through d+1. Evaluate
   the two entries, keeping the positive direct pairs of
   section 1 and witnesses. An unused argument on both sides
   may be constantly a.
2. If the list is empty return the empty set. Otherwise
   take a direct pair (i,Q) minimizing the first coordinate
   and a direct pair (P,j) minimizing the second. Break ties
   by minimizing the other coordinate.
3. Compute the [minimal points in the rectangle](positive.md)
   with upper bounds P,Q. If the two chosen points coincide
   that point alone suffices.

Steps 1 and 2 find the true separate minima by sections 1
and 3. Emptiness follows too, since any positive unequal
witness has some finite first coordinate. Every attainable
pair has first coordinate ≥ i. Thus if its second exceeds Q,
the witness (i,Q) dominates it strictly. Symmetrically a first
coordinate exceeding P prevents minimality. All global minima
lie in the rectangle. Every point below a point of the rectangle
is already within the upper bounds. Hence step 3 computes
precisely the global minimal set. The procedure stops with
no assumption on the size of a distinguishing context.

One can also include the axes when asking for the minimal
**nonnegative** unequal pairs. For example use the ground
relation `x = 0 ⇒ y = 0`. It is transitive and closed under
common successor. Failure gives a direct pair on the desired
axis *before* incrementing. The grid preserves which lengths
are zero. A direct example supplies an upper bound, and the
[one-sided search](powers.md) finds the least attainable
positive length there. Do the same on the other axis and
take the minimal points of the union with the positive result.

## 5. Why one call alone can miss a minimal pair

Let `S = o → o`, `D = S → o` and `L = o → o → o`.
Use one global y with these two order-four inputs.

```text
F d h z = h (c z) z
G d h z = h z (c² z)
```

Here `d : D`, `h : L` and `z : o`. The unused d puts the
example at the stated order. On a common closed argument
list h either returns a constant, or adds a fixed prefix
to one of its two inputs. Thus the direct unequal outputs
before possible adjustment are exactly `(1+r,r)` and
`(r,2+r)` for r ≥ 0. The two direct minima after adjustment
are (2,1) and (1,3).

Take a closed dummy `A = λf.a`. With the two projections
at L the expression

```text
y A π₁ (y A π₂ a)
```

has outputs `c a,c² a`. This point (1,2) is minimal since
(1,1) is excluded, yet it is missing from the direct list.
The global minimal set is (1,2),(2,1). In particular the
two coordinate tests cannot replace the joint search.

## 6. Pure observations and credit

For pure F,G of one common type T, let
`C = (o → o) → o → o`. A closed pure observer `H : T → C`
gives the ground context `λy.H y c a`. Conversely abstract
the constants c,a in any long ground context on y, renaming
to avoid capture. This gives a pure observer. A pure result
at C is a Church numeral and evaluation on c,a reads its
exact length. Unequal outputs with a zero component can be
made positive and unequal by a common c. Thus equality of the
exact numeral in all pure contexts is decidable for **T of
order at most four**, equivalently observers through order
five here. Just steps 1 and 2 suffice for this yes/no question.
This is a bounded-order case of [issue 8](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/8).
It gives no algorithm for variable order.

The use of polynomials for Church arguments has a long history.
See [Schwichtenberg (1976)](https://epub.ub.uni-muenchen.de/4273/),
[Blum and Ong, Theorem 1](https://www.cs.ox.ac.uk/files/156/safelambda-tlca2007.pdf#page=9)
and the repository's [calibration argument](../../../research/undecidability/calibration.md).
Sections 2 and 3 here give their own argument for arbitrary
order-three input types to a direct call and for parameters
shared between the two evaluations. They do not assume that
all closed arguments over a,c are Church numerals.


## 7. Checks and next question

Run [unbounded.py](unbounded.py) with Python 3.9.6 and no packages.

```sh
python3 -B experiments/closed_children_overnight/j_five/unbounded.py
```

[The small implementation](_unbounded.py) enumerates actual
arguments with run counts through d+1. `corners(F,G)` returns
two witnesses or the empty tuple. `unbounded(F,G)` returns
the minimal positive unequal pairs with witnesses, using
[the bounded search](_positive.py) if needed. The default
20,000 budget on generating representatives and direct tests
is for small examples. Search caps, recursion limits and
normalization limits raise errors. They do not certify an
empty set.

* The section 5 example uses 48 direct tests after omitting
  an unused argument. The box is [1,2] × [1,3]. The bounded
  search recovers the missing point (1,2).
* 4,374 triples test the relation, including its exceptional
  zero case. On one binary slot and on two unary slots the
  grid through degree two covers all 223 directly enumerated
  trees through three constructor steps. The comparison
  normalizes actual labeled projections and constants, tracking
  counts and the terminating leaf.
* Of 675 direct applications, 312 differ. A pair no larger
  in either coordinate is found on the grid in each case.
  The longer examples include prefixes and iteration counts
  beyond the grid.
* One useful negative control is `d I` against
  `d (λx.d (K x))`. On pure iteration of a slot from a they
  agree, but `d = λs.c (s a)` gives 1 and 2. Also
  `d (λx.d (K (c x)))` at `d = λs.sⁿ a` gives n, not a
  square. For n positive the inner constant ignores further
  iterations. The test that really gives n² uses Church type
  d and `d (λx.d c x) a` instead. For an equivalent pair
  of different normal forms compare `s (s (c a))` with
  `s (c (s a))` for arbitrary closed unary s.

These are ordinary arguments with bounded checks. No Lean
or independent review is claimed. A next question is how
to handle a *prescribed* pair above a minimal point.
The polynomial grid only supplies upper bounds on minima.
