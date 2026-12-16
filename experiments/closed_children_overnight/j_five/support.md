# How many projection patterns can one callback need?

**Limit of an approach to a bound at J.** A single inside
request can force `2ⁿ` different patterns of binary projections
at one specified cut of a written body, starting with
older variables that agree on every projection. There are n successive
calls to one order-four parameter with a binary and a unary
slot. The argument applies even if a replacement makes arbitrary
extra calls, provided it keeps the designated callback as the
before source and uses sufficient positive tests on that
callback as specified below.

The example has `2ⁿ` before requests. Its syntax and the
number of first-order parameters also grow. It is **not**
a lower bound on all solutions. There is even a solution
using no callbacks. It tests the proposal to drop the before
hypothesis in the [path construction](ray.md) while continuing
to use one projection per slot in one inside group. Compare
the [lower bound for every witness in the original rules](reverse.md),
which concerns a different family and a different count.

## 1. The meaning of a pattern

Use the [two levels](rows.md) and [sparse moves](sparse.md).
A before hit is `g I`, an inside hit is p and a spare b
is a miss. Use long forms modulo αβη conversion and
simultaneous substitution avoiding capture. Put

```text
S = o → o                P = o → o → o
I = λx.x                K M = λx.M     (x fresh)
Z = K b                 H = K p
C = P → S → o           D = S → S → o
Y = C → o               T = D → o
J = λg.g I              g : S → o.
```

With the atom of order one and arrow order the maximum
of one plus domain order and range order, the orders of
S,P are 2, C,D are 3 and Y,T,J are 4.

Cut out a single ground continuation, abstracting it on
n pairs of slots `fⱼ : P, hⱼ : S`. Its type is order three.
Call the resulting argument c. Use some common expression
M with c as a parameter to supply the result. It may call
c several times, including inside other arguments. M can
use the old variables, globals and b. It must produce each
before answer when the **only** g's retained are the ones
in c. The inside answers are required at the given inside
assignments. Section 4 makes the allowance for extra terms
precise.

At each inside row choose a list of **positive tests** on c
which it meets. Require that M give the inside answer on
every callback meeting those tests, with the other data of
that row fixed. In particular, tests used for this purpose
need not be actual calls of c by M. The tests include
arbitrary slot assignments over b,p. Each entry is a constant
miss, constant hit or projection. A family of tests has one
pattern when for each `fⱼ` at most one of its two projections
occurs. Hits and misses place no condition. This permits the
usual weakening of any unchosen projection to a miss.

**Claim.** For the rows below every choice of sufficient
lists must include a test with each of the `2ⁿ` fully
projecting vectors somewhere among the lists. Thus covering
their union by families with one pattern takes at least
`2ⁿ` families. This includes M with any finite number of
extra activations intended to improve the inside rows.
The starting inside group is the one **before** processing
the n calls. The claim need not hold for a different
interface or when allowed to move the surviving g out of c.

## 2. A written body and its inputs

Take n ≥ 1, `k = 2ⁿ`, leaves numbered from 1 to k in
left-to-right order and levels 1 through n from the root.
For j < k let ℓ(j) be the last left turn on the path to j.
The global parameters of the unknown are

```text
z : T,  y : Y,  b₀ : o,  e₁,...,eₖ₋₁ : S,  eₖ : o.
```

Thus the unknown has order five. In every request take
`b₀ = b` and the same two dark supplies

```text
z d = d (λx.d Z (K x)) (λx.d (K x) I)
y c = c L (K (c R Z))
```

where L,R are the left and right projections. In the first
formula the two x's have different binders. The second formula
is the [forced disagreement](ray.md#7-boundary-and-checks)
from the earlier proof.

On before request i, take `eⱼ = I` for j < i. If i < k
take `eᵢ = K (g I)` and every later unary e to be Z.
Take `eₖ = g I` at i = k and b otherwise. On the **one**
inside request all unary e's are I and `eₖ = p`.

The written witness abstracts over the parameters. First
nest k−1 applications `z (λAⱼ Bⱼ. ...)` in increasing
order. Then nest n applications `y (λfⱼ hⱼ. ...)` in
increasing order. Finish with a complete binary tree
of depth n using `fⱼ` at every node at level j. Its
leaves are

```text
j < k      eⱼ (Bⱼ (Aⱼ (h_{ℓ(j)} b₀)))
j = k      eₖ.
```

The tree abstracted on the f,h pairs is the designated c
of section 1. All displayed uses of functions may be
η-expanded. These are pure witnesses, with b supplied as
an input. The tests may also be [packed at J](../../../research/fixed_target/child.md)
using the project's product.

**Reading the leaves.** On taking the left child at
level l, the supplied `h_l` is constantly the result for
the right sibling, with `f_l = R` and `h_l = Z` there.
At the last left turn of a path the first leaf of that
sibling is precisely the next leaf. Thus the receiver
starts at 1, each `h_{ℓ(j)}` moves to j+1, and a constant
result stops. This follows also by induction on the complete
tree. In the left subtree the last leaf jumps to the
first of the right subtree. Any jump to a successor
outside both subtrees is unchanged. Each addressed
jump ignores its ground argument.

After these y calls the body at i therefore has value

```text
B₁ A₁ ... Bᵢ₋₁ Aᵢ₋₁ (g I)        before,
B₁ A₁ ... Bₖ₋₁ Aₖ₋₁ p            inside,
```

with functions applied outermost first. At a z step the
callback `d A B = B (A U)` gives back U. Both functions
supplied by z become I. A constant callback also gives
back its constant. When older A,B pairs occur outside
this expression, specialize them to their first-order
values. The outside word is identity or constant. A
constant is preserved by z, and identity does nothing.
This verifies the same calculation pointwise, including
on the shift. It justifies the simplification under all
the earlier calls, even if the written argument is copied.

For n = 1 the unary prefix has one pair. The two before
tests below y have callback bodies `f (g I) b` and
`f (h b) (g I)`. The inside tests have `f p p` and
`f (h b) p`. It already takes both directions.

## 3. The unary prefix forces the relevant rows

For a before request i, through step j < i the current
callback at z has table `B (A (g I))`. Its only possible
quiet success is `(I,I)`. From j = i onward it has table
constantly `g I`. No shifted test succeeds on that table.
If a proposed continuation there uses I in either
position, `g A` or `g B` respectively passes it, but z
applied to that alternative fails. Indeed the corresponding
argument of g, after substitution, has a g head in its
body and cannot transmit the fresh name. Thus the only
quiet choice is `(Z,Z)`. A continuation is required
because z is dark.

On the inside row the current callback at the first
step has table `B (A p)`. **Both** `(I,I)` and `(Z,H)`
are necessary in every sufficient list that it meets.
The rival `B (A b)` passes all its other successes except
`(I,I)` and fails at z. The rival `A (B p)` passes all
its other successes except `(Z,H)` and also fails at z.
After any number of `(I,I)` tests the argument is the
same for the next pair.

After `(Z,H)` the body is constantly p. Each subsequent
z must still send a nonempty list, since z on a constant
b callback fails. Take **any** descendant at each such
step. We need no prescription for the later slots. This
point uses the ordinary inside rule which keeps all
older entries on descent.

Consequently the following rows reach the common cut,
possibly with others. The ith old assignment before has
`(I,I)` at j < i and `(Z,Z)` at j ≥ i. Inside we have
one row for each i with

* `(I,I)` at j < i,
* `(Z,H)` at j = i if i < k,
* arbitrary entries at j > i.

The last inside row takes `(I,I)` throughout. They all
have the same global input. The older variables have
only unary type, so there is no disagreement of projections,
even for different choices of descendants. In particular
these are allowable prunings of a common tree.

## 4. Why arbitrary extra calls cannot give one pattern

Fix i. On the ith before assignment the callback tree
has the indicated jumps `h_{ℓ(j)} b` at j < i, `g I` at
i, then b. On the corresponding inside assignment its
tree has those same earlier jumps, p at i, then possibly
more jumps, hits or misses. Denote this last callback by
`cᵢ`. Let `cᵢ′` differ from it only by changing leaf i
to b. This is a denotable inside callback.

**Separation.** Every M as in section 1 fails inside
on `cᵢ′`. Here is the argument, using the
[agreement of nonzero answers](silent.md#3-no-ground-selector-on-the-first-two-inputs).
In the before conversion of M replace g by the constant
function returning a fresh ground label a. The result
is a, supplied by leaf i of the designated callback.
Interpret the altered inside experiment with p a different
label d. If M succeeded there on `cᵢ′`, it would return d.

Take the full set interpretation on `{0,a,d}`, with b
interpreted by 0. Two ground values are related if one
is 0 or they are equal. At arrows require related results
on all related arguments. Any simply typed expression
in related environments gives related answers, by induction
on the expression. An all-zero function at any type is
related to every value there.

The two environments in the preceding experiments are
related.

* z and y are the same dark terms, and `b₀` is b.
  The before e's outside the designated callback have
  g erased. Thus they are I where the inside ones are I,
  or all-zero functions or ground b.
* Older slots are identical I pairs before i, and both
  before entries are misses thereafter.
* At the designated callback, the earlier jumps are the
  same on both sides. Leaf i gives a against 0 and later
  leaves give 0 against any value. The full trees give
  related results on all related tuples by application
  of the related f's and h's. No projection assumption
  on arbitrary semantic arguments is needed.

So the two answers cannot be a and d. This proves separation.
Extra arguments to M are allowed whenever they too have
related assignments in this comparison. In particular,
an extra ground helper b before and p inside is allowed.
A helper built with the original e's erased before and
restored inside is allowed, since its inputs are related.
This covers copies of the original tree with its sources
erased before and available inside. There is no bound on
uses of y,z, on uses of c, or on the order of auxiliary
expressions in this argument. Supplied labels are part of
the proof, unavailable to M.

The requirement on the source is substantial. In a transfer
that keeps a surviving g in a recursive copy of the tree,
one may tag the supplied g's by occurrence and erase
those outside the retained copies in the successful
before conversion. This remains valid if a copy is used
several times. The separation argument does **not** say
that an arbitrary replacement must use that source.

**Tests.** Any sufficient list met by `cᵢ` must include
a test on which `cᵢ′` fails. If an f on the visited path
is constant, its result is independent of the substituted
leaf. If all project but choose another leaf, both
callbacks again agree. Hence some test must use every
binary projection of the path to i. These complete
vectors are pairwise incompatible. Since i ranges from
1 to k this proves the claim. It also works if a
continuation is exposed at several separate holes with
sufficient lists for their joint replacement. Replacing
every such argument by `cᵢ′` would give the contradiction,
so at least one list at one hole has to carry that vector.

## 5. Limits and checks

One can supply the requested answers just by

```text
e₁ (e₂ (... (eₖ₋₁ eₖ) ...)).
```

This witness is pure too. It ignores z,y and the spare.
It shows why the result is only an obstruction to keeping
the given callback while imposing uniform directions.
The number of before requests grows with the number of
forced patterns. A bound depending on those requests,
or another choice of witness, remains possible.

Run `python3 -B support.py`. The [program](support.py)
checks 120 typed tests at z, including all ten inside
tables on the two unary slots, and both choices of g
probe used in section 3. For n = 1,2,3 it builds the
order-five witness and tests all 17 initial requests.
Each depth also passes as a packed equation at J. An
intentional failure in each packed list is detected. The
program checks the 17 individual requests and all three
packed equations for the direct witness as well.

With the later pairs chosen `(I,I)` it checks all 56
individual subtree trials with and without deletion at
the selected leaf, at both levels. There are 14,424
comparisons of slot assignments in the tree calculation.
These include a constant f anywhere on the path. The
individual tests use three-value evaluation and exact
head reduction. The latter supplies fresh b and g, checks
for g with one argument and applies that argument to a
fresh pin, requiring exactly the pin. The typed checks
also compare with long normalization except for the nine
full requests and packed equation on the first witness at
depth 3, where the small normalizer reached its limit.
Separation for arbitrary M follows from the relation
proof. This is an ordinary argument for review with no
Lean check.
