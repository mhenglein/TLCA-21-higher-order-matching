# One extra test forces a genuine choice among hidden bits

With two input positions, AND and OR both send (false, false) to false
and (true, true) to true. Neither selects a fixed position. In this
encoding, a third test rules out both, and every other nonprojection.
The same three tests work for any number of positions.

All three input values are pure closed terms at one fixed type B.
No observation asking for a single leaf distinguishes them. We test
the number of applications of a function instead.

## The three tests

Take C = (o → o) → o → o and B = C → C → C. Write 1, 2 and 4 for the
Church numerals at C. Use the following terms with id = λx. x.

```text
N p f x = p (λ_. f (p id x)) x
E p f x = p (λy. f (p id y)) x
D p f x = E p f (E p f x)

Q(l,r) p q f = l p (r q f)

F = Q(N,E)       T = Q(E,N)       K = Q(D,E)
```

N uses the original x. E uses the current y. On a positive numeral p,
N gives 1, E gives p, and D gives twice p. In particular F and T act as
the right and left projections on positive numerals. These are modified
versions of [the earlier hidden values](hidden.md).

Let v be any typed term at C with free inputs q₁,…,qₙ at B. It can use
constants and higher-order subterms. Ask for the following βη equations.

| All inputs receive | Answer |
| --- | --- |
| F | 1 |
| T | 2 |
| K | 4 |

[AdvSwitchBits.honest](AdvSwitchBits.lean) proves that there is a
single i such that **on every T/F string**, v returns 2 if qᵢ is T
and 1 if qᵢ is F. Each choice works by taking v = qᵢ 2 1. If there are
no inputs, the demands are impossible.

[AdvSwitchTable.two_only](AdvSwitchTable.lean) proves that with just
the first two rows one can implement *any* Boolean function preserving
the two constant assignments. The construction uses T or F to choose
between two recursively compiled answers. The third row is essential
to this particular test. No minimality over other tests is claimed.

## Why the extra row works

First allow n independent switches of type C → C. Each ordinary run
chooses N or E at each position. One extra run uses D at all positions.
A result at C either fails to be a numeral on every run, or it gives
a count on every run. Write L for the count with all N, H with all E
and Z with all D. Every ordinary count lies between L and H, and
H ≤ Z. If L = 0, all counts are zero.

The key invariant is stronger. If L = 1, H ≥ 2 and Z ≤ 4, then Z = 4
and the ordinary counts are exactly 1 or 2 according to *one* switch.

* [AdvSwitchCost](AdvSwitchCost.lean) checks that addition preserves
  this invariant. With L = 1 only one summand can contribute. At a
  switch, the ordinary choice is between costs a and b with a ≤ b.
  The extra run contributes twice b's extra cost. Under the stated
  bound both inner extra costs are at most two. Neither inner cost
  can change between 1 and 2, as that would cost at least four by
  induction. The change has to be the outer switch itself.
* [AdvSwitchWorld](AdvSwitchWorld.lean) carries the argument through
  arbitrary λ terms. As in [the polynomial proof](calibration.md), a
  unary function either ignores its endpoint or adds an admissible
  count. The individual runs also preserve three relations on counters.
* [AdvSwitchCompare](AdvSwitchCompare.lean) and
  [AdvSwitchAction](AdvSwitchAction.lean) check the important premise
  a ≤ b for arbitrary p and f. Put h = f ∘ (p id). If h is constant,
  N and E agree. Otherwise p id and f shift their arguments. Both
  p h and λx. p (λ_. h x) x are then shifts. At endpoint 0 the constant
  h 0 is no larger than h on any input, counting failure as largest.
  Replacing the constant by h cannot decrease the count. Two further
  relations ensure that neither a failure nor a new zero spoils the
  comparison. Doubling a shift adds its cost twice. Doubling a
  constant function leaves it fixed.
* [AdvSwitchProjection](AdvSwitchProjection.lean) turns the counts
  back into βη equalities using the [exact counter](AdvCounter.lean).

For B, allow two independent banks of switches in Q. In the table
below the rows vary the left bank, and the columns vary the right bank.
Bold entries are the three given answers.

| Left / right | All N | All E |
| --- | --- | --- |
| All N | 1 | **1** |
| All E | **2** | ≥ 2 |
| All D | ≤ 4 | **4** |

Apply the invariant in each column. The top left entry must be 1
because it cannot be zero. Each column must read one left position.
The two positions must agree. Otherwise, setting just the first of
them to E would give a decrease from 2 to 1 along a row. Intermediate
right choices lie between equal counts, so they cannot change the
answer. [AdvSwitchGrid](AdvSwitchGrid.lean) and
[AdvSwitchBits.free_sides](AdvSwitchBits.lean) prove this even before
restricting to complementary T/F inputs.

[AdvSwitchLeaf](AdvSwitchLeaf.lean) checks that F, T and K are
mutually indistinguishable at leaves. The three calibration rows use
structured results. The [replay command](README.md#reproduce-the-checks)
checks the proofs.

## Limit for a reduction

This controls a body with a given list of inputs on the specified
codes. It leaves the syntax of the body unrestricted. A reduction
must still arrange these conditions at every relevant point of an
unbounded computation and extract a legal computation from any
solution of the resulting finite problem.
