# A fixed difference with an unspecified starting length

**Draft ordinary reductions for review.** Let
`C = (o → o) → o → o`. For two closed pure inputs F,G of the
same type T, test them by a common closed pure observer
`Z : T → C`. Write i,j for the Church numerals obtained at F,G.
Order starts at one. The inputs have order at most four and
Z has order at most five. Use one atom and αβη conversion.

For every fixed positive integer h the following existence
questions are **undecidable**, already at a fixed type
`T = C → ... → C → C` with sufficiently many arguments.

* Is there an observer with `j > i`?
* Can `j = i + h`?
* Can `|j − i| = h`? Can `0 < |j − i| ≤ h`?

The results hold also if i and j must both be positive, and
for the corresponding tests `Z F = cⁱ a, Z G = cʲ a` with
one and the same ground observer over `a : o, c : o → o`.
Here F,G are still pure. Abstracting the two constants
or applying an observer to them gives exactly the
[correspondence for pure contexts](unbounded.md#6-pure-observations-and-credit).
Extra names or atoms in ground witnesses can be collapsed
to the given signature, preserving both equations.

In particular there is no procedure computing the least
positive absolute gap, even with the promise that some
results differ. By contrast [the minimal pairs](unbounded.md)
and whether **any** difference is possible are computable at
these orders. For h = 1 the [fixed pair](positive.md)
`c a,c² a` is decidable. Here it is essential that the
first exponent is **not prescribed**. The result gives no
undecidability claim for any pair of fixed matching targets
or for the identity child J. See also [the pair 1 and 3](three.md)
for a positive decision under a type restriction.

[A general classification](differences.md) covers an
arbitrary fixed set of admissible signed differences.
It also sharpens the fixed-gap lower bound by controlling
the gcd in advance.

## 1. Source and plan

Use the undecidability of existence of a natural-number
zero of an integer polynomial P. This is the
[Davis–Putnam–Robinson–Matiyasevich theorem](https://mathworld.wolfram.com/Davis-Putnam-Robinson-MatiyasevichTheorem.html),
with [Matiyasevich's 1970 result](https://www.mathnet.ru/eng/dan35274).
Here natural numbers include zero. For the fixed-type version
choose a recursively enumerable nonrecursive subset of the
natural numbers. Represent it by one polynomial with one
input parameter and a fixed number r ≥ 1 of existential
variables. Substitute the integer instance for that parameter.
A dummy variable is harmless. No explicit minimum r is claimed.

The target difference on ordinary Church arguments k is

```text
D(k) = 1 − (h+2) P(k)².
```

If P vanishes this equals one. Otherwise it is at most
`−(h+1)`. We build two pure terms whose length difference
G minus F on every identical full list of closed arguments
over a,c is zero or **a nonnegative integer times D(k)** for
some natural vector k. We then use a relation that propagates
this separation through every context.

Encoding Diophantine arithmetic by Church arguments is
classical. See for example [Spies and Forster on higher-order
unification](https://www.ps.uni-saarland.de/Publications/documents/SpiesForster_2019_UndecidabilityHOU.pdf).
Here we must justify the construction on arbitrary closed
arguments and observers. We use the repository's
[count and base distinction](../../../research/fixed_target/observation.md#the-reduction-for-positive-n)
and its [context argument](../../../research/fixed_target/interpolation.md).
The reduction below uses the Diophantine theorem directly.
It requires no undecidability result for matching.

## 2. Arbitrary inputs of Church type

Give F and G the parameters

```text
N₁ ... Nᵣ : C,     f : o → o,     x : o.
```

A closed Nᵢ over a,c in long form is `λs z.W`, where W is
a word of s,c ending in z or a. Write αᵢ for the number of c's
and kᵢ for the number of s's. When s adds t and the seed has
length v the length of the result is

```text
αᵢ + kᵢ t + εᵢ v,
```

where εᵢ is one for a z ending and zero for an a ending.
This is immediate by induction on W. In particular `Nᵢ I`
with I identity is a translation by αᵢ or a constant. Also
a closed f is a translation by some d ≥ 0 or a constant.
Only these one-atom closed forms are needed for the context
test, irrespective of the observer's internal types.

## 3. The two terms

Expand D as a finite signed sum of monomials. Represent a
monomial by an integer coefficient b and a word of variable
indices `i₁...iₗ` allowing repeats. Take the same list of
monomials, in the same order, on the two sides.

For that monomial first take the pair of endomorphisms

```text
F side      f raised to max(−b,0)
G side      f raised to max( b,0).
```

An exponent zero means I. Starting at the rightmost index
and proceeding leftwards, replace the two current endomorphisms
U,V by

```text
Nᵢ U,    Nᵢ V.
```

Do this on **both** sides even for the side starting with I.
Compose the resulting endomorphisms for all monomials in
the chosen order, using I for an empty composition. Call
the two resulting terms A,B. Form F and G by abstracting
the same r+2 arguments over the respective bodies

```text
f (N₁ I (N₂ I (... (Nᵣ I (A x)) ...)))
f (N₁ I (N₂ I (... (Nᵣ I (B x)) ...))).
```

Here f, x, the Nᵢ and the identity and composition
abbreviations are all we used. After expansion these are
closed pure simply typed terms. Their type is T with r
arguments of order three returning C. Thus T has order
four, and `T → C` and `T → o` have order five.

### Check on every identical argument list

If f is constant the two results coincide. Otherwise let it
add d. If any Nᵢ discards its seed, its `Nᵢ I` in the common
outside composition is constant. This too gives equal results.
Suppose therefore that every εᵢ is one.

The initial pair for a monomial consists of translations
whose increments differ, G minus F, by bd. Each replacement
by Nᵢ adds the **same** αᵢ to the two new increments and
multiplies their earlier difference by kᵢ. The difference
for the monomial is therefore `bd kᵢ₁ ... kᵢₗ`. Composition
adds increments. The common outside operations are translations
so they preserve the difference. The result is exactly

```text
length(G N₁ ... Nᵣ f x) − length(F N₁ ... Nᵣ f x) = d D(k).
```

There is no assumption that Nᵢ is a Church numeral, or that
an observer always sends the same input to every use.

## 4. Both directions, including nested observers

If P has a zero k, use the ordinary Church numerals for its
coordinates. Use `f = cʰ` and `x = a`. Then d = h and the
difference is h. Both lengths are positive by the outer f.
In the pure version the direct witness is

```text
λy s z. y (Church k₁) ... (Church kᵣ) (λu.sʰ u) z.
```

Conversely let P have no zero. Compare a length i on F to
a length j on G by

```text
i = j    or    i ≥ j + h + 1.
```

This relation is reflexive and transitive and closed under
common successor. Section 3 proves it on **every identical
closed argument list** for F and G. The [context lemma](unbounded.md#1-one-call-can-minimize-either-coordinate)
therefore proves it on the outputs of every common ground
observer. Briefly, lift the relation through arrows on related
closed terms. All terms preserve it under related assignments.
Transitivity and self-relatedness then suffice to pass from
identical to related arguments. This includes terms feeding
one application's output into another.

Thus a negative instance allows neither an increase nor
any nonzero absolute difference at most h. This proves all
the reductions. Using even the all-zero tuple of numerals
with d = h always gives different positive lengths, whether
or not P vanishes there. This proves the promise concerning
the least positive gap.

## 5. Sharp boundary for the directed comparison

For inputs through order **three**, existence of an observer
with `j > i` is decidable. Use the relation `i ≥ j` and
the same context lemma. It suffices to ask whether a single
identical argument list gives an increase. The arguments
are now of order at most two. Each has one of finitely
many shapes, projection or constant, and an arbitrary
nonnegative prefix length. Ground arguments are constants
with such a length. Each shape and length is realizable
independently.

For fixed shapes the two output lengths are affine in these
lengths. A long body over these formal arguments follows one
path. Add the prefix of each visited head, including the last
one if constant. Thus their signed difference is positive
somewhere exactly when its constant coefficient is positive
or some variable coefficient is positive. Test the finitely
many shapes. Common successor enforces positivity of both
outputs if necessary. This establishes the boundary for
the directed question. It does not assert an algorithm here
for every gap predicate below that boundary.


## 6. Worked case, failed simplifications and checks

For h = 1 and `P(k) = k − 2` the signed sum is
`−11 + 12k − 3k²`. At the ordinary numeral two with step c
and seed a the F body adds 11 and 12, then one outside.
The G body adds 24, then one outside. The result is (24,25).

Run [adjacent.py](adjacent.py) with Python 3.9.6 and no packages.

```sh
python3 -B experiments/closed_children_overnight/j_five/adjacent.py
```

The checks expand the two terms and evaluate applications.
A small iterative reader avoids recursion on long unary words,
with 200,000 steps per ground test. Short words through length
180 are also checked by [the existing normalizer](../check.py).
A limit raises an error. There are 1,344 direct tests for
four polynomials, including 336 constant steps and 468 other
cases with a dropped seed. Six pure witnesses test gaps
1,2,4. On `2k − 1`, 72 pure observers include passing a
previous partial application as an input of Church type.
These are bounded checks of the ordinary reduction, without
a Lean proof or independent review.

Here are three reasons to keep the construction as stated.
All examples use h = 1, combine like terms and order the
monomial words lexicographically, with the first word
outermost. In each example P has no natural zero.

| Change | P and arguments | Lengths after change | Intact |
|---|---|---|---|
| Remove outer f | `k+1`, N Church one, f constantly a, seed c a | (0,1) | (0,0) |
| Remove common seed checks | `2k−1`, `N s z = s a`, f = c, seed a | (3,13) | (1,1) |
| Omit a block when its initial exponent is zero | `2k−2l−1`, `N₁ s z = c³ z`, N₂ Church zero, f = c, seed a | (9,10) | (15,13) |

Each omission creates a false increase. The last one
even creates adjacent positive lengths. Applying the
positive result for a fixed pair would require a bound on
the **starting length** of a desired gap. A bound on the
minimal *unequal* pairs does not give that information.
