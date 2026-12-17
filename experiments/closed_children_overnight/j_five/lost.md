# Opposite reads can disappear before the first decrease

**Limit of a proof method.** With four fixed before requests,
a solution can lose arbitrarily many distinct older conflicts
on the way to the [first decrease](older.md#stop-at-the-first-loss).
No move of a proper subset is possible at any cut on the
way. The head at the decrease need have no such conflicts
at all. This tests the role of (L) in that proof.

The requests have a short solution. There is no lower
bound here on the best answer to the list. In a [stronger
test](mirrors.md), changing all the side arguments at once
still leaves the large count if the rest of the term is fixed.

Ordinary proof for [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).
The [checks](lost.py) are bounded. Work in long forms up
to αβη with simultaneous capture-free substitution and
one atom o of order one. Use the [two levels](rows.md)
and [the conventions on spares and open terms](uniform.md#1-scope-and-the-spare).

## 1. Four requests

Put `K v = λz.v` for fresh z, `I = λx.x`, `Z = K b`,
`D = K Z`, and write L,R for the binary projections. Use

```text
S = o → o      P = o → o → o      G = S → o      C = P → S → o
s : C → o      y : G → P → o      e : S → S → o .
```

The orders of S,P,G,C are 2,2,3,3. Those of s,y,e
are 4,4,3. The unknown abstracting over s,y,e and a
ground spare b has order five. Each request gives
supplies over b and `g : G` and asks for g I. For
`J = λg.g I` of order four, the four tests can be
[packed into one equation](../../../research/fixed_target/child.md#many-tests-one-equation)
using four occurrences of the same unknown.

```text
        s k                    y k v                 e u h
a       k L Z                  k (λx.v x b)          g h
c       k D (K (k R I))        k (λx.v b x)          u (g h)
t       k D I                  k Z                   g u
w       k D Z                  k Z                   g I .
```

For any n ≥ 1 bind n pairs `xᵢ : P, uᵢ : S` using s.
Then bind n unary functions hᵢ using y. Write a product
of unary functions for composition in the displayed
order, leftmost on the outside. Use the following body.

```text
s (λx₁ u₁. ... s (λxₙ uₙ.
  y (λh₁. ... y (λhₙ. e (u₁ ... uₙ) (h₁ ... hₙ)) vₙ ... ) v₁
) ... )                          vᵢ = λl r.xᵢ l r .
```

Here and below the application of either product to z
ends in z, so for example the first argument of e is
`λz.u₁ (… (uₙ z))`. Use distinct binders. At a cut
after i calls of s and j calls of y the older slots
have these quiet assignments, in as many copies as
have been bound.

```text
        x     u     h
a       L     Z     I
c       R     I     I
t       D     I     Z
w       D     Z     Z .
```

Every such suffix gives the requested answer on all
four rows. For c, on first entering a remaining s call
its u slot ignores everything below it in the product
and goes back into the callback with R and I. The next
call then does the same. This repeats until all x are
R and all u are I. Every `vᵢ b z` now reduces to z.
For a the left projections give `vᵢ z b = z`. For t the
first product is the identity, and w needs neither.

### The actual descent

At each s or y the only source of g is in the continuing
argument. Thus all four before requests continue there.
The [quiet path](older.md#quiet-continuations) is forced
after removing unused projections. For a,c the x of a
new pair is needed by its own v in the second product.
For c,t its u is needed in the first product. At y the
new h is needed on a,c only. This gives the table above.
For existence one can take all positive shifted tests of
the actual arguments along with the trimmed continuation.
The [sparse move lemma](sparse.md#2-the-finite-menu) and
trimming give sufficiency. All further inside tests are
met by construction. Section 2 excludes an earlier move.
At e every request can drop its before continuation.

Mark the v applications inside the displayed abstractions
by fresh unary tags. At the cut after all s and j calls
of y the words under g on a and c are both

```text
tagⱼ₊₁ ... tagₙ .
```

The x heads there are the same written sites with
opposite choices. Each y step loses one such conflict.
At e none remain. With this tail, replacing the side
argument of a remaining y by D leaves the g head on
a,c but kills its argument. The quiet callback at I
is unchanged and still succeeds. This is precisely a
failure of (L) for the two eligible requests. Already
the isolated callback `λh.g h` exhibits this failure.
If the tail changes one must check the reads anew.

## 2. No earlier move

Use the [moving rule](older.md#moving-a-set-of-sites).
We exclude even its B component. For any nonempty
proper subset A of the four rows, B would need to
give g I outside A with a new unary f set to Z.
On A erase g to `λv.b`, set f to `K p` for a fresh
pin p, and require p. Keep all older assignments from
the table. Other inside tests can be ignored for this
impossibility proof. This applies also at the very
first cut with no older slots.

* If w belongs to A, on the erased w all supplies
  except f are below those on every other erased row.
  In particular `k D Z` is below the other three s
  applications and `k Z` is below the other y
  applications. These comparisons just replace b by
  other terms at ground and use monotonicity. So B
  also gives p on each other erased row with f set
  to `K p`. Restoring g preserves the literal result p.
  A missing g could only have produced b on erasure.
  Substituting b for p contradicts a request outside A.
* Suppose w is outside A. Its only g comes from the
  constant result of e. Replace e there by a function
  always returning a fresh ground name z. With f set
  to Z the answer must be z. This follows by normalizing
  with z free, since substituting g I for z gives g I.
  With f set to `K p` it still gives z, as substituting
  b for p gives z. With this same replacement for e,
  the erased a,t also give z. Indeed, first use f set
  to Z, apply the previous comparison with z as pin,
  then restore p. On both of these rows erasing the
  actual e gives the constant result b. Set z to b.
  Neither row can belong to A.

It remains to exclude `A = {c}`. Use the actual t and
erased c. On the left interpret ground by `{0,green,pin}`,
b by 0 and g by the function giving green exactly
on h with `h(pin) = pin`, otherwise 0. On the right
use `{0,pin}` with b at 0 and p at pin. Take full
function sets at arrows. Relate ground values when
at least one is 0. Relate functions if they take
related inputs to related results. Induction on terms
preserves the relation. All available variables have
related values.

* Older pairs are (D,R), (I,I) and (Z,I).
  The new pair is (Z,K p). Ground b is related to b.
* The y inputs to the two related callbacks are
  related because Z relates to every unary function.
* At e, if `g u` on the left is nonzero, then u
  sends pin to pin. Its mate sends 0 to 0, as pin
  relates to 0. The erased right e returns this 0.
* At s, if `kₜ D I` is nonzero, then `k_c R I` is
  zero since (D,R) and (I,I) are related. Thus
  `K (k_c R I)` is related to I on the left, so
  `k_c D (K (k_c R I))` is zero as well.

The required results green and pin are unrelated.
Hence no such B exists. The same reasoning works if
e takes extra arguments ignored on these four rows.
It makes no assumption about the syntax or size of B.

## 3. Changing the side arguments

At the cut after all s calls, leave the y calls and
the terminal e with its two products fixed. Allow
arbitrary long vᵢ in scope, including all earlier h's
and all globals. Require success on all four rows.
Then **each vᵢ contains a written use of an older x
read both on a and c with opposite directions.**

In fact, the resulting h's on a and c must all be I.
Over b and g a unary long form either returns its
argument or has head b or g. A composition returning
its fresh variable must use only identities. Thus in
vᵢ every earlier h may first be set to I. With two
fresh ground names as inputs, vᵢ must return the
first on a and the second on c, by the same head
argument. These results persist on erasing g.

For the shared occurrence use the [ground
relation](silent.md#3-no-ground-selector-on-the-first-two-inputs).
On both sides use 0 and two different nonzero values
for the two names. Relate results when at least one
is zero or they agree. Lift at arrows as before.
All inputs except the older x's are related.

* At s, L is related to D, and Z to the constant
  function supplied on c.
* At y, on related z,z′, the pairs of arguments
  `(z,b)` and `(b,z′)` are related componentwise.
* Erased e on a gives b. The earlier h's are I,
  and older u's are Z and I respectively.

If no written use were shared, give each written x
head a different variable. On each reading set the
unread ones to D. This preserves its result by the
[unary tag argument](older.md#2-which-readings-have-to-be-followed).
Now every such pair is related, since on at least
one side it is D. The two different nonzero answers
are impossible. The shared read also occurs under g
in the original composition. Passing b at the unused
input cannot hide a tag on the path to the other
input. Restoring g and expanding the earlier identities
preserve that path. Mark only this site first, then
restore all marks by the same substitution argument.

Thus the count of **sites** is unbounded under these
changes. Their x names need not be distinct. Taking
`vᵢ = x₁` throughout already works on the cut. The
whole four-request problem has the solution `e I I`.
To force different names under side changes takes
[additional inside tests](mirrors.md).

## 4. Checks

From the repository root run

```sh
python3 -B experiments/closed_children_overnight/j_five/lost.py
```

Through n = 6 the [script](lost.py) checks both choices
of the v's at every displayed cut. It checks 384 tag
words, 384 unmarked rows, 448 individual deletions
and 12 packed products. The reuse control uses the
same given assignments, without asserting these are
the trimmed choices in a new derivation. It also
checks 12 isolated applications, the short answer
and its product, and finite components of both
relations. The induction over terms is mathematical.
