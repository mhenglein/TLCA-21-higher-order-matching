# Three inside tuples defeat substitution of unary words

**Draft ordinary limit and repair on an example.** For one
before request and two other inside tuples, [three inside
tests suffice](one.md). The reduction leaves the body in
place except for replacing unary operations by other unary
words. With **three** other inside tuples, this kind of
reduction can require exactly **2k−2** inside tests on a
family of cuts with 2k inside rows, for every k ≥ 3. Allow
one separate replacement even for every written use.

All the examples are solvable. Changing the body more freely
allows **three** inside tests for every k. This is a lower
bound on a method of compression at a cut, not on minimum
solutions or on the existence of a computable bound.

## 1. A fixed set of supplies

Use one atom o of order one, αβη equality and the
[before and inside conventions](one.md#1-the-cut).
Use I for identity, L and R for first and second projections.

```text
S = o → o                        P = o → o → o        order 2
C = P → P → P → o → o            D = S → o → o        order 3
Y = C → o                                                order 4
X : Y → D → Sᵏ → o                                      order 5
```

The two globals are y and r. In every test `r f z = f z`.
Here are the values for y.

```text
q c = g (λx. c L L L x)          before, want g I
A c = c L L R b                  inside, want p
B c = c L R L b                  inside, want p
C′ c = c R L L b                 inside, want p
```

Write A,B,C′ for three tracks. Label positions i from
1 to k with the following periodic pairs of tracks.

```text
E₁ = AB      E₂ = AC′      E₃ = BC′      Eᵢ₊₃ = Eᵢ
```

Let Wₜ be the increasing list of indices whose pairs
contain t. The remaining parameters xᵢ are unary locals.
Give them all I at q. For each t and each i in Wₜ make
one inside row as follows.

* At earlier positions of Wₜ give I.
* At i give constant p.
* Everywhere else give constant b.

These rows have just one local hit each. They can also
be read as actual tests on X with first-order parameters,
and combined by the [J product](../../../research/fixed_target/child.md).
In particular the claims here do not require all such
lists to be forced in a minimum solution of a smaller input.

There is no split of [the indicated kind](one.md#2-permitted-splits-and-the-erased-tuple).
Each xᵢ has a miss on the omitted track. With r evaluated,
on the erased q a query over globals returning one of two
holes has to use that hole at the head, since y is constantly
b. It therefore makes the same choice on the other tracks.

## 2. A term that uses shared positions

Take the following long body, with variables bound as above.
The three f parameters correspond in order to AB, AC′, BC′.

```text
M  = y (λf₁ f₂ f₃ z. M₁)
Mᵢ = r (λv. fⱼ (xᵢ v) v) Mᵢ₊₁            j = 1 + ((i−1) mod 3)
Mₖ₊₁ = z.
```

At q every operation transmits its input. On an inside
track the resulting word is Wₜ on b. The first marked
variable gives p. Each xᵢ occurs **once** in the body,
and its application appears on two different tracks
after the supplies have been substituted. Using r avoids
copying the rest of the syntax into both branches.

## 3. The class of reductions

Replace xᵢ in the displayed body by any finite word over
new unary variables, including the empty word. The word
may differ for every i. Keep the rest of M unchanged.
Keep q with the new variables all identity. Replace the
inside rows by a list of new inside tests on those variables
using the same three global tuples. Each entry can be a
hit, a miss or identity. Require the new term to pass.

Give every new variable a common implementation in the old
context with b available. Require identity on q. Associate
every old row to one of the new tests of the same track and
require the implemented entries on that row to dominate
the entries of the test in the inside order. In particular
a hit may serve in place of identity. This suffices for
reconstruction by simultaneous substitution.

The implementations need not be supplied as words. With r
evaluated, normalize one implementation applied to a fresh
ground input, leaving y and the x free. Its form must be
a word of x's ending at that input. Indeed the only other
possible endpoints are b or a y head. The first fails
identity on q and the second produces g there, also unable
to give the input back. Thus every implementation is such a
word simultaneously on all tracks. This also explains why
allowing probes here does not remove the obstruction.

## 4. Lower bound

Process the replacement words at positions 1 through k,
one new unary letter at a time. Reading a new letter at a
position emits its implementation word of old letters on
**both tracks of that position**, and nothing on the third
one. These emissions in order give the three reconstructed
words. By soundness they solve the old inside tests.

On track t, up through the first occurrence of its last
required letter, first occurrences must be **exactly Wₜ
in order**. For the row at i, the only hit is i and the
only other non-misses are the prescribed earlier letters.
Thus i must occur and every letter before the first i is
among the earlier ones. After the last required letter
there is no constraint on that track.

The following observation is useful. Up to and including
the first appearance of old index k−1, every new old index
j is first emitted on **both tracks of Eⱼ at once** and
in increasing order. It is emitted by a new letter
whose implementation cannot contain, before j, an index
outside either of these tracks.

To prove this, suppose all indices before j have been
introduced in the stated manner. For j ≤ k−1 every track
is still unfinished, since the last two pairs cover all
three. The two tracks in Eⱼ are waiting for j. The third
is waiting for j+1. An emission introducing any new
index has to agree with the next required letter on
both of its tracks. An earlier index absent from one of
them would already be forbidden there. So the only
possibility is j on Eⱼ. This induction works **within**
the emission of one new letter too. In particular for
j < k−1 its emission cannot also introduce j+1 because
the pair would have to change.

Take i and the next required index j on the same track t.
Suppose j ≤ k−1. The pairs Eᵢ and Eⱼ are different,
since successive positions of one track are one or two
apart. At the new letter first emitting j, the other track
of Eⱼ excludes i. Its implementation therefore cannot
contain i before j. On the old row at i that new letter
is a **miss**. At j the old row misses and no earlier
letter of that implementation could give a hit.

If one new test served the old row at i and also a later
one on t, take the first hit in that test along the
replacement words. There must be one since the endpoint
is b. The hit must come **strictly before** the new
letter just shown to miss on the row at i. Otherwise
that miss would have to dominate identity or a hit.
But no implementation before the letter introducing j
could yet give the later old row its required hit. This
is a contradiction.

Thus a test can only combine the last two rows of a track
whose final index is k. At most two tracks allow this.
There are 2k rows, so at least 2k−2 tests are needed.

## 5. Attainment and a different term

For attainment rename xᵢ to uᵢ, giving uᵢ the implementation
xᵢ except in the last two positions. Write i = k−2,
j = k−1. Use composition in outside-to-inside order.

```text
uⱼ = xⱼ ∘ xₖ          uₖ = xᵢ ∘ xₖ
```

The three final pair labels are all different. On the
track shared by Eⱼ and Eₖ use a single test hitting at
uⱼ for both j and k. On the track shared by Eᵢ and Eₖ
use a single test hitting at uₖ for both i and k. On
the latter track the old row at i supplies a hit at
uᵢ in place of the requested identity, which is permitted.
On the third track keep separate tests for i and j.
Elsewhere keep the original tests. Here a test hitting at
uᵣ assigns identity to all its earlier track letters and
misses elsewhere. Every required identity and hit follows
from the definitions. This gives exactly 2k−2.

**Changing the body.** One can instead use three fresh
unary variables a,d,e with their own track words W as
implementations. Take the body

```text
y (λf₁ f₂ f₃ z. f₁ (f₂ (a z) (d z)) (e z)).
```

It gives identity under g at q. At A,B,C′ respectively
it selects a,d,e on b. Three new tests, giving just the
selected variable a hit and all others misses, suffice.
This new body is outside section 3. In the displayed family
it can distinguish the two tracks previously sharing a
position by asking another question in the same scope.
The example gives no general procedure for finding such
alternative questions.

## 6. Checks

From the repository root, with Python 3.9.6, run

```sh
python3 -B experiments/closed_children_overnight/j_five/triangle.py
```

[The program](triangle.py) also solves a relaxed finite problem.
A step can address **any** pair of tracks in any order, with
its own word of old variables. Each still pending row on
those tracks must have no miss at the step. Pay one test on
a chosen track to discharge all its current hits. Any other
hits may wait. These steps include the possibilities of every
certificate of section 3. Take a step at each occurrence of a
new letter, paying on each track having a prescribed first
hit there. Earlier projections exclude misses on pending rows.
Extra hits can be discharged at that step if it is paid for.
Steps eliminating nothing can be omitted. A word with repeated
old letters has the action of their first occurrences.

The check minimizes the cost by recursion over the remaining
row set. At k = 3,4,5,6 the minima are 4,6,8,10. At
k = 3,4,6,9 it checks the original term, both reconstructions,
the new tests, a negative change for each original inside row
and the dominance certificates. There are 276 typed evaluations
using both the long normalizer and the finite interpretation,
and twelve product checks by normalization. These are bounded
controls. The proof of the formula for all k is an ordinary
argument pending independent review and Lean verification.
