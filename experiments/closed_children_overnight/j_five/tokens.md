# Every row can name just one source

**Draft ordinary theorem for review.** Strengthen the
[two-level search](rows.md) and [before-row lemma](sparse.md).
Both levels now have a single source for the requested value.
A higher head may ask for a return of this source in **at most
one child row**, plus several separate tests that must each
return one *new* local variable. This applies even to inside
requests.

All original global sources together have only as many continuing
paths as there are initial requests. The unbounded part is the
collection of local returns. This does not decide whether the
paths can be bounded.

## 1. Marking a source

Use the same conventions and denotable tables as in
[the input reduction](rows.md#3-removing-nesting-from-the-input).
Inside, erase g everywhere first, since it equals constant b for
inside tests. The auxiliary languages now use

| Level | Names | Hit | Erasure |
|---|---|---|---|
| Before | b, g | g I | replace g by `λf.b` |
| Inside | b, p | p | replace p by b |

Call an assignment dark when written using b alone. Erasure
can only decrease a term. We keep representatives for the input
tuples from section 2 of the reduction. We do not need erasure
to commute with a choice of representatives of a table.

In each initial request independently choose one global parameter
as source. Keep its assignment, and erase the assignments of *all*
other parameters. For any fixed successful witness, tag the
occurrences of g or p in the representatives. Exactly one tag
survives in the successful ground result. Keep its parameter
and erase the others, by substitution in this conversion.
Restoring the erased occurrences only improves the answer.
This proves equivalence after a finite choice. A nonempty request
with no possible source is impossible. The witness itself has
no access to g or p.

An inside row can instead have a **local source**. Then all
global parameters are dark. Exactly one local variable is a
constant hit and all the others are projections or misses.
In a global-source row all locals are projections or misses.
Local sources occur only inside. Ground variables are included
as arity zero. Only projections and misses are needed for dark
locals at both levels, by inspection of their long forms.

## 2. A smaller kind of move

Local and first-order heads act as [before](rows.md#4-the-search-for-a-witness).
A higher global y has arguments of types Bᵢ of order at most
three. On an individual row a move at y may require

* **zero or one continuation** on some argument i, at the
  *same level*. Use the same old assignments, including the
  source, and supply only projections and misses for the leading
  binders of Bᵢ.
* **any subset of the following return tests** on the arguments.
  Move inside and erase the old source. On the leading binders of
  the argument, give exactly one binder the constant hit and
  choose projections or misses on all the others.

Every test is a positive demand. For all rows send the resulting
lists to the appropriate children, as in the original search.
A child on no rows must still be inhabited.

The following finite rule suffices for checking a move. Test its
implication over all tuples of argument values at the row's level.
If all its tests on those arguments hit, then y applied to the
tuple must hit. In this check a return test uses the ordinary
inside value of an argument, shifting it when necessary.
Discard any move failing the implication. If y is dark, also
require a continuation.

In the **actual child** each return test uses the assignments
with the old source erased. A hit there still gives the hit used
in the implication. Inside this follows by monotonicity under
restoration of p. Before, the shift of the old source is already
equal to its erasure inside. This proves soundness. To prove
completeness we must exhibit a move which passes the finite rule
*and* has this stronger property.

## 3. Why these moves suffice

In one successful call of y let the actual arguments be Mᵢ.
At the current row, Mᵢ is a term after old assignments are made.
Let Dᵢ be the same expression with the old source erased. It is
over b alone.

For the return tests take all hits of Dᵢ inside on tuples with
just one constant hit, and otherwise projections and misses.
These tests imply **all** the inside hits of Dᵢ. Indeed replace
each input by its representative projection or constant. If the
result is p, tag each supplied p by its input position. Only
one such position supplies the final p since Dᵢ itself has
none. Erasing all other p's preserves this hit. Applying a
function that passes the resulting one-source test to the
original tuple preserves the hit by monotonicity *inside*.
With zero binders Dᵢ has no inside hit, so this case needs
no tests.

Consider any other tuple Nᵢ meeting these return tests in the
finite rule. At level 1 this gives Dᵢ ≤ Nᵢ immediately. At
level 0 it gives Dᵢ ≤ Nᵢ by the
[erased-argument lemma](sparse.md#1-inside-observations-of-an-erased-argument).
The latter comparison requires the order-three bound. When
checking the actual children all the tests hold by their
construction from Dᵢ.

Now normalize y to a long body with the formal arguments free.
As in the [one-application proof](sparse.md#3-one-test-for-a-surviving-application),
tag all sources separately in y and in each inserted copy of
each Mᵢ. The unique surviving tag either comes from y, in
which case no continuation is needed, or it comes from one
application of an Mⱼ. In the first case erase all Mᵢ to Dᵢ
and then use Dᵢ ≤ Nᵢ at all occurrences. In the second case
restore the full selected copy of Mⱼ with every other copy
and y erased. This is possible because restoration can only
increase a hit. The selected copy receives arguments V over b
and the ground variables z of its surrounding binders.

* Before, this applied subterm must be g I with z left open,
  as proved in the one-application argument.
* Inside, the open normal form of the subterm has head b, p
  or one of z. A b or z head would eliminate every p from
  the whole expression, so the subterm is p.

Take just the test of Mⱼ on V with all z set to b. These
inputs are projections or misses. The test holds on Mⱼ with
the original source. If Nⱼ meets it, the replacement at the
selected application hits on every assignment to z at the
current level. In the before case the old g I imposes no
condition inside. Thus the replacement is valid under the old
binders. Finally restore y and use the comparisons Dᵢ ≤ Nᵢ at
the other copies, including those in V. This proves the
finite implication.

A dark y cannot itself be the origin of the surviving tag, so
it always uses the continuation. This proves completeness of
the extra condition too. A first-order source stops if it
returns a constant hit. If its representative is just a
projection or a miss, it cannot be the sole source of a
successful row. No before or inside term over b alone can
hit at ground type.

## 4. What must be remembered

Every global-source row descends along one path that can end or
continue, with no branching. This applies even to global requests
which started inside. All other rows ask for a return from a
single local column. In particular no move gives birth to a new
global-source row.

On any branch, every local-return row records one of the initial
erased global tuples and a string of projections and misses with
one position marked as the local source. On a continuation the
string is extended. On a return test the old mark, if any, becomes
a miss and a new mark appears in the extension. A row that goes
to a child of a local head keeps its string. Equal rows can be
identified. Their potentially different derivations create no
additional obligation.

For these local returns the difference between an old and a fresh
hit is visible already in the table of an argument. Let c be an
inside argument of order at most three. Test it on a tuple where
exactly one coordinate is a constant hit and all others are
projections or misses. On erasing p **in c**, this test succeeds
exactly when

* the unmodified test succeeds and
* changing just the hit coordinate to a miss in the unmodified
  test makes it fail.

To see this, replace the pin in c and in that coordinate by
distinct ground names. The normalized ground answer is b or
one of these two names. Exactly the answer from the coordinate
has the stated behavior. This also proves uniqueness of the
erased inside table given the original at these types, by the
single-hit reduction in section 3. It does not assume that an
inside hit and a before hit behave alike after a shift.

## 5. Many return tests can be necessary

For k ≥ 1 take `S = o → o`, `C = Sᵏ → o` and `Y = C → o`.
Write I for identity and K for constant functions. For a candidate
c define `Bᵢ(c,z)` to apply c to identities except for `K z` in
position i. Give the before global of type Y the value

```text
λc. g (λx. B₁(c, B₂(c, ... Bₖ(c, x) ... ))).
```

Use the argument `M = λf₁ ... fₖ. f₁ (... (fₖ b) ...)`.
Then every Bᵢ transmits z and the global hits. This is the body
of an order-five example `λy b. y M` with b now supplied as
a parameter.

**Every sufficient move in section 2 met by M needs a return
test for each of the k coordinates.** M on projections and
misses has no before hit. Suppose no test marks coordinate i.
Delete fᵢ from the chain in M. Each required hit survives.
Indeed at i the old operation in those tests is identity or
miss. Deleting identity changes nothing and deleting a miss can
only improve an inside result. Yet the changed argument fails
the global since Bᵢ returns b and every other B transmits its
argument. This contradicts sufficiency. Conversely the k tests
on identity tuples with one marked position suffice. Each
forces `λz.Bᵢ(c,z)` to be identity because only z could supply
the inside pin after substitution. Here c is a before argument.

This is an exact number for the specified move and argument.
The type varies. It gives no lower bound for the smallest
witness to an arbitrary equation with that type.

## 6. Checks and remaining question

With Python 3.9.6 and no packages run

```sh
python3 -B experiments/closed_children_overnight/j_five/rows.py
python3 -B experiments/closed_children_overnight/j_five/tokens.py
```

[The second program](tokens.py) checks the stronger move on
the four before globals of [the example](sparse.md#6-checks)
and four inside globals. It computes 24 pairs of inside and
erased tables at `(o → o → o) → (o → o) → o`. It also checks
the chain and all single omissions for k = 1,2,3,5,8, giving
24 typed examples in two evaluators. These checks do not cover
all possible globals or prove the general claim. Ordinary proof
only, pending review.

The remaining problem is to bound the sequences of applications
that keep the same global sources alive while adding and reusing
local returns. An argument that only counts global sources would
miss the return tests. [A bound using written calls](occurrences.md)
covers a class of supplies and is sharp at one step.
