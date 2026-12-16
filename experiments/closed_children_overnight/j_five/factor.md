# An explicit return bound for unary and ground slots

**Ordinary quantitative result for review at J.** Consider
N prepared requests, of which q are before, starting without
locals. The number of inside requests is arbitrary. Assume
every order-four parameter takes **one** callback and its
slots are unary or ground. Parameters of order at most three
are unrestricted. Let k ≥ 1 bound, for each such callback,
the number of unary slots **plus one if any ground slot is
present**.

For every solvable list there is a derivation in the original
[single-source rules](tokens.md) with at most

```text
N k^N + q (1 + k + ... + k^(N−1))                         (2)
```

simultaneous rows, counting global and local sources together.
Use zero for an empty sum. For k=2 this is less than
`2N 2^N` when N>0. [The reverse-order family](reverse.md)
with N=n+2 forces exactly `2^n+2n−1` local returns and
`2^n+2n` total rows. Thus in this class the exponential
base two is sharp up to a linear factor in N. Counting
inputs by requests, the Nth root of the worst required
peak tends to two for k=2.

**With a stronger rule**, one can instead use at most
`N(kN+1)` local returns plus N global requests. It merges
rows with the same source by taking minima of other local
entries. This explains why even the sharp exponential
example does not require an exponential list in every
algorithm.

The [existing unary-slot proof](unary.md), with its prior
credits to the project's Relay work, already gives a
decision in this class. Here we use its site deletion and
count rows directly. No claim for arbitrary order-five
parameters follows. The [input reduction](rows.md) uses
one atom of order one, arrow order `max(1+domain order,
range order)`, long forms and simultaneous capture-free
substitution modulo αβη. It gives the finite choice of
prepared lists even for repeated and nested unknowns.
Write `J = λg.g (λx.x)`. Before the demand is `g I`,
inside it is p. Use a spare b and the separate pure
inhabitation check as in [the site proof](segments.md#2-mark-one-syntactic-site-per-request).
The row counts are for this search. No additional higher
parameters from the pure filling step are charged to it.

## 1. Where a row can branch along one path

Take a successful long body. In each of the N requests
tag the occurrence of g or p in the final answer by its
written site. Only one such tag survives per request,
so at most N order-four sites contribute. Erase those
names at all other order-four sites. This preserves the
hits by substitution into the tagged conversion. By
[the common replacement lemma](unary.md#2-a-common-replacement)
those erased applications can be improved simultaneously
by calling each callback once, with identities at all
unary slots and b at every ground slot. Contract these
applications in the witness. Neither the identities nor
the spares copy the body. The resulting successful long
body has at most N order-four sites in total. The argument
works on just these N requests, with no need to sample any
other input tuples.

Use the single-source rule on this edited body, with
the initial choice of source at each request made on
the edited answer. At a local or first-order head each
row sends at most one row to a given child. The same
can be achieved at any head of order three, even with
very many arguments.

Indeed each argument there is first-order or ground.
With the old source erased its open result is a single
projection or a miss. In the projection case there is
just one successful fresh test with one hit, giving p
to the projected ground variable. No continuation on
that child is possible. A continuation would hit with
all ground inputs b and the old source present. But
erasing the source cannot turn a fixed ground answer
into a projection. In the miss case no fresh test
passes. Apply [the single-source completeness proof](tokens.md#3-why-these-moves-suffice).
Thus each input row sends at most one row to a given
child, even though other children may also receive tests.

## 2. Prefix tests for a callback

Write S for `o → o`. A callback in section 1 has a list
of slots of types S or o. First consider its inside
value after erasing the old source. It is a word of
unary slots ending at b or a ground slot. Drop repeated
letters after their first readings. For any inside
assignments the first constant in a composition determines
its value, which proves this reduction. If the endpoint
is a ground slot append it as the last letter. The
resulting list σ has length m ≤ k.

For each position j of σ take the single-hit test Tⱼ.
Give earlier letters identity, the current letter a
hit, and all other slots misses. At a ground slot a
hit is p and a miss b. These tests are passed by the
erased callback. They imply **all** its inside hits.
Indeed if a tuple gives such a hit, the first nonidentity
of σ is a hit and all preceding inputs are identities.
This tuple dominates the corresponding Tⱼ.

Therefore, as in [the original proof](tokens.md#3-why-these-moves-suffice),
at most k fresh tests suffice along with at most one
continuation. The same tests work at a before move
because [the erased-argument lemma](sparse.md#1-inside-observations-of-an-erased-argument)
lifts the inside inclusion for an erased callback.
In particular each before row at an order-four head
sends at most k+1 rows. If the head itself supplies
the surviving hit, it needs no continuation and at most
k rows suffice at either level.

## 3. A saving inside

Suppose instead that an **inside** hit comes from the
callback. By the tagging argument the application with
the **head** erased and the actual callback retained
hits. This also covers every local return, on which the
head is dark already. By the common replacement lemma
the callback hits on identities and ground misses.
Hence its inside word has endpoint p. Write σ for the
reduced unary word of length m. Erasing the old source
in this callback preserves this word with endpoint b.

Take as continuation the identities on σ and misses
everywhere else. Take the fresh tests T₁,...,Tₘ₋₁,
none if m ≤ 1. This uses at most max(1,m) ≤ k rows.
The actual callback meets the continuation, and meets
the fresh tests after erasure.

For sufficiency let another inside callback meet the
tests. The continuation forces endpoint p and use only
of the unary letters of σ. The reduced word must be
a prefix of σ. At a first difference j there would be
a later letter in place of σⱼ and j<m, making Tⱼ
fail. A prefix with endpoint p dominates the full word
with endpoint p. On any tuple where the latter hits,
the prefix either reaches that same hit or ends sooner
at p. The erased head therefore hits, and restoration
gives the required implication. This proves the saving.
It does not assert that one can use this saving before.

## 4. Counting and terminating

Let a path in the syntax have crossed d order-four heads.
Between these heads the number of rows does not increase.
At any cut there are at most q before rows, since a row
can send at most one before continuation, and an inside
row cannot move back. Thus the number of rows after
another such head is bounded by k times the previous
number plus q. Starting at N and using d ≤ N gives (2).
All these choices are simultaneous on the same edited
body. At each node every row gets a sufficient menu met
by the actual subterms. A previous choice for another
row creates no conflict.

This is a computable sufficient bound on the original
rules, including the inside-only cuts. With this bound
one may use [finite column identification and least
closure](rows.md#5-what-bound-would-suffice). For a
fixed input with nesting, compute (2) for every prepared
list, taking the maximum if one bound is wanted. The
lower example concerns the specified starting requests.

## 5. An exact stronger rule for unary locals

At a ground cut where all local variables are unary or
ground, group local returns by **erased global tuple**
and **marked local variable**. In each group retain one
row with that mark. At every other variable use the
pointwise minimum of the entries of the group. Thus a
unary position is I only if every entry there was I.
Otherwise it is Z. Unmarked ground variables are b.

This is exact on **every candidate body**. Supply the
erased globals and leave the local variables free.
The long normal form is a word of local unary variables
ending at b or a local ground variable. The fixed mark
is required somewhere, and every preceding letter has
to be identity. That is precisely the test at the
minimum. This also proves that at most one different
**ground** mark per erased tuple can be required on a
successful cut. Two such marks would force different
endpoints of the very same word.

Apply this rule after every move, discarding an impossible
ground-mark conflict. On the edited successful syntax
each path has introduced at most kN unary variables.
All other binders have ground type. There are at most
N original erased global tuples and N continuing global
sources. This proves the second bound. The stronger rule
preserves a fixed solution when descending and validates
every original test on reconstruction. Thus the finite
column argument applies to this search as well. The
uncompressed intermediate lists in a step can be built
from the finite menus before applying the bound to the
result.

The argument for taking minima needs only the condition
on the **current locals**, independently of the global
types. The count of unary variables used above needs the
site argument. A binary local that can project to either
child invalidates the simple word calculation.

For example let a binary local select left on one row
and right on another. Both rows mark the same ground x.
Applying the local to x,x works on both. Replacing the
two different projections by a miss loses this very
solution.

## 6. Bounded checks

Use Python 3.9.6 from the repository root.

```sh
python3 -B experiments/closed_children_overnight/j_five/factor.py
python3 -B experiments/closed_children_overnight/j_five/reverse.py
```

[The prefix checks](factor.py) make 9,766 comparisons
between a callback and another one passing its indicated
tests. Seven choices of unary and ground arities include
five unary slots and a mixed case with four unary and
two ground slots. For four unary and two ground locals,
149,760 comparisons test the minimum rule on pairs of
rows. [The second script](reverse.py) checks the lower
examples and the effect of row domination.

These are bounded checks. The argument uses the existing
erased-argument and common replacement lemmas for before
applications. The quantitative bounds await review and
are not Lean results.
