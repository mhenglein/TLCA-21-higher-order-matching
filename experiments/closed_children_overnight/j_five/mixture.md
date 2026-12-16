# Two ways to reuse the same call at J

**Ordinary bound for review, at order five.** Different requests
on one unknown may use different proofs that a saved block of
local variables can be reused. One proof keeps a common path for
each group of rows. The other permits **arbitrary disagreements**
within the group, but requires a finite test of the supplied
function. They use the same term at every repetition.

For example, write `L,R` for left and right, `I` for identity
and `K x` for a constant function at x. The two supplies

```text
A c = c L (K (c R (K b)))
B c = c (K (K b)) (K (c L I))
```

can occur together at the same parameter, with any number of
requests of either kind. Here b is the spare. A can require a
change of branch in [every sufficient move](ray.md#7-boundary-and-checks).
B can require an initial test at which the binary function
is completely unavailable. The [worked example](#6-two-calls-and-four-requests)
uses both. A calculation that simply keeps one of the two
unary functions can lose the answer.

This builds on [two levels and preparation](rows.md),
[the sparse rule](sparse.md), [combining two calls](merge.md),
[the path argument](ray.md) and [bounded promotion](promote.md).
The new parts are taking one common path **without an extra call**
on the first kind of input, using the two unary functions in
the other order, and mixing the rules. The decision step still
uses the [word calculation](colours.md) and its
[interval proof](common.md). This is a sufficient condition.
The general bound at J is open here. There is no Lean check
or independent review of this draft.

## 1. Statement

Use pure simply typed terms on one atom o of order one.
Arrow order is `max(1 + domain order, range order)`. Use long
normal forms, αβη equality and simultaneous substitution
avoiding capture. Let `S = o → o`, `g : S → o` and
`J = λg.g (λx.x)`, of order four. Unknowns have order
at most five. Work with one prepared list for one unknown,
keeping all its leading parameters as globals. Use the
[open and pure conventions](rows.md#1-terms-and-levels)
for the spare b. Solutions have no direct access to g
or the pin p.

A before request gives globals over b,g and asks for `g I`.
Its **dark** tuple replaces g by `λv.b`. An inside request
gives globals over b,p and asks for p. One may convert
an initial inside request to a before request by replacing
p by `g I`. Indeed the original ground normal form there is
b or p. Substitution in the conversion gives b or `g I`,
respectively. This changes the proof obligations, without
changing which bodies solve the list. Any initial inside
request left unchanged must pass the inside part of rule 2 below on its
actual input. At later steps inside rows keep their inside
status. Write q and r for the resulting before and inside
counts.

At every global of order four with a slot of arity at least
two, assume the type

```text
C → o          C = B₁ → ... → Bₖ → o          Bᵢ = oˢⁱ → o .
```

Here a slot is a leading variable of a callback and its arity
sᵢ counts ground arguments. Lower orders are unrestricted.
An order-four global taking several callbacks with **only**
unary and ground slots also needs no test.

For each before request choose **one** of the two rules
below for its entire dark tuple. At every indicated
single-callback global y require the corresponding test
on its dark supply Y. Different requests may make independent
choices. In particular a tuple using the second rule need
have no common pattern of directions on its shifted tests.

1. **Path.** At each successful before application `Y c`
   there is a sufficient sparse move met by c with no
   different projections at a common slot between its
   continuing test and any shifted test. This is the
   [before condition](ray.md).
2. **Reuse on all rows.** Apply the two finite tests of
   section 2. There is no condition on which projections
   agree.

A constant dark supply returning b passes both rules
vacuously. All the tests use only
[computable denotable values](rows.md#2-computing-the-finite-data)
at the indicated types. If every request passes, there is a
computable sufficient bound on simultaneous local returns
and a decision for the prepared list. For a nested input use
the [finite alternatives](rows.md#3-removing-nesting-from-the-input).
One solved alternative suffices. A failed condition does not
reject an alternative.

## 2. The combination and the second rule

Inside a slot can be a constant miss D, a constant hit H or
a projection. A quiet assignment has only misses and
projections. The [sparse rule](sparse.md) for a successful
before application of a dark Y uses one quiet test δ before
and a list of inside tests on its callback c, with g erased.
A continuation is needed since Y cannot supply g. On an
inside callback a list is **sufficient** for Y when any
denotable callback passing the list makes Y hit. A callback
passes a test by giving p there.

At a repeat, take saved slots F and fresh slots f. Their
entries on an inside row are α and β. At arity s ≥ 2 use

```text
vⱼ = λz.f W ... W z W ... W                 (z in position j)
x  = λz₁ ... zₛ.F (v₁ z₁) ... (vₛ zₛ).
```

Here W denotes a ground answer for the original inside requests
on the child at this step. It will be constructed separately.
The effect at this slot is

```text
m(D,v) = D                         m(H,v) = H
m(Πⱼ,D) = D                        m(Πⱼ,H) = H
m(Πⱼ,Πⱼ) = Πⱼ                      m(Πⱼ,Πₖ) = H if j ≠ k.
```

For a **unary** use `λz.f (F z)`, with f outside. This gives
`m(βᵢ,αᵢ)`, in the opposite order to a branching slot. For a
ground slot take the fresh value. Call the resulting vector
μ(α,β). On two copies of a quiet δ the implementation gives
δ regardless of W, including on shifting. No arity above
one is needed among the **fresh** parameters for the
recursive body. At a branching slot only the unary vⱼ
need to remain available.

For each inside callback c write P(c) for all its positive
tests. Form the finite set R of all saved vectors α such that
for **every** inside c with `Y c` successful,

```text
{ β in P(c) | μ(α,β) in P(c) }   is sufficient for Y.
```

The second rule on a before request asks for both of the
following. For an unconverted initial inside request use
only the first bullet with its actual inside supply Y.

* At every such c, `R ∩ P(c)` is sufficient for Y.
* At every successful before application select a sufficient
  sparse move met by the argument with δ and all its shifted
  tests in R. Read a quiet δ as an inside vector here.

Thus on the first occurrence we can store an actual vector
in R on each existing inside row and each new shift. Any
row born on a later shift keeps the stored quiet vector,
also in R. On a repeat the displayed test gives sufficient
fresh choices on every existing inside row. There is no
hypothesis about the current c agreeing with the earlier
one.

A new shift **at** a repeat has saved δ. Its original
shifted test β still works after combination, whether or
not the before δ and β agree. Normalize the original
callback on the before data leaving its slots free. On the
inside reading replace every g head by b. Follow the before
path up to its first g. Wherever β has so far followed the
path the before slot must project. At such a slot the
combined value gives a hit on a hit of β or a different
projection of β. Otherwise it follows the same projection,
since β cannot miss. A ground slot cannot be reached before.
The inside hit or departure must come before the erased g.
This proves the assertion. The two unary orders have the
same effect here because the before entry at a reached
unary is identity.


## 3. A path shared by compatible rows

In this section Y passes the first rule. An inside callback
is a tree with slots as heads and b,p as additional leaves.
Repeated visits to a slot on one path can use the projection
already taken. A constant there would have stopped at its
first visit. This gives the same inside table and bounds the
reduced height by the number of slots. Apply the same
reduction to a before tree **above** its first g on each
branch. Only quiet before readings up to g and inside
readings of the erasure are used in the argument.

A path ρ is a sequence of distinct slots with a chosen
projection at each. Write `Bρ(z)` for the callback following
that path to a ground z and returning b off the path.
Call the path successful if `Y(Bρ(z)) = z` for a fresh z.
All prefixes are successful too. Indeed testing with z = p
suffices since Y is dark, and taking a prefix only improves
that inside test.

Let τ give exactly the projections of ρ and misses elsewhere.
At position i let Sᵢ give the earlier projections, H at i,
misses elsewhere. Put

```text
V(ρ) = {τ} ∪ {Sᵢ | i in ρ}.
```

These are precisely the minimal positive tests of `Bρ(p)`.
Thus V is sufficient on a successful path by monotonicity.

**First, a before row.** Take its move in rule 1 and follow
δ up to the first g in the original c to get ρ. On the
erasure each shifted test must hit before this g. It cannot
leave the path by another projection. So it dominates one
Sᵢ and c itself passes all Sᵢ. Replace its shift list by
all Sᵢ. This preserves sufficiency, with the same δ.
The before callback `Bρ(g I)` also passes the modified move.
In the open result with z free only z can yield `g I`.
Hence ρ is successful. Retain the whole δ as it may have
additional projections needed under g.

**Next, a single inside row.** If c makes Y hit, replace
every leaf p in c by `g I`. Since Y is dark this gives
a successful before application. The preceding argument
gives a successful path to a p leaf of c.

**A group.** Suppose several successful inside callbacks
are prunings of one common slot tree. At any vertex one
can cut the tree to b or p. A terminal leaf can also be
b or p. The reduction of repeated slots can be done
on the common tree and carried through the prunings.
Choose the successful paths just obtained. They are
pairwise comparable by prefix. Otherwise, for two
diverging paths write the callback with both paths,
placing independent ground names z and w at their
ends and b elsewhere. With w set to b the output must
be z. With z set to b it must be w. No single normal
form over b,z,w can have these two properties.

Consequently **one longest path** ρ works for the
whole nonempty group. The shorter successful paths
already ended at p, so every c passes V(ρ). This
argument does not use an extra outer call.

**A group tied to a before row a.** Require identical
dark globals and no projection disagreement on older
variables within the group or with a. Use the before
path ρ itself. Indeed normalize the before argument
leaving the older locals and fresh slots free. If there
are fixed implementations, use the original variables
at this point, as in section 4. Read the older locals
using a, and the fresh slots by δ. On a shifted inside
reading each reached older local either takes the same
projection or stops at a constant. On the fresh choices
of ρ, an older miss or reaching the erased g would
make the inside tree end in b after a prefix σ of ρ.
This is impossible. Even the tree following σ to b and
returning p on every departure fails. To see it, the
successful open identity for σ survives replacing its
off-path b's by independent names. It must still return
the terminal z because setting the other names to b
selected z. Set z to b and the other names to p. Now
use inside monotonicity. Thus the inside tree stops at
p along ρ, so again passes V(ρ).

**Reuse.** On two members of V(ρ), μ gives at least the
earlier stopping test, ordering τ last. Up to that stop
both entries are the same projections. At the stop one
is H and the other is H or projects. The unary order
does not change this. Likewise combining δ with a test
of V gives at least that test. Only the projections of
ρ can occur in the combined vectors from V, also when
δ is the saved vector. For an immediate shift combine
δ with Sᵢ. We may use the earlier stopping test itself
as the promised entry in every case.

## 4. Descent with bounded storage

Use the [representation at a cut](ray.md#4-the-invariant-at-a-cut).
Descend the original successful body. Keep the entries
at its **written** variables on which it succeeds, and
provide terms for those variables using the slots actually
saved and unary parameters. The implementations must
dominate the promised entries on every row, including on
shifting a before row. The [order of observations](rows.md#1-terms-and-levels)
then justifies the replacement in every context. Internal
uses of a variable and copies of the same callback need
no separate assumption.

Start with one label per request, including the r original
inside rows using rule 2.
Use sparse moves. An inside row always keeps its label and
inside globals, including on later uses of a global.
On inside descents retain **all** older entries.
A shift starts an inside row with the before row's label,
dark globals and shifted older entries. In particular
the saved quiet entries are unchanged. Labels can be
kept separate even with identical dark tuples.

Along a syntax path use intervals on which the surviving
before set Q does not change. During such an interval
the labels using rule 2 need no grouping. For rule 1 take
the following groups.

* At the start partition the existing rows by label and
  compatible written projections, preserving previous
  distinctions as needed. No pair in one group gives two
  different projections at the same variable.
* Reserve an empty group for shifts from each a in Q
  using rule 1. Maintain compatibility there also with a.
  Each new shift of that label in the interval goes there.

At lower heads or globals with only ground and unary
slots use ordinary moves. Give a ground slot as a constant
unary applied to b, as in [the unary reduction](colours.md).
No conflicting projections are introduced. A local
application of a written variable uses its implementation
on the transformed children. A strict decrease of Q ends
the interval on that child.

At the indicated single-callback head y try the actual
before callback against the dark Y on each surviving
request. If it fails there, the surviving g must have
come from y itself. Otherwise erasing g at y would
preserve the tagged conversion. The
[sparse construction](sparse.md#2-the-finite-menu)
therefore permits that request to stop with only inside
demands. If any request stops, use an ordinary step,
keeping the whole fresh block and starting a new interval.
Otherwise work with dark Y throughout and restore by
monotonicity. All Q continue in one child.

For each rule 2 label choose the tests of section 2.
For rule 1 choose the before data of section 3 and a
path for each other nonempty group there. The hypothesis
on prunings holds. Supply the common dark globals in the
original argument with the old variables and slots free.
Each old variable has at most one projecting direction
in the group. Follow it where available, or end the tree
where there is none. Actual assignments only cut this
tree at constants. For the reserved groups include the
associated before assignment in comparing directions.

Record the head, Q, before moves and paths, including
one path per numbered ordinary group and an absence
sign for an empty one. This is finite data.

* **First use in the interval.** Keep the new block at its
  actual arities. For rule 2 use the chosen vectors in R.
  For rule 1 send the indicated δ and shifts, and V(ρ) on
  the existing rows. These are genuine successful tests
  of the original child. They preserve the required
  compatibility for rule 1.
* **Repeat.** Use the original before choices again,
  with the equal saved δ on each before row. On a
  rule 2 row already inside the saved test is in R,
  including if the shift occurred after storage. Use
  the sufficient β list of section 2. On a rule 1 row
  already inside the saved vector is in its recorded V
  or is δ of its origin. Use V as the fresh list.
  Ordinary groups cannot acquire new rows from other
  groups. An empty reserved group at storage may later
  acquire rows, all carrying the δ stored on their
  origin. Use the immediate shift comparisons of sections
  2 and 3 on rows born now.

At a repeat every selected fresh inside test is met by the
original child with the old written entries. Solve just
these original inside requests using the implementations
of the older variables and the actual fresh slots. An
answer exists by that very child. The [inside construction](cuts.md#2-a-finite-obstruction)
based on Padovani's cellularization supplies an answer
independently, with [bounded shape apart from older
words](colours.md#3-a-finite-list-of-operations-for-the-syntax).
This is the auxiliary W used in section 2. On the selected
inside tests the combinations now have exactly the required
effect or better. The original child succeeds on the
combined promises by sections 2 and 3. On before tests
the selected unary probes pass regardless of W. Thus we
can proceed to the proper subterm with **only unary**
additional parameters. For rule 1 the written entries
remain compatible even if the physical values are
stronger. There is no analogous compatibility requirement
for rule 2. When Q is empty, finish directly by inside
synthesis.


## 5. Computable count

Take B to be at least one and at least the number of
inside assignments to any one fresh block, for example
the maximum of the products of `s+2` over its arities.
After i strict decreases of Q allow at most cᵢ ordinary
groups, where

```text
c₀ = 0                 cᵢ₊₁ = B (cᵢ + 2q).
```

At a decrease each old ordinary group or reserved group
can be refined by the fresh assignment. Add up to q more
groups before refinement for new shifts at that step.
Start new reserved groups. There were no groups at the
start since initial inside requests left unchanged use
rule 2.

Compute N by listing the records of section 4 with up to
c_q ordinary groups and q active labels. Overcount freely,
using all finite moves, all partial paths with distinct
slots and all assignments of labels to group numbers.
There are at most q strict decreases and one storage per
record per interval. So the budget of steps retaining a
block with branching slots is at most

```text
d = q + (q+1) N .
```

To handle all intervening steps use the
[bounded promotion lemma](promote.md) with d. Its
fixed operations can use any saved block in scope.
A use of a written local expands to a saved slot with
unary arguments, a fresh unary around a saved unary,
or an ordinary unary or ground operation. The finite
choices of operation shapes depend only on the bounds
just given and the input, with older unary words treated
as in that lemma. Section 4 proves coverage by descent.
The converse tests ordinary expanded terms on the actual
inputs. Hence the decision is effective.

On a negative decision use zero. On success obtain a
witness by the construction or by enumeration, using the
pure inhabitation check and replacement where appropriate.
For its expanded long ground body let h be the maximum
ground head depth. Compute an upper bound L ≥ 1 on tests
per child of one row in the [original menus](tokens.md).
Use the original initial levels again. Completeness on
this same witness gives a successful derivation with at
most `(q+r) L^h` simultaneous local returns. This is an
existence bound for some derivation.

## 6. Two calls and four requests

Here `P = o → o → o`, `C = P → S → o` and `Y = C → o`.
The orders of P,S are two, C has order three and Y has
order four. Use `Z = K b` and the two supplies A,B of
the introduction. Denote a binary miss by D and a unary
hit by H. The witness

```text
λy:Y e:(P → S → P → S → o).
  y (λF U. y (λf u. e F U f u))
```

has order five. Use these four requests, writing the
body of the supplied `e F U f u` in the last column.

| Request | y | e applied to the four slots |
|---|---|---|
| 1 before | A | `f (u b) (F (U b) (g I))` |
| 2 before | A | `f (F (g I) b) b` |
| 3 before | B | `u (f (U (F (g I) b)) b)` |
| 4 inside | A | `f (u b) (F p b)` |

The tables of A meet rule 2. In fact R is all assignments
with nonmissing binary entry. Keep request 4 inside.
For B use rule 1. The quiet vectors for requests 1 to 3
can be `(R,Z)`, `(L,Z)`, `(L,I)` at both calls.
Request 3 has the same path U then F at the two
calls, up to renaming. Its first shift tests include
`(D,H)`. Request 4 can use `(L,Z)` at the first
call. Thus the second call really can use the first
record. The stored `(D,H)` can be needed again even
though the binary function was missed.

For a direct check use the original e application as
the ground auxiliary W at the second call. Supply the
following in place of f,u in the final e application only.

```text
λl r.F (f l W) (f W r)              λz.u (U z)
```

This is the repeat operation before the separate
simplification of the auxiliary. The four answers persist.
The following two changes each lose an answer.

* With `λz.U (u z)` the fourth test fails. On the outer
  branch F = L the inner call first uses f = L. Its
  result in this case must come through U, so it fails
  when U = Z. On the outer branch F = R and U = Z
  the inner call needs a second check. At f = L it
  gives W, namely u applied to b. At f = R with u = Z
  it gives `F p b`, which is b. Thus the outer U does
  have value Z.
* With just u the third test fails. At F = D the
  implemented binary function always misses. At the
  inner call B the value on the restart f = L, u = I
  is then b even when U answers immediately.

These are failures of two specific replacements. The
starting witness itself is a solution. The example makes
no lower-bound claim about all witnesses.

## 7. Checks and remaining cases

Run `python3 -B mixture.py` from this directory.
The [program](mixture.py) uses the
[complete two-slot catalogue](catalogue.md). Of its 285
productive dark tables, 109 pass only rule 1, six pass
both, four pass only rule 2 and 166 pass neither. These
are counts per supply, with the indicated fixed choice
of μ. The proof requires one applicable rule across the
relevant supplies of **each request**. It does not
combine per-supply counts into a claim about arbitrary
tuples.

The four tables added at this type have A or the
following action, including left/right reflections.

```text
c L (K (c (K (K (c R I))) Z))
```

Here if c starts with f, the inner call returns `c R I`.
If c starts with its unary slot, the inner call returns
b. The calculation checks these four tables at both
levels by typed application. It also runs 3,504 typed
tests on combinations and quiet diagonals, all 16
individual trials of the two-call example and four
packed equations at J. It does not implement the
interval decision.

A remaining mixed case is a single tuple that needs
changes of branch at one head but has a different head
with no saved vectors adequate for all later readings.
When the latter head can require incompatible choices
on the earlier branches, the path grouping used here
is insufficient. The [example needing many directions](support.md)
explains the difficulty with simply insisting on one
pattern on every input.
