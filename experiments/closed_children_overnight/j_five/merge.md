# Combining two successful readings of a callback

**Ordinary theorem for review.** At `J = λg.g (λx.x)` there
is a computable sufficient bound on simultaneous local returns
under the finite criterion of section 2. In particular this
covers any number of [chains of calls](#3-chains-of-calls)
on the same callback. Different requests can use the same
index directly or on a restart. The slots can have arbitrary
ground arities. The operations can be mixed with those of
[the earlier test](aligned.md). A [three-request example](#4-an-obstruction-to-the-previous-guard)
passes the new test and defeats every guard of the previous
form at one successful call.

A saved block and a new block need not agree. If the callback
works on **both**, compare the two paths in its open normal
form. They agree up to a first different branch or an earlier
answer. A unary test can supply an answer at that point.
We also compare an inside reading with the before reading
from which it came. The latter comparison allows a first
change of branch **in the new block itself**.

The [initial preparation](rows.md), [sparse moves](sparse.md),
[inside test](cuts.md), [saved blocks](cache.md) and
[bounded promotion lemma](promote.md) are used below. The
result relies on the mathematical [interval calculation](common.md).
No Lean or independent verification is claimed.

## 1. The two path comparisons

Use αβη conversion, long forms, simultaneous substitution
avoiding capture and one atom o of order one. Arrow order is
the maximum of one plus domain order and range order. Write
`S = o → o`, `I = λx.x` and `g : S → o`. J has order four.
A before request a on the ground body of the unknown asks
for `g I`. On replacing g by `λv.b` its global input becomes
dₐ. An inside request asks for p. The answer may use only
the globals, bound variables and spare b. Use the
[open and pure conventions](rows.md#1-terms-and-levels).
The globals are leading parameters of order at most four.
Every slot in a callback that they take has type `oˢ → o`.
We allow s = 0.

At one such slot let D be the constant miss, H the constant
hit inside and `Πⱼ` projection j. There are no other inside
values. Before vectors in continuing tests use only D and
projections. Define a value `m(a,b)` on two inside entries of
the same type by

```text
m(D,b)   = D                   m(H,b)   = H
m(Πⱼ,D) = D                   m(Πⱼ,H) = H
m(Πⱼ,Πⱼ) = Πⱼ                 m(Πⱼ,Πₖ) = H   when j ≠ k.
```

Here a and b are entries in the table, not the earlier
names for a request and the spare. On vectors use m
coordinatewise. It is generally asymmetric. It has a
simple implementation. Keep the first block as variables.
For a saved variable F and fresh f, on the same slot, take

```text
vⱼ = λz.f A ... A z A ... A           with z at j
f* = λz₁ ... zₛ.F (v₁ z₁) ... (vₛ zₛ).
```

A is a common answer for the **original** inside list of
the new child, giving p at each of its tests. For a ground
slot just take F. The recursive child only needs F and
the new unary parameters vⱼ. This realizes the table on
the inside list. On two identical before vectors it gives
the required projections and misses. At a projection j the
only selected unary passes, irrespective of A. One may give
the other unaries misses before. A is built separately by
[inside synthesis](cuts.md#2-a-finite-obstruction), which
can use all the slots at this step. Its existence follows
from the original solution. No recursive appeal to f* occurs.

**Two inside readings.** Fix any inside assignment to the
globals and older variables. With the fresh block left free,
suppose a ground child M gives p at vectors α and β. It
also gives p at `m(α,β)`. Indeed take the long normal form
with those slots free. Its nodes are slots, with possible
leaves b and p. At a reached slot neither entry can miss.
If either is a hit or they project differently, m hits.
Otherwise both take the very same branch, as does m.
At a reached leaf success forces p. This proves the result
even with repeated variables. It uses the two hits of the
same child on the same older assignment.

**An origin and its return.** Now M succeeds before on
an assignment with fresh vector δ, and inside on the
erased global input with fresh vector β. Let the older
variables agree on projections, in the sense that nowhere
do two projections differ at one old variable. They may
differ by hits or misses. Keep the inside assignment to
all the old variables. M then gives p on `m(δ,β)`.

For the proof normalize the answer on the before globals
leaving the old and new locals free. Truncate at g, since
erasure of g turns each such leaf into b. As long as no
answer has occurred, neither evaluation can miss. At an
old variable before there is a projection, so inside we
find either a hit or the same projection. At a fresh variable
the before entry also projects. There may be a **different**
inside projection here. The table gives an immediate hit in
that case or at an inside hit. Otherwise it takes the common
projection. The inside path must answer before the first g.
The reasoning includes copies under abstractions because
normalization preceded substitution of the locals. Expand
all fixed operations using earlier slots for this argument.
Compare [the prefix lemma](aligned.md#1-a-prefix-lemma),
where a disagreement in the fresh block could lose a hit.

The second assertion still holds if some new coordinates of
arity at most one are given their **second** entry unchanged.
Before and inside projections cannot disagree there. In
the first assertion, if the first entry hits and the second
projects at such a coordinate, continuing on the second path
could lose the first path. For that reason we use the full
first assertion only with m everywhere. For other choices
the finite test in section 2 checks the inside result directly.

## 2. The criterion

Use the [finite record data](aligned.md#2-applying-the-lemma-at-a-repeated-call).
For each higher head y, each nonempty surviving before set Q
and each independent choice of successful argument values on
those requests, choose sufficient sparse before moves met by
the arguments. A strict decrease in every child is allowed
immediately. Otherwise all of Q continue to the same child
i. Record `(Q,y,i,δ,U)`. The δₐ are the continuation vectors.
For each inside input t, including the dₐ, choose sufficient
moves met by every successful tuple there, one per tuple.
Take U(t) to collect all vectors in child i from those moves
and the chosen shifted tests there at t. Use these moves
at a first storage. At both levels inside descents keep
all older inside entries. A record can instead use any
previous rule, including the rules requiring no storage.

For a record to be combined as here choose a subset B of Q.
Also choose a set of ground or unary coordinates to leave
unchanged if desired. Write μ for m with just these coordinates
set to their second entries. On those coordinates ordinary
unaries suffice. Pass a ground variable as a constant unary
applied to b. Define

```text
L(t) = U(t) ∪ {δₐ | a in Q outside B, dₐ = t}.
```

Use a finite test for a repeated occurrence. For each inside
input t, each α in L(t) and each tuple of denotable inside
argument values on which y succeeds, require a sufficient
inside move met by that tuple such that in child i

```text
for every requested β the actual child value also hits on μ(α,β).
```

The move may depend on α. It need not be the one used at
first storage. No new obligation on μ is imposed in other
children. This is an effective test by [the finite tables](rows.md#2-computing-the-finite-data).
In particular with μ = m it suffices that **every** successful
inside tuple there passes all the tests α in L(t) on child i.
Then the first path comparison applies with the original
sufficient move. It is enough to check the displayed finite
condition when some of these α are not mandatory.

Use the [directed graph on stored records](aligned.md#3-a-finite-criterion-and-its-count)
for each Q. Recall that D(R) consists of the origins a at
which some vector in U(dₐ) conflicts with a projection of
δₐ at the storage of R. Here B is the set of origins at
which the comparison with the before request is needed.
Draw an arrow `R → T` for **different** stored records if
`D(R) ∩ B(T)` is nonempty. Require acyclicity. For the
older trimming rule keep its disjointness requirement at
the record itself. The new combining rule needs no such
requirement. Do not forget a record on storing that very
record. All choices are finite and can be tried jointly.

### Proof at a repeat

Store once per record until a different storage with an
incoming arrow forces it to be forgotten. On a repeated
record to be combined, use the saved block as the first
argument of μ. The same δ before in the two blocks gives
the desired comparison there. Fix any demand inside in the
common child.

* If it came from a parent inside row present already at the
  saved call, or first shifted there, its saved vector α is
  in U(t). On the **current** inside parent take the move of
  the finite test. The second vector β is an original demand
  of this move. On the very same older assignment the child
  hits on μ(α,β).
* If that parent row first shifted strictly after the saved
  call, the saved vector is δₐ of its origin. For a outside
  B use the same finite test. For a in B take the original
  inside move. All older entries agree on projections with
  the continuing before request a. Indeed every variable
  prior to the shift retained its before entries. At and
  after the shift the only possible older disagreements
  would come from a storage of a different record with
  an incoming arrow. That would have invalidated this saved
  block. Repetitions have left only unary entries for later
  use. Apply the second path comparison to a and this row.
* A shift at the repeat itself has the corresponding before
  test in the same child. The older entries are the shifted
  ones. Apply the second path comparison, even if a lies
  outside B. These tests came from the before move, so the
  inside-only test for L(t) is not needed here.

Thus the original child with the displayed implementations
works on every new demand. Take A on all original inside
rows just chosen together, before any comparison. If there
are none use b. The recursive solution can now be sought
with the unary parameters alone added to its context.
The unaries vⱼ have exact inside values determined by β
and A = p. The selected before ones are identities. When a
slot is missed before its unused entries can be given misses.
The comparison under the shift and the reconstruction use
[the substitution order](rows.md#1-terms-and-levels).
A different recursive solution needs only to meet these
unary tests. This also explains why the construction makes
no assumption about a callback being invoked just once.

Count storages in topological order by
`n(T) = 1 + ∑ n(R)` over arrows `R → T`. Use the budget

```text
d = q + ∑ n(T)
```

over all stored records, with q the original before count.
The [count and decision argument](aligned.md#3-a-finite-criterion-and-its-count)
applies unchanged. Unaided steps introduce no new branching
variables. A repeated step preserves a successful child by
the comparison above and introduces only the displayed
first-order syntax over retained variables and unary slots.
Each strict decrease costs at most one storage per path.
The inside auxiliaries still have the [bounded shapes](cache.md#3-the-count-and-the-decision-argument)
needed by the [promotion lemma](promote.md).

After that decision use zero on failure. On success print
or find a long witness, expanding all operations and applying
the pure convention if required. With q+r initial requests,
maximum M ≥ 1 of original [tests per child per row](tokens.md)
and resulting ground head depth h, `(q+r) M^h` is a computable
sufficient bound. For nested inputs use all needed finite
alternatives. This does not bound every successful derivation.

## 3. Chains of calls

Here is a family needing no enumeration of truth tables to
establish the criterion. At each such higher global use one
callback c with an arbitrary block of first-order slots,
of arbitrary arities including zero. At each input choose
any finite sequence

```text
A₀ ≤ A₁ ≤ ... ≤ Aₖ
```

of vectors of misses and projections. The order here only
allows filling a miss by a projection, never changing a
projection. For i < k take any nonempty set of slots
missed in Aᵢ. Let `Vᵢ(z)` assign these slots constants at
a ground z of the right arities and keep all other entries
of Aᵢ. A ground constant at z means z itself. Use the dark
supply

```text
Tₖ     = c Aₖ
Tᵢ     = c Vᵢ(Tᵢ₊₁)
y c    = T₀.
```

Here `c A` abbreviates supplying the components as successive
arguments. All choices may vary by input, including the length,
the sets of slots, which choices are direct (k = 0), and which
arguments of the slots are selected. All inserted binders are
fresh. The supplies have order at most four and the unknown
can have order five. For example c can have slots of arities
3,2,1,0. Use constants at the next call in the ternary
slot and then the binary slot. On each new call fill the
preceding control by its chosen projection. At the last
call use identity at the unary slot. Keep all other
entries missed. A callback can follow the ternary choice
to the binary choice and then apply g to the unary slot,
returning the supplied ground slot on every wrong branch.

**Inside**, success is equivalent to

```text
c Aₖ hits and all c Vᵢ(p) hit for i < k.
```

At a successful Tᵢ if the next Tᵢ₊₁ failed we would have
a hit on Aᵢ, hence on Aᵢ₊₁ by monotonicity. But the actual
next inputs dominate Aᵢ₊₁, a contradiction. Thus the next
call hits and we get exactly the test on Vᵢ(p). Induction
gives necessity. Sufficiency follows from the last call
back to the first.

**Before**, take the first stage j along a successful
computation where `c Aⱼ` succeeds. Use this single before
test and the shifted tests `c Vᵢ(p)` for i < j. To justify
the choice, on any earlier successful stage consider the
open result `c Vᵢ(z)`. With only the ground argument z it
acts as a projection or constant by [the low-type description](rows.md#1-terms-and-levels).
Since it fails at b and succeeds at the actual Tᵢ₊₁ it
projects. Thus Tᵢ₊₁ hits and `c Vᵢ(p)` hits on shifting.
At the latest we stop at k. Conversely a hit at Aⱼ before
persists at the actual stage by monotonicity, and each
earlier shifted test forces transmission. Indeed a constant
before value cannot hit after shifting. This proves
sufficiency even when one stage copies the next call into
several slots and c duplicates them again.

Every shifted test just used is in the mandatory inside
list, so use that list for U. No projection can disagree
with any of the chosen δ on the same input. Thus D is
empty, B can contain all of Q, and m at every coordinate
works by section 1. There can be any number of such
globals, mixed with globals satisfying the earlier test of
[unfiltered saved selectors](cache.md) and arbitrary lower
orders. The former never invalidate another saved block.
If there are b₀ other stored records and c₀ chain records
then `q + b₀ + (1+b₀)c₀` suffices for the promotion budget.

### One global need not have a fixed conjunction everywhere

For a concrete variant let the slots be binary f and two
unaries h,v. Use the chains above on f,h with any fixed I
or miss at v throughout each chain. At some **initial
inside inputs** allow instead

```text
y c = c L Z (λz.c R Z (K z)).
```

Here L,R are binary left and right, `K z = λw.z`, and
Z is the unary miss. Keep v unchanged in the combination.
On chain inputs both readings have the same v so this
causes no change. On the additional inputs use sufficient
tests at f = L or R only, h = Z. Indeed the value of the
operation is determined by these tests. Take all positives
on this restricted set. If another callback passes them,
its inner call on R with last argument `K z` dominates the
original one for each of the two ground inputs z. Hence
its outer call on L also succeeds, by the same tests and
monotonicity. In every pair of these tests the two f entries
project. The combination gives either the required projection
or H. The h entry stays Z and v is unchanged. This proves
the finite condition also on the additional inputs. No
before origin has such a supply in this variant.

There is no fixed conjunction there. Ignore h in the three
callbacks with bodies

```text
f p b,      f (v p) (v b),      f (v p) b.
```

The first two succeed and the third fails. Every test of
c passed by both of the first two is passed by the third
as in [the earlier example](segments.md#7-the-precise-remaining-restriction).
This addition shows the role of independent choices for
unary coordinates. The proof does not require a fixed
conjunction for y on all inputs.

## 4. An obstruction to the previous guard

Use one binary slot f and one unary h. Take
`P = o → o → o`, `C = P → S → o`, `Y = C → o`.
D is now the binary miss. The answer `λy:Y e:C.y e`
has order five. It meets all three before requests.

| Row | y c | e f h |
|---|---|---|
| 1 | `c L Z` | `g (λx.f x b)` |
| 2 | `c D (K (c R I))` | `h (g (λx.f b x))` |
| 3 | `c R Z` | `g (λx.f b x)` |

These are chains with zero, one and zero restarts.
At 2, R is used after a restart. At 3 it is used
directly. The old partition of the indices into direct
and restart indices is unnecessary.

**Forced data.** The before continuations must be
`(L,Z),(R,I),(R,Z)` respectively. Without one, the
shifted tests could also be met by erasing g in e, and
the dark y could not hit. The tests on the actual e
force the displayed projections, and force I on row 2.
At 1 and 3 no shifted test succeeds. Choosing I there
would admit `λf h.g h`, which fails at Z.

For row 2 put `P₂ = (R,I)` and `E₂ = (D,H)`. Both
are forced into U at d₂. Indeed choose the successful
inside callback `λf h.h (f b p)` for the inside part
of the record. The callback `λf h.f (h b) (h p)` meets
all its positive tests except E₂ and fails the call.
The callback `λf h.h (f b b)` meets all its positive
tests except P₂ and fails too. Thus even the choice of
inside moves in the old finite test cannot omit this pair.

**No earlier guard.** Use the [saved selector test](cache.md#choosing-a-selector-and-a-guard)
on these data. It needs a selector for f and, among
other pairs, α = E₂, β = P₂. This is in the first line
of the [prefix test](aligned.md#3-a-finite-criterion-and-its-count),
so trimming at an origin has not removed the pair.

Use a full set model of the simple types with ground
set `{0,1,2}` and b interpreted by 0. Relate two elements
when one is 0 or they agree. At arrows use preservation
on related arguments. Every simply typed term preserves
this relation by induction on variables, abstraction and
application. Work on the dark globals. Compare the inputs
at d₂ separately with d₁ and d₃.

* At d₁ and d₃ the erased e is constantly b. Therefore
  both are related to e at d₂. The y values are related
  since L and R are each related to D and the missed Z is
  related to any unary constant. This uses only the outer
  applications of the two compared callbacks.
* With old E₂ on input 2, the old slots are likewise
  related to the old slots at each direct input. The
  selector must return the first hole on 1 and the second
  on 3. Give those holes values 1 and 2 on all inputs.
  The pin at E₂ supplies H. If the selector were usable
  it would return a hole or p in the open normal form.
  Give p value 1. Such a result cannot be related to
  **both** 1 and 2. Thus it is unusable.
* Now compare only inputs 2 and 3. At the fresh slots
  P₂ is related to `(R,Z)`. For the auxiliary use p on
  input 2 and b on 3. Give p value 1. For the guard
  argument use b on 2 and a hole of value 2 on 3.
  This pair is related. The guard would have to hit
  on 2 and transmit on 3. The results 1 and 2 are
  unrelated, a contradiction. Transmission on 3
  follows from the guard's positive test with a free
  ground argument and dark other assignments.

The argument covers arbitrary expressions in the indicated
vocabulary, including higher uses of y and e. It concerns
a test for reducing a repeated call. It does not say
that this short solution needs any repetition. For the
new comparison, at E₂ and P₂ the combined vector is E₂.
The callback passes it already. In the reverse order
the combined vector is again E₂. Both self pairs stay
unchanged. Treating the two slots separately in the
earlier guard lost precisely this use of a second test.

## 5. What remains

Keeping the unary coordinate v separate in the extra supply
of section 3 matters. Ignore h and use the notation there.
The first successful callback `f p b` forces the test `(L,Z)`
at f,v in any sufficient move. Indeed `f (v p) b` passes
all its other positive tests but fails the operation. Now
combine this first pair with tests β of the second successful
callback `f (v p) (v b)`, using m on both coordinates.
The combined v is always Z. For the callback to pass at
the combined vector, the second f must be R or a hit.
On all such β passed by the callback, `f b (v b)` succeeds
too. Yet it fails the operation. Thus no sufficient move
for this second callback meets the full combination test
on this first pair. One cannot infer the test for arbitrary
supplies from the two path comparisons alone.

The genuine remaining question is how to treat repeated
calls where **some earlier inside test is unsafe for all
available combinations**, or a cycle in the storage graph
prevents a bound. These are limits of sufficient criteria.
This argument does not decide all order-five inputs at J.

### Small checks

Use `python3 -B merge.py` in this directory. The
[program](merge.py) checks 2,426 slot implementations and
closes triples of truth values for the two path comparisons
on small arity lists. It covers 3,348 inside pairs and
2,892 origin cases, including 468 with conflicting fresh
projections. The example in section 4 checks 207 typed
applications, 72 receiver tests, 36 tests of the three
callbacks for mandatory entries, three requests and their
packed equation. It also checks the indicated ground
relation. The impossibility proof for arbitrary terms
uses induction, not enumeration.

On binary and unary slots the chains with up to two
restarts give 113 patterns and 7,797 typed applications.
The chosen 829 successful before moves pass the sufficiency
check against all 45 before values. There are 3,882 inside
pair comparisons. In the extra example 12 of 24 inside
arguments succeed, with 306 comparisons leaving v
unchanged. The ternary and binary example gives 36 typed
comparisons, with six successful pairs of choices. Typed
examples use long normalization and the separate evaluator
of [the table checks](rows.py). The tests cover the
local constructions, without implementing the whole
decision calculation.
