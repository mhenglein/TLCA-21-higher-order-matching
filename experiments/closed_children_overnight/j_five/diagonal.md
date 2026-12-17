# Two slots with arbitrary supplies and arbitrarily many requests

**Draft theorem for [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).**
At the pure target `J = λg.g (λx.x)` there is a computable
sufficient bound on simultaneous local returns for the following
class of order-five matching problems over one input atom.

* In the body of each unknown, any parameter that binds
  a branching slot takes a single callback with at most
  two slots in total. Each takes any finite number of
  ground arguments. A branching slot takes at least two.
* Other parameters up to order four may take several
  callbacks, each with any number of ground and unary slots.
* The inputs to these parameters are unrestricted. The
  unknowns can occur repeatedly, including in their own
  arguments. A solution may duplicate, erase and call
  its parameters again.

In particular **all 285** productive dark tables of the
binary and unary type in the [catalogue](catalogue.md)
are allowed together. This removes the probe condition
in [the earlier argument](filtering.md). A direct probe
can fail on a slot that must transmit the bound variable.
Only demand the probe on **disagreement**, and arrange
that no disagreement on a second slot needs its probe.

This is an ordinary mathematical argument for review.
[The program](diagonal.py) tests the local construction.
It does not verify the theorem in Lean or settle the case
of arbitrarily many branching slots.

## 1. Conventions and the two tests

Use orders `ord(o)=1` and
`ord(A → B)=max(1+ord(A),ord(B))`, long normal forms
and αβη equality. Substitution is simultaneous and avoids
capture. Choose all binders fresh, including in separate
copies of a term. Set

```text
Bₙ = oⁿ → o          S = B₁         I = λx:o.x
g : S → o             J = λg.g I
y : C → o             C = Bₛ → Bₜ → o          s,t ≥ 1 .
```

Here g and C have order three, y and J order four.
Abstracting over y gives order five. Call y a global.
One slot suffices by adding an ignored unary slot and
supplying it with `λz.b`. A ground slot can be made
unary, sending x to `λz.x` and reading u as `u b`.
For example use `y' c = y (λf x.c f (λz.x))` and
replace each original application `y c` by
`y' (λf u.c f (u b))`. These substitutions are inverse
in the direction needed on original applications.
Substituting the definition for the padded global takes
any solution back to the original list.

Use the [finite preparation](rows.md#3-removing-nesting-from-the-input)
and [spare convention](uniform.md#1-scope-and-the-spare).
For each list seek one ground expression on globals
and a ground spare b. It may not name g or the pin p.
Before, globals are supplied over b,g and success
means `g I`. Inside, use supplies over b,p and require
p. Convert initial inside tests to before by substituting
`g I` for p. The old result was b or p. Write q for
the resulting number of tests. Erasing g to `λv.b`
makes a before input dark. Only these dark global tuples
are needed inside from now on. The spare is available
during the argument, including in the pure convention.

Use the [positive order](rows.md#1-terms-and-levels).
A term improves another if it preserves all hits, including
after shift from before to inside. The comparisons are on
denotable values. At a slot we write D for constant b,
H for constant p inside and i for projection Πᵢ. D is
least, H greatest inside. A quiet pair uses only D and
projections. These are unchanged by shift. On a before
test, a supply improved from dark to the real one
preserves every hit. We do this only when we have
proved success with the dark supply.

Follow a given successful written expression. At a y head
choose [sufficient moves](sparse.md#2-the-finite-menu).
On each before request tag the sources of g separately.
Precisely one tag survives in the long answer. If it
comes from y itself, the argument needs only inside tests
there. This yields a strict decrease of the before count
in the child. Otherwise work with dark y, written Y,
restoring g in the supply afterwards. Y has long head
its callback, since the only alternative is b. In
particular it maps a callback constant at z to z.

Use c for the written callback after specializing earlier
variables on one request. On a before request where
the callback supplies g, we may ask for

1. success at one quiet pair δ, and
2. the minimal positive inside tests of its erasure.

These tests together suffice for Y. We can trim δ by
dropping projections unused on its path, since meeting
the trimmed test implies meeting the old test. On
inside requests any sufficient set of tests will do.
If an inside callback passes all minimal positives
of a successful one, it succeeds by monotonicity.

A callback with free f,r in its two slots has a ground
tree on f,r,b and the available heads g or p. Below g
there can also be bound ground names. Inside, g on
erasure becomes a b leaf. On each path, after an
earlier projection at a slot take that same arm on
a repeat. A constant would have stopped at the first
use. This reduction preserves the tests, including
when the repeat lies under g. Thus the quiet path
visits each slot at most once, across the two parts
before g and under it.

## 2. Tests for the first slot

We can rename the first slot of a reduced callback f,
the other r, with arities s,t after this renaming. Keep
the actual arguments in declared order. On a dark input
the probe

```text
P_f(z₁,...,zₛ) = Y (λf r.f z₁ ... zₛ)
```

normalizes to b or one hole. In the latter case call its
index h. The following are consequences of a successful
before call with f first and quiet pair δ=(j,k). Write
k=D if r is unused.

* P_f selects **some** h. Replace g by `λv.p` in the
  successful conversion. Raising every f arm to p inside
  preserves the hit. This is P_f with all holes p.
* Let E be the set of f arms that still use r after
  erasure and removal of repeats. The erased callback
  is f on b leaves or on `r b ... b`. Its minimal
  positives are
  `S₀ = {(H,D)} ∪ {(i,H) | i ∈ E}`.
  Call r early when j lies in E. Then k is a projection.
  The following is sufficient for Y inside

```text
V = S₀ ∪ {(j,k)}    if early
V = S₀ ∪ {(j,D)}    otherwise.
```

  Indeed, use the erased tree with its one leaf reached
  on δ changed to `g I`. It meets both before requirements
  of section 1. Replace that leaf by p. With a fresh
  ground name there the answer was b or that name, hence
  it was the name. The new inside tree has positives V
  up to upwards closure. This argument also applies to
  the f-only tree with `g I` at h and b elsewhere, by the
  definition of P_f. For this tree the quiet test is
  (h,D) and its only minimal shift is (H,D). Thus

```text
V₀ = {(H,D),(h,D)}
```

  suffices inside. The corresponding quiet and shift
  tests suffice before by the sparse move for this tree,
  since its only trimmed successful quiet pair is (h,D).
* If the quiet path uses r at k, put an r node at **every**
  f arm and b in all leaves except `g I` at (j,k). It
  too meets the two before requirements. Thus the open
  term with distinct ground names zᵢₗ in **all** these
  leaves returns precisely zⱼₖ. This holds even when
  the first use of r was under g.

For a leading g the erased tree is b. Each used slot
has a literal projection at the outer call in the normal
form of Y. Indeed Y has body `c V W`. Any slot body
starting with b or c becomes b or g on using the given
callback. Neither can transmit x under g. The literal
projections on used slots give the trimmed δ and suffice
with no shifts.

## 3. An inside word

For inside callbacks with f first use the
[word calculation](twoslots.md#4-inside-groups-reading-f-first).
Normalize on fresh unary labels aᵢ and ground holes zᵢₗ

```text
Y (λf r. f (a₁ (r z₁₁ ... z₁ₜ)) ... (aₛ (r zₛ₁ ... zₛₜ))).
```

The result is a word on the aᵢ ending in b or zᵢₗ,
since Y is dark. If named, the index i occurs in
the word. Otherwise setting aᵢ to constant b would
remove the name without changing the result.
Keep only the first use of each label. In a reduced
inside callback each arm of f is b, p or r on ground
leaves. Instantiate aᵢ by a constant at a leaf arm
and by I at an r arm. This evaluates the actual
callback, even if Y duplicates it. Making all arms
distinct constants shows that a nonempty word starts
at h from P_f. A successful f-rooted callback needs
a nonempty word.

For a word w write

```text
prefix(i) = {(H,D)} ∪ {(a,H) | a precedes i in w} ∪ {(i,D)}
full      = {(H,D)} ∪ {(a,H) | a occurs in w} ∪ {(l,k)}
            when the endpoint is zₗₖ .
```

Each listed set is sufficient. For prefix(i) put r
on b leaves on the earlier arms, p at i, b elsewhere.
For full put r on every visited arm, b elsewhere and
p at the named leaf only. The word shows these inside
trees succeed and the displayed tests are exactly their
minimal positives. In particular `prefix(h)=V₀`.
For a successful c take **actual** tests U(c). Use
prefix(i) through the first constant arm read, which
must be p, or full if no constant is read. All tests
in U(c) are positive for c. A projection of the second
slot in U(c) is possible only in the named case, and
then only at that endpoint pair.

## 4. The expression

Keep a pair of slots F,R and call y again with fresh
slots f,r. Let α denote a test on F,R and β one on f,r.
The recursive body sees implementations X,Z of its
two original slots. It has the saved pair and **only
unary parameters** from the fresh pair.

Use a ground auxiliary A answering p on existing inside
rows of the parent. On an immediate shift of a before
request the earlier inputs are dark and A gives b.
Use an alternative for each slot and arm. Its specification
is the original callback with this one slot fixed

```text
Wᶠₗ(r) = c Πₗ r          Wʳₗ(f) = c f Πₗ .
```

For now write these as separate holes in addition to
the main copy of c. We specify which copies need g
in section 5. When only the main copy needs g, we
can fill the alternatives by inside synthesis, as
explained in section 7. A sufficient promise is a
hit whenever c hits at the indicated inside test.
All these terms use their original older variables.

For each slot use the following expression. Write it
for f, exchanging the two roles for r. In the syntax
of a solution P_f uses the actual global y.

```text
L = R A ... A
u z = f z ... z
vᵢ z = f tᵢ₁ ... tᵢₛ
    tᵢᵢ = z
    tᵢₗ = P_f(L,...,L, Wᶠₗ(r) at i, L,...,L)       (l ≠ i)

X(z₁,...,zₛ) = u (F (v₁ z₁) ... (vₛ zₛ)).
```

Read **both** subscripts. The alternative fixes the
fresh direction l. Its position in the probe is the
saved direction i. This gives a short table for X.

| Fresh f | Saved F | X |
|---|---|---|
| constant | any | that fresh constant |
| projection | constant | that saved constant |
| i | i | i, even when P_f misses |
| l | i ≠ l | constant at Wᶠₗ if h=i, at L if h exists and differs from i, at b if P_f misses |

The first two lines use the outer u. With an agreed
projection the probe is never consulted. At the other
slot L becomes `F A ... A`.

We also use a **literal** version for one specified
slot f and index j. Leave the other formula unchanged.
At f take

```text
u z = f (Wᶠ₁(r),..., z at j,...,Wᶠₛ(r))
X(z₁,...,zₛ) = u (F (L,...,L, zⱼ at j, L,...,L)).
```

A fresh constant passes as before. Fresh l different
from j gives constant Wᶠₗ, even if F agrees. Fresh j
with saved j preserves j, with a saved constant gives
that constant, and with another saved projection gives
constant L. This slot needs just u as a new unary
parameter. L here uses only the saved pair and earlier
variables. It may also be passed as a constant unary
parameter. No fresh branching slot escapes its scope.

## 5. Routing the before requests

Assume all before requests get g from this argument.
Use the ordinary formula at both slots initially.
For a leading g or a first f with h=j designate the
main copy. For a first f with h different from j
designate Wᶠⱼ. Make this choice separately for each
request, renaming slots as necessary. At a placement
use the operation

```text
y (λF R.y (λf r.main X Z)).
```

For a designated copy keep its g and erase g from
every other copy and from the globals of the operation
on that request. A is a separate inside auxiliary.
It can be b on these before comparisons. We prove
success. This is a specification on tests, with no
operation for detecting a request in the syntax.

### When the first direction changes

Let h differ from j, with f first. Use the simple
before test at (h,D) for the **outer** y and its
shift (H,D) of section 2.

* At saved (h,D) use the original before requirements
  δ,S₀ for the inner call. On fresh δ, X is constant
  at Wᶠⱼ(k), giving `g I`. Even the erased main copy
  starts at f, so this suffices. On fresh (H,D), X hits.
  On fresh (l,H) with l different from h, the alternative
  hits since l belongs to E. With l=h we get X=h and
  Z=H, a positive on the erased tree.
* At saved (H,D) use V₀ inside. On both fresh tests
  X hits. The erased main copy again starts at f.

These tests prove the requested success with g only
in the chosen alternative. On other before requests
that designate main the verification follows in
section 6. Existing inside requests are covered there
too. Different before requests may use different
orientations or probes.

### Strict decrease or storage

If the designated copies differ, view the display as
one operation with separate callback holes of type C,
including one per alternative even when its parameter
is fixed later. Its result is ground. After fixing
older variables and y the operation on these holes
has order four. Repeated sites for a given alternative
use the same hole. A may be a ground hole as well.

For each before request the proof with just one
unerased copy shows that the required quiet test in
[the sparse move](sparse.md#3-one-test-for-a-surviving-application)
can be assigned there. Indeed apply the lemma with
all other holes supplied erased. Its inside tests
on those holes are met also by their unerased values.
The closed operation on holes is dark there, so the
surviving tag must come from this copy. Restore the
other occurrences by monotonicity. On existing inside
inputs use all positive tests of the original holes.
This costs one step binding a full block per child.
Each child has a **strictly smaller** before count.

If all designate main, keep the ordinary formula.
If all designate the same Wᶠⱼ, instead use the literal
formula at this f,j. Thus every such before request
starts at that f and projects to that j. Use main
for all of them. In both cases section 6 will keep
a single continuing body. The alternatives now
need only inside synthesis.

## 6. Keeping the pair for later uses

Within an interval of unchanged before count use
[the groups of the path proof](ray.md#4-the-invariant-at-a-cut).
Each group of inside rows has one dark global input.
At each older **written** slot the projections within
a group agree wherever present. Constants can differ.
Reserve one such group on the erasure of each before
request. Its written projections also agree with those
of that request if both project. Put every new shift
from the request in this group. All other groups
are ordinary. Keep all older entries. These conditions
refer to the original written expression. Its actual
implementations can improve the entries and its saved
physical variables need not agree.

At the first occurrence of a record use the double
call of section 5. The record contains the finite
data below, specified in section 7. Save F,R at full
arity. At a repeat of the record use just

```text
y (λf r.main X Z)
```

with the **same older** F,R and the current auxiliaries.
A later shift from a before request has the quiet
α=δ saved on that request. Older values can be used
through any intervening bindings by fresh renaming.
Tests chosen below are sufficient for the inner y
for each required α and sufficient at the outer y at
placement. The promised written entries are lower
bounds for X,Z, and the original callback passes
on them. This last condition is needed for induction.

### Before and its immediate shifts

For a leading g use α=β=δ. Agreement on used slots
suffices and there are no shifts. The literal rule
cannot have been selected for this case.

Otherwise rename the first slot f. Write j for its
quiet direction. We have h=j or the literal rule
at f,j. At α=β=δ both used slots transmit exactly
their required directions. Promise δ to the written
body. We handle all immediate shifts as follows.

* At saved δ the fresh tests are S₀. At (H,D) promise
  (H,D). At (l,H) for l different from j, Wᶠₗ hits
  on this shifted input, so promise (H,D) again.
  At (j,H) promise (j,H).
* At placement there are also **outer** shifts
  α from S₀. If using the ordinary rule with F
  different from j, take the fresh tests V₀.
  At (H,D) the fresh f hits. At (j,D) either F hits,
  or F is a different projection and R=H gives a
  hit at L. Promise (H,D).
* For every remaining outer shift use fresh V.
  At fresh H the first slot hits. At l different
  from j the alternative hits, since this test
  belongs to S₀. At fresh j with F different from
  j in the literal case, F hits or R=H gives the
  hit at L. In these cases promise (H,D). If F=j,
  then R=H and j lies in E. All fresh j tests in
  V have r=H or r=k, a projection. Thus X=j and
  Z=H. Promise (j,H).

All promises are positives of the erased main tree
and compatible with δ. The tests V₀ with h=j were
used only when P_f selects j. The second probe has
not been needed.

### Existing rows in a reserved group

Normalize the current callback leaving all older written
locals free, at the group's dark globals. Follow the one
common projecting branch at each such local. An actual
row can instead cut the tree short with a constant there.
On the corresponding before request the same argument
applies to its erasure, with quiet older entries. Along
its path up to g, an earlier D cannot be met. So this
part of its path stays the same on an existing row until
an earlier constant is met.

Consequently at a leading g all existing successes have
constant p callbacks. Put (D,D) on both calls. The
written body needs only (D,D). A later saved δ works
too. In the remaining case the current inside callback
is constant p or starts with f. A nonconstant one, say
c′, has a leaf on arm j if r was not early. Indeed
the corresponding before path went directly to g
after reduction of repeats. The earlier locals there
can agree or stop. This is a statement about the
**current** before path and the current older entries,
independent of what the callback was at placement.

At placement save every α in V on every row of this
group, even a constant row. At a repeat these are the
only saved tests needed together with δ on shifts from
after placement. Use fresh (D,D) on a constant p
callback. For a nonconstant c′ proceed as follows.

1. With ordinary first formula and F different from j
   use V₀. As before, F=H or R=H on this saved test.
   Promise (H,D).
2. Otherwise take U(c′). At fresh H promise (H,D).
   At fresh projection different from j the alternative
   hits by positivity on β. Promise (H,D). At j in
   the literal case with F different from j, F=H or
   R=H again suffices.
3. This leaves F=f=j. Now X=j. Z keeps any fresh
   constant. If β requires a projection at r, then r
   was early by the leaf observation. By sections 2
   and 3 the named endpoint is zⱼₖ. The only possible
   saved R here is H or k. Therefore Z is H or k and
   improves the required projection.

In the last case promise the fresh positive β. The
promises are all compatible with δ. Save V even when
an individual callback has a shorter list of positives.
This is why a later callback may change.

### Ordinary groups

Use the same common-tree argument, now with no before
path to follow. All nonconstant callbacks at this
occurrence start with a common slot f. A constant b
cannot succeed. If all are constant p, take (D,D)
at both calls. Otherwise use the word of section 3.

Choose j=h unless the literal rule is at this first
slot. In that case use its literal index as j. For
every row of the group at placement use the same
saved list

* full if the endpoint is a name zₗₖ,
* prefix(j) if it is b and j occurs in the word,
* prefix through the last letter otherwise.

All these lists are sufficient. They may include tests
which are **not** positives of the current callback.
At any required α use just (D,D) fresh for a constant p
callback. For a nonconstant one c′ use these rules.

* With ordinary first formula and F different from j
  use V₀. If F is a projection, R cannot miss on this
  list. It hits or projects to A, which hits on this
  existing row. Thus at fresh j the value L hits. As
  before X hits at both fresh tests. Promise (H,D).
* Otherwise use U(c′). Fresh H or a fresh projection
  different from j gives X=H. In the latter case the
  alternative hits at β. In the literal case with
  fresh j and F different from j, F hits or else R
  cannot miss. Indeed if the prefix was chosen at a
  different last letter, then j is absent and fresh j
  is impossible. So again promise (H,D).
* For F=f=j, X=j. At a fresh second constant Z passes
  it. The only possible fresh second projection is k
  at the named endpoint with l=j. Then α has R=H or
  R=k. The ordinary second formula gives H or k.
  If the literal rule is at this **second** slot,
  it also gives H or k. When k differs from that
  literal direction the alternative hits on β, and
  otherwise H and k are preserved. Promise β.

Hence the written projections use at most j on f and
at most the one named k on r. Constant p rows require
only written misses. The proof applies to every saved
test on the common list, even if it was not positive
for this c′. It also proves success on the existing
inside requests at a strict split. In that case use
the ordinary formula and treat all inside requests
individually, ignoring compatibility for the new
block. The actual alternatives there are copies of c,
so the promised hits are available.

## 7. The bound

The proof constructs a representative of any successful
list in a syntax with boundedly many steps which bind
non-unary parameters along any one path. Such a step
is called a promotion. There is no bound assumed on
the total number of y applications.

**Implementations.** Keep a map from earlier written
variables to actual expressions on physical variables.
On each test they dominate the written entries,
including after shift. The formula supplies this map
at a new pair. Restore any darkened supplies and
earlier lower promises by monotonicity. All uses of
a written local share the same implementation even
when it is used repeatedly or under g. A written
head implemented by X is just a term with older unary
heads and the saved first-order F on ground arguments.
For the literal variant keep L via a constant unary
as in section 4. Such expressions are included in
the syntax below.

At a nonsplitting step choose A by
[inside synthesis](cuts.md#2-a-finite-obstruction)
on the current parent inside rows. The existing
successful written body with all older implementations
substituted witnesses existence. For each alternative
require p on every inside positive specified in
section 4, both on current inside rows and on shifted
before rows. Use the actual earlier variables and
the fresh other slot. The original written callback
with one fixed projection and the older implementations
witnesses existence, by domination. Use the inside
procedure to **replace** these witnesses. On immediate
shifts and on darkened before rows A gives b because
all earlier data are dark. The comparison does not
use a hit there except as provided by a slot.

For a fixed promotion budget these inside terms have
[bounded shapes up to words of older unary names](colours.md#3-a-finite-list-of-operations-for-the-syntax).
Apart from the unbounded unary names the data are the
finite inside pool, boundedly many promoted entries
and at most the fresh pair. Any necessary branching
step or fixed query in the inside construction reduces
the number of different such data on each continuing
branch. A unanimous projection can be eliminated.
Between these steps there are only unary words.
Thus the fresh expressions in section 4 are from
a finite library with places for words. At a split
include the fixed operation on callback holes and
A as a defined global, expanded over y. It uses
no older free unary name in its definition. There
are finitely many such definitions of order four.

**Records.** Keep the following per interval, placing
a pair just once per distinct record on each path.

1. The global, before indices and variant, including
   the slot and index in the literal case.
2. Per before request, the root case, δ, E, early
   status and V, using the special leading-g case
   where applicable.
3. Per ordinary group number, absence, constants or
   the common first slot, the word and endpoint,
   chosen j and saved list.

Group numbers and dark inputs stay fixed within the
interval. An ordinary group can lose rows and cannot
receive a new shift. A reserved group can acquire
rows on later shifts, when its saved test is δ.
If a previously empty reserved group gets such a row
the same argument applies. A record is used again
only with the same data. No equality of the written
callbacks or of the actual unary parameters is needed.

**Descent.** At ground or unary blocks use the
ordinary sufficient moves, representing any ground
slot by a constant unary and reading it at b. They
create no disagreement. Local heads send projecting
rows to the relevant arguments and discharge hits.
For a step with a head source of g, or the split of
section 5, descend with a smaller before count and
allow a promotion. Within a fixed count the continuing
child is a proper subterm of the given written answer.
An inside-only child uses the inside procedure.
This gives a well-founded coverage induction on
before count and written size. The auxiliary terms
do not require recursion on this induction.

Take B at least one and at least the number of inside
assignments to any new block, including those at a
split. Use products of n+2 over its slot arities n.
At a strict loss keep prior groups separate, include
the reserved groups and new shifts, then refine by
the new block assignment. Start new reserved groups.
A bound on ordinary group numbers after i such losses
is given by

```text
c₀ = 0                  cᵢ₊₁ = B (cᵢ + 2q).
```

Use c_q ordinary numbers and q reserved numbers.
Enumerate all possible records, allowing all subsets
of finite test lists and all repetition-free words
of the appropriate lengths. If N bounds the number
of records, a sufficient promotion budget is

```text
d = q + (q+1) N .
```

There are at most q strict losses and q+1 intervals.
The inside library can now use d. In particular there
is no reliance on that library's size to compute N.

Run the [bounded promotion calculation](promote.md#6-termination-and-scope)
with its [word procedure](colours.md#6-the-finite-calculation).
It tests actual expressions in the resulting syntax.
It need not reconstruct the records or guess where an
unknown original expression would have split. Coverage
is proved above. Soundness follows from expanding the
definitions and testing the printed terms. For open
solutions apply the spare and atom convention. For
pure solutions separately check pure inhabitation of
each original unknown type, including on empty lists.
Use its inhabitant's body under the original binders
to fill the spare. Undo any padding before measuring
height.

Return zero for a rejected list. For an accepted one
print a witness or find one by enumeration after the
decision. Let h′ be its long ground-head height and
M at least one and at least the maximum total number
of child tests from one row of any
[original move](tokens.md). A sufficient bound on
simultaneous local returns is

```text
q Mʰ′ .
```

Replay the witness at the original levels. At each
ground head a row contributes at most M children.
The original inside-to-before change preserves the
number of initial rows. Take maxima over the finite
preparation alternatives, and sums when keeping
several lists simultaneously. The estimate bounds
what one derivation needs. Other witnesses can have
arbitrarily many returns.

## 8. Example and checks

Write L and R here for the binary left and right
projections, K for the unary constant constructor,
D₂ for the binary miss. Consider

```text
Y c = c D₂ (K (c R I))
c f r = r (g (λx.f b x)).
```

The outer r restarts at (R,I), where r passes
the argument and R gives x. The result is `g I`.
Yet `P_f(z₁,z₂)=b`. Use the ordinary construction
with r first. Its direct probe is I. The quiet
pair in declared order is (R,I), and the only
minimal shift is (D,H). At two quiet readings the
saved and fresh f both choose R, so X preserves R
without P_f. At the immediate shift the fresh r
hits. At a saved shift the fresh r either hits
or passes to the saved hit. This is one of the
eight tables outside the earlier probe test.

For the two different fallbacks take

```text
Y c = c L (K (c R (K b)))
c f r = f (r b) p                  inside.
```

Here P_f chooses L. On saved L and fresh R the
alternative fixing R gives p. Replacing all such
alternatives on disagreement by the saved other
slot applied to A makes the **whole double call**
miss, even with A=p. At saved (R,H) and fresh
(L,D), however, the latter fallback hits and the
fresh alternative gives b. This is a failure of
the specified **local test** if that fallback is
removed. It does not show necessity for every
other possible sufficient list.

From this directory run `python3 -B diagonal.py`.
The checks use no search through candidate solutions.

* [Typed tests](diagonal.py) print the expression
  on every success for the 285 productive dark tables
  with slots of arities (2,1), using representatives
  of the 45 before and 24 inside callback classes.
  There are 3,636 main and 544 alternative successes
  before, and 2,929 inside. Before, retain g only in
  the designated copy. The 544 also pass with the
  literal version retaining g only in main. Of the
  7,109 original successes, 76 are on the eight
  supplies missed by the earlier direct probe test.
* 224 typed rows compare original and transformed
  calls at two visits with one saved pair, in both
  slot orders, with an early or a late second use.
  One product combines four rows of one order-five
  expression at J. The two expected losses above
  are separate controls.
* For first and second arities (1,2), (2,1), (2,2),
  (3,2), (2,3), the finite word and pair checks
  include 380 tests of sufficiency, 641,136 ordinary
  comparisons, 860 immediate shifts and 104,891
  existing reserved comparisons. Of the ordinary
  comparisons, 50,748 use a fresh test that was
  not a positive of the given callback. The second
  direct probe can be set to miss throughout the
  agreement checks.

The crucial two-slot step is that an off-direction
saved first projection with no further named endpoint
can lean on **the one other slot**, and an agreed
first projection needs at most the single named
second direction. For a third slot, a second query
can itself have different continuations. The bound
above does not justify using a second direct probe
in those cases.
