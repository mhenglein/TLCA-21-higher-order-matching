# The first departure from a path at J

**Draft theorem for [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).**
At order five, compare a callback with just its one successful
path through g. When the call would leave that path **before**
g, it can take the whole answer from a separate copy of the
callback. That copy uses the arguments of the **outer** call.
This works even if the evaluation later returns to an earlier
arm and goes further along it under g.

This gives a computable sufficient bound on simultaneous local
returns under [a finite test](#2-the-path-test). It allows
arbitrarily many slots of arbitrary arities in a single callback
and any number of requests. With just one branching slot and
arbitrarily many unaries there is a particularly simple test.
On each successful call, cutting all other arms to b must
either keep the answer or lose even its head g. It can fail only
by keeping that head but losing the bound x.

The proof uses the [sparse rule](sparse.md), [one path and a
saved block](ray.md), [restarting a callback](retry.md) and
[tagging positions in a branch](arm_tags.md). The new part is
a way to split the requests. At a split there is no need to
save compatible projections for a later call. This handles
[two examples together](#6-a-return-through-the-first-arm)
where taking a longer prefix of a single arm caused trouble.

This is an ordinary mathematical argument for review. The
[program](first_exit.py) checks finite instances. The
unrestricted bound remains open here.

## 1. Setting

Use a single atom o of order one and arrow order
`max(1+domain order, range order)`. Work with long normal
forms, αβη equality and simultaneous capture-free substitution.
Use fresh names also between copies. Write

```text
Bₛ = oˢ → o        S = B₁       I = λx:o.x       g : S → o
J = λg.g I         C = Bₛ₁ → ... → Bₛₘ → o        y : C → o .
```

A power denotes a list of arguments. Where any slot has
positive arity, C and g have order three, J and y have order
four, and abstracting over y gives order five.

Apply the [finite preparation](rows.md#3-removing-nesting-from-the-input),
including repeated and nested uses of the unknowns. A list
asks for one ground body in the leading parameters, called
globals, and a spare b. It cannot mention g or an inside pin p.
As in [the closing and packing argument](uniform.md#1-scope-and-the-spare)
convert any initial inside requests to before by putting `g I`
for p. Write q for the resulting count. Before, the globals
are supplied over b,g and we want `g I`. Inside, erase g to
`λw.b` and require p. The assignments of older locals can
vary. They are projections or constant misses before and may
also be constant hits inside.

Take each global binding branching slots to have the displayed
form y, with a **single** callback and positive arities after
padding. Make a ground slot unary by supplying a constant and
reading it at b, as in [the two-slot proof](diagonal.md#1-conventions-and-the-two-tests).
Globals with only ground and unary slots may also take several
callbacks. Alternatively use the [single parameter encoding](uniform.md#2-a-common-type-for-all-the-parameters)
and test the resulting list. The test is on the representation
actually used.

Y denotes the dark supply of y at one request. Its only possible
free name is b. At a continuing step Y starts with its callback,
since a constant miss cannot succeed. A before callback c over
b,g is the specialized argument after assigning the older
variables. Its erasure is c⁻. Write D for a constant miss at
b and H for a constant hit at p inside, at each slot's own arity.
A quiet vector has only projections and D. Use the
[two-level comparisons](rows.md#1-terms-and-levels) on denotable
values. Before comparison includes the shift inside.

## 2. The path test

Fix a successful `Y c` before. For these calculations reduce
the tree of c with the slots free. After a slot projects to
an arm, take that arm on later visits along the path, even
under g. A constant would already have stopped at the first
use. Thus the reduction preserves both levels. Take a met
[sparse move](sparse.md#2-the-finite-menu). There is a quiet
test, since shifted tests alone would still succeed on erasing
the only source of g. Trim that vector to its path.

Write ρ for the slots and chosen arms up to g, τ for those
from g to its bound x. A slot occurs at most once in ρτ.
Let δ project as prescribed there and miss elsewhere.
For a path π write `Bπ(z)` for the callback following π to z
with b on every other arm. Write `Tπ(z)` for the same tree with
p elsewhere. Use the same notation for a tree inside a body,
suppressing its slot binders. Define the single path callback

```text
C* = Bρ(g (λx.Bτ(x))).
```

Classify the success by the following tests.

| Case | Calculation | Use |
|---|---|---|
| Path | `Y C* = g I` | One path of projections suffices |
| Exit | `Y (Bρ(p)) = b` | A side copy supplies g |
| Late | Neither of these | No guarantee from the double call |

The first two cases are disjoint by substituting `λw.p`
for g in the first equation. In the last case `Y C*` has
head g but misses. Indeed replacing g by `λw.p` returns p
precisely for a ground result with that head.

To label an Exit, build a callback following ρ to b. At each
step selecting arm j of slot a, put a separate fresh ground name
`zₐⱼ` on **all** the other arms there. Applying Y gives one of
the names. Record (a,j). To see that a name is selected, end
the path at a further name w instead of b. With every name p
this is `Tρ(p)`. It succeeds, since it dominates the callback
obtained from c by putting `λv.p` for g. An open answer can only
be b, one of the names or w. With just w set to p and the other
names to b we have the failing Exit test. Hence it selects a
name other than w. The label uses the **selected** direction
on the path. There must be a branching slot there.

Path is exactly the single-call hypothesis used in
[the one-path proof](ray.md#3-a-before-path-and-its-shifted-rows).
A success of C* supplies a move using the path and
its early stops. Conversely a sufficient list met by c
whose shifts never project against δ can only use stops
of that early path or their extensions. Before a shift
can hit it must stop at a constant. It cannot pass the
erased g. C* therefore meets the list.

**Test for the theorem.** At each such global take any nonempty
subset of the before requests and, independently at each, any
successful `Y c` before on that request's dark Y. Require at
least one of the following.

1. On each branching slot all directions in the τ's agree
   where present.
2. All successes are Path.
3. All are Path or Exit and there are at least two different
   labels, counting Path as a single extra label called main.

For one branching slot, **absence of Late suffices**. Indeed
if all labels are the same Exit, every path uses the branching
slot before g. No τ can use it. More generally one may check
that on each fixed Exit label the late directions on every
other slot agree. With no Late this too suffices.

These tests are finite. We can enumerate reduced trees, with
b leaves and also g above a tree with leaves b or its bound x.
Any further g inside this tree misses the inside test. Cutting
it to b preserves the before observations too, since it can
never supply the outer x. Projection or constant assignments
at either level justify both simplifications. There are only
finitely many trees since slots cannot repeat on one path.
Use [the effective tables](rows.md#2-computing-the-finite-data)
for sufficiency of moves. For a reduced tree we can try all
met moves. In fact [the two endpoints are fixed](retry.md#2-the-projection-is-intrinsic-to-the-call).
A one-hole test at a time with p and b identifies the Exit label.

## 3. Tests at visited slots

Here is a useful fact about an application `Y c`, before or
inside. In the reduced tree tag each slot node up to the first
g with its own fresh unary variable around the result at that
node. Also tag each such g as a whole or each p leaf inside.
Do **not** tag nodes in the argument of g. All tags are free
during normalization. Call a position visited if its tag occurs
in the result.

With tags deleted the answer is `g I` or p. Thus the tagged
ground result is a word of tags ending at p inside, and before
it is a word on g applied to a lambda with a word on x. This
follows by inspection of long forms. Deleting unary tags does
not delete any g, p or ground variable. In particular a slot
outside g in the callback can have a visit **under** g in
this result. A tagged g has g immediately below that tag, so
just one such position supplies the result. A similar statement
holds for p inside. The path to the surviving g is ρ of
section 2 by the [tag argument for a quiet test](retry.md#2-the-projection-is-intrinsic-to-the-call).

Use the following outer tests.

* At each visited slot node follow its path of projections π
  from the root up to, but excluding, the node. Put H at that
  slot. Miss elsewhere. This is an inside test on c or c⁻.
* Inside, include the path of projections π to the surviving
  p leaf, with misses elsewhere.
* Before, include δ as one quiet before test.

These lists are sufficient for Y. To prove it, cut every
unvisited tagged position to b and delete the surviving tags.
Substitution in the tagged normal form proves success of
the new callback. In particular no visited descendant of a
cut is needed. In the cut inside tree the slot stops and the
p test generate all positives. On any successful assignment,
follow projections until the first H or the p leaf. Before,
the same reasoning gives all positives of the erasure from
the slot stops alone. Use the sparse move on the cut callback
with the same surviving g. Its trimmed quiet path is unchanged
by [uniqueness](retry.md#2-the-projection-is-intrinsic-to-the-call),
since a move on the cut tree also holds on the original tree.
This proves sufficiency. Keeping redundant tests does no harm.

**Path fact.** For each of these inside tests with path π,

```text
Y (Tπ(p)) = p .
```

Inside, replace the tag at the chosen position by a constant
at p and all other tags by I. Before, **first** put `λv.v p`
for g. This preserves the visits on both sides of g and
ends the combined word at p. Now cut the chosen tag to p.
In both cases the result is p by substitution. Raising
everything off the path to p gives the displayed fact by
monotonicity. The path itself lies above g in the callback,
even for a visit below g in the result.

## 4. A double call with an outer reply

Use one hole main of type C and one more `sideₐⱼ` of the
same type for every branching slot a and each of its arms j.
Use the following fixed operation, with F,f full blocks.

```text
y (λF. y (λf. main X))

Xₐ z₁ ... zₛ = Fₐ (fₐ v₁₁ ... v₁ₛ) ... (fₐ vₛ₁ ... vₛₛ)
vⱼₗ          = zⱼ             if j=l
             = sideₐⱼ F       otherwise .
```

In particular a unary is `λz.Fₐ (fₐ z)`. The call at a
disagreement uses the **whole outer vector F**, including
its unaries. Neither F nor f is in scope inside the terms
used to fill the holes. The operation with y supplied has
order at most four as a function of the holes.

**Inside.** Put the actual callback c in every hole.
If `Y c` hits, so does this operation. For any outer test
α of section 3 we have `c α = p`. In the inner callback,
a projected outer slot on its path asks the fresh slot.
Agreement continues, a different projection gives p from
the indicated copy of c, and a fresh constant answers
itself. At the end there is either a saved H, which wins
even against a fresh miss, or the callback's p leaf.
Thus as a function of the fresh slots the inner callback
is exactly `Tπ(p)` on the inside tests. To see this on
all assignments, use the reduced tree with the saved
projections, stopping at the first fresh constant or
disagreement. The path fact proves the required inner
hit. Sufficiency of the outer tests proves the claim.

**Before.** Put c in just the hole selected by its label
and c⁻ in every other hole. Use dark Y twice. For each
outer shifted test we can use the same inside argument,
now with `c⁻ α = p` and the path fact for the before call.
This even covers stops met only on a return through g.
It remains to check the outer quiet test δ.

* For Path, use main. At δ all sides give `c⁻ δ = b`.
  At each projected outer slot the inner test asks the
  fresh slot on the prescribed branch, with b on the
  others. The resulting callback agrees with C* before
  and after shifting. This gives the inner hit.
* For Exit use the indicated side alone. Its value at δ
  is `c δ = g I`. The other sides give b. Even with main
  erased the tree still has the path ρ up to the cut at g.
  On that path we obtain exactly the callback of the label
  calculation with `g I` at the selected name and b at the
  others and the end. Substitution gives the inner hit.

An operational way to read the second case is to replace
the rest of the computation at the first departure by
the complete original answer on δ. The exit calculation
only needs the path to g. The reply itself can use an
arbitrarily complicated return under g.

**Exact limit of this double call.** In a Late case the
double call misses even with c in every hole. For the
outer quiet test δ, all exits now give `g I`. First take
C* and put separate ground names on its off-path branches,
including those under g. With names b the result has head
g but is not `g I`. The open normal form must already have
that head. Under it the body is b, one of the names or has
head g, since it did not give x. Substituting `g I` for
the names cannot yield that x. This shows failure of the
inner call at δ.

Here is why the outer application cannot use some other
quiet path. In fact for this fixed Y let

```text
d = λF. Y (λf. c X)
```

with all holes filled by c. Then `d ≤ c` before and
inside. Fix an assignment α with `c α` a miss. At any
quiet fresh assignment each component of X is unchanged
from α or has become a constant miss, since a disagreement
returns `c α`. The value of the inner callback therefore
misses on every quiet test. A dark Y cannot yield a hit
on it. For instance compare at ground by requiring a miss
and at arrows by preservation of this property on denotable
arguments at this one level. A slot preserving misses is
exactly a projection or a miss. The callback preserves
misses by the quiet tests. A term over b preserves the
property by induction. This works at each level separately.

Consequently a met outer move on d would also be met on c.
By [uniqueness of the path](retry.md#2-the-projection-is-intrinsic-to-the-call)
its quiet vector would extend δ. On every such extension
the inner callback is the same as at δ in both comparisons.
Its agreeing path uses only the specified slots, and each
disagreement still gives the same `g I`, erased inside.
This contradicts failure of the inner call. The exact
limit applies to the displayed operation alone.

## 5. The bound

Follow a successful written body as in the
[saved block construction](ray.md#4-the-invariant-at-a-cut).
At a local head use its assignments. At global heads use
[sparse moves](sparse.md). A surviving g from the head
needs only inside tests on the arguments, so a before
request is lost in every child. If requests separate
between arguments there is also a strict loss. At these
steps allow one full block of new slots per child. For
heads introducing only unary and ground variables we may
always pass the slots as unaries, using a constant on a
ground slot. Consider the remaining case of a global y
where the whole nonempty before set continues. We may use
the dark Y on each before request by keeping the surviving
source just in its argument. Apply the test of section 2.

1. On agreement under g, [restart](retry.md#3-restarting-on-a-mismatch)
   on **all** branching slots with the agreed choices.
   All inside evaluations are preserved and so are the
   quiet before hits. A disagreement on the way to g starts
   again with that slot fixed. No first disagreement under
   g is needed. The fixed operation accepts separate copies
   of the argument for the restart states, with only unary
   slots. In a state pass fixed literal projections and
   unary proxies selecting the chosen arm. The sparse
   rule on that operation thus introduces no new branching
   variables. The recursive bodies are the old argument
   body with those implementations of its slots.
2. When all are Path, use [one path](ray.md#3-a-before-path-and-its-shifted-rows).
   Indeed C* has the same quiet hit and its erased positives
   are generated by the stops on ρ. Apply the sparse rule to
   C*. It gives the needed agreeing list, met by c. Use
   precisely that construction on this case, including
   its inside lemma on ordinary groups.
3. At two or more labels use the double operation of
   section 4 with a separate hole per label. Give each
   the original callback. On a before request keep g only
   in the designated hole. The operation is dark apart from
   that argument. By the sparse rule its one quiet test
   must go there. Thus on restoring all the other arguments
   we have sufficient moves with **strictly fewer before
   requests in every child**. For every existing inside
   row section 4 applies without any hypothesis on a
   common direction, since all the holes there may use
   the original callback. Use ordinary inside moves and
   keep the full arities of the new slots in each child.

For precision, maintain [compatible groups](ray.md#4-the-invariant-at-a-cut)
using the entries promised to the original written body.
A group has one dark input and never two different written
projections of one older variable. Reserve one more group
per current before request for its shifts, compatible with
that request too. A unary proxy `λz₁ ... zₛ.v zⱼ` can have
only projection j or constants on its written slot. A
fixed projection also agrees throughout the child. Hence
case 1 preserves this invariant. Case 2 is exactly the
group and record argument there. Case 3 can refine all
groups at a strict loss. Consuming a recorded block later
uses the same actual older entries. At each step the
physical implementations dominate their promised values,
also on shift. All uses of the old argument descend to its
proper body. Implementations of operations are fixed terms
outside this descent. In particular a side copy at a split
does not restart the induction on the double call.

Let B bound the number of inside assignments to a full new
block at one step, including the fixed operations. Use the
maximum of 1 and the products of `s+2` over its slot arities.
As in [the record count](ray.md#5-count-and-decision), put

```text
c₀ = 0               cᵢ₊₁ = B (cᵢ + 2q).
```

At a loss count all old ordinary groups, q reserved groups
and at most q more for immediate shifts, refining by the
new block. Use N counting all possible one-path records
of case 2 on at most `c_q` ordinary groups and q reserved
groups. These specify the global, the current before
indices, their projections and paths, and the finite paths
and termination choices for the groups, allowing absence.
Charge a full block once per such record while the before
set is unchanged and once at each strict loss. Thus

```text
d = q + (q+1) N
```

promotions suffice on each path. When only inside rows
remain use [inside synthesis](cuts.md#2-a-finite-obstruction)
based on the project's projection result using Padovani's
cellularization. With d fixed, the
[bounded promotion procedure](promote.md#6-termination-and-scope)
and [unary calculation](colours.md#6-the-finite-calculation)
are finite. They can include the finite extra operations
above. Acceptance is sound by expansion, and the descent
gives completeness on passing lists.

Use zero after a rejection. On acceptance print the answer,
expand the operations and remove the padding. For open
witnesses use the spare and collapse extra names and atoms
as in preparation. For pure ones also check inhabitation
of each original unknown type, including at empty lists.
Use the long body of an inhabitant to replace the spare,
with fresh binders. This can only improve hits. Let e be
the resulting long ground-head height and M at least one
bound the total child count per row in the
[original moves](tokens.md). A computable sufficient
bound on simultaneous local returns is

```text
q Mᵉ .
```

This bounds even all descendants across a cut. Take
maxima over preparation choices and sum across lists
as needed. The procedure makes no claim on the size
of this number.

## 6. A return through the first arm

Write L,R for the binary projections and `K a` for a
constant unary at a. Consider one binary f and two unary
slots r,t. In addition to the literals and earlier
switches in [the arm example](arm_tags.md#7-example-and-limit),
take these two supplies and their displayed callbacks.

```text
A c = c L (K (c R D (λx.c L I (K x)))) D
      c f r t = f (r (t b)) (g t)

X c = c L (K (c R (λx.c L I (K x)) D)) D
      c f r t = f (r (t b)) (g r)
```

Both give `g I`. The first r enters the R arm.
There g receives a function that sends x back through
L with r now identity and t constantly x. In particular
the return goes further along L than the initial visit.
The path to g has just f selecting R. The late word is
t for A and r for X. On both, `Y (λf r t.f b p) = b`
and the exit label is (f,R).

The older construction that asked for an answer at the
hidden letter could face a saved hit on t for A and on
r for X, with the other unary missed. Here the active
outer vector is instead the actual quiet vector, giving
`side_f,R` the whole answer. Among the outer shifts
on L is one with r identity and t a hit. In the inner
application an earlier departure gives that saved answer
p. No function needs to guess which unary was hidden by g.

**A family.** In [the 24 supplies](arm_tags.md#7-example-and-limit)
omit the last line, retain all 23 others, add A,X and add
A with L,R exchanged. Arbitrary mixtures of these 26 pass.
The finite check below tests all before successes. In
particular this family can require both projections of f
when first used under g. For instance take separate
literal supplies giving L and R and use
`g (λx.f x b)` and `g (λx.f b x)` respectively. Giving
the appropriate callback as a further global e in each
request makes `y e` one common answer.

One can also enlarge this family to **arbitrarily many
branching slots**. Choose arities s₁ ≥ 2 and s₂,s₃ ≥ 1
and any finite list of further positive arities. In
each of the 26 supplies replace the formal callback by

```text
λf r t. c (λz₁ ... zₛ₁.f z₁ zₛ₁)
          (λz₁ ... zₛ₂.r z₁)
          (λz₁ ... zₛ₃.t z₁)
          Π₁ ... Π₁
```

where each further slot takes its first projection.
Also allow **every** direct literal supply `c v` for
the enlarged type with v quiet, including arbitrary
directions on every slot.

For the first part, specializing a large callback as
displayed contracts the extra slots and retains only
the indicated arms at the first three. In the original
large call any required quiet direction must be one
of these. To justify this, take a met sparse move
on the small call and implement its tests by the
displayed assignments on the large callback. The
resulting list is sufficient on the large type and
is met there. Apply [path uniqueness](retry.md#2-the-projection-is-intrinsic-to-the-call)
there too. The two path tests commute with the
specialization. Indeed every retained path visits
the same nodes apart from the contracted slots.
After selecting the first child there, a cut on
any of the other children has no effect. The same
argument on the name test keeps the Exit label at
the first slot. Thus there are no Late cases.
All exits using the same label have only first
directions on any other slot in τ. A direct literal
success is always Path. Section 2 applies.

**A syntax check for more examples.** Consider a productive
Y with body `c V₁ ... Vₘ`. Let P be the positions supplied
by literal projections. At every remaining position i
allow D or a constant at `c U₁ ... Uₘ` satisfying

* `Uᵢ = D`,
* each U at a position in P is a literal projection
  or D.

All other U's may use arbitrary further calls, including
capture of their own ground arguments. These Y have no
Late success. To see this, follow c on the literal
projections. If it reaches g without consulting a
nonliteral, only literals can then be used to get its x,
since the other V's ignore their arguments. This gives
Path. Otherwise let i be the first nonliteral reached.
It must lead to the displayed second invocation. Its
reading must depart from the earlier path of literals
before i, since following it would get D there. At the
first departure it must take a different projection.
Consequently `Y (Bρ(p))` fails for any quiet success
path ρ. Either the outer invocation already departs
from ρ, or the second one does. In the latter case
ρ includes i, since the same c has a slot at i on
the original path. This proves Exit. With several
branching slots still check the common-label condition
or the full test of section 2.

## 7. A first departure under g

Here is a Late control from [the earlier calculation](arm_tags.md#7-example-and-limit).

```text
T c = c L (λx.c R D (K x)) D
c f r t = f (g r) (t b)
```

The path to g selects L at f and first uses r under g.
The call succeeds. The single path callback
`λf r t.f (g r) b` instead gives `g (λx.b)`, while
`T (λf r t.f p b) = p`. The departure to R must return
the x bound at that g. A reply computed only on the
outer vector cannot do this in the double operation.
This particular supply is handled together with others
by [a different construction](arm_tags.md). No one
such failure rules out a computable bound.

## 8. Checks

From the project root run

```sh
python3 -B experiments/closed_children_overnight/j_five/first_exit.py
```

* With one binary and one unary slot the [joint catalogue](catalogue.md)
  gives 285 productive dark tables. On the 4,180 successful
  before pairs the path test gives 3,432 Path, 680 Exit
  and 68 Late. Exactly 34 tables have a Late case.
  [Two slots](diagonal.md) already have a bound without
  this test.
* On one binary and two unary slots the [program](first_exit.py)
  uses all 344 before and 150 inside callback tables from
  [the earlier calculation](asymmetric.md#8-reproduction-and-limits).
  On the 26 supplies there are 1,094 Path, 130 Exit and
  528 inside successes. All survive the double call. For
  each Exit the two other choices of a sole source fail.
  On the extra T supply exactly five successful before
  cases are Late and fail the double call even with the
  original callback in all holes.
* The term checks use long forms, the three-value observer
  and head reduction. There are 24 further controls on A
  and X at widths (2,1,1), (3,4,2) and (4,2,3,2,2,2,2),
  and three positive and three negative products at J.
  The products are checked by long normalization.

This checks the local calculations. The proof of the
general implication from the finite test uses the
ordinary arguments above. There is no Lean verification
or independent review of this draft.
