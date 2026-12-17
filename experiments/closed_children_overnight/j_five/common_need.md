# A shared earlier choice in the other arguments

**Ordinary theorem for review at J.** Consider two erased
before inputs, any number of inside inputs, and parameters
with several callbacks of order at most three. A callback
can take many variables, some with many arms. The following
is one family with a computable bound on simultaneous returns.

* Each parameter that binds branching slots has one callback
  c with **one** such slot f and any number of other slots.
  It can also have **arbitrary other callbacks binding
  ground and unary slots**.
* On each initial inside input, y applied to c and the
  other arguments calls c once on a tuple of slots,
  with no further c inside the tuple. The
  unary slots in that tuple are literal identity or miss.
  The slot f can depend arbitrarily on the other arguments.
  Ground slots are unrestricted. A constant p
  supply is allowed too.
* For each such y, on **at most one** initial inside input
  can any choice of the other arguments make any branching
  slot project. Different y may have different such inputs.

There is no restriction on how often the unknown calls y,
on copying, or on using **older** variables in other
arguments. The last two conditions concern the normalized
supplies on the inside inputs. The finite test in section 1
accepts more cases, including several such inputs at a
single y. It allows several branching slots and can use the
[single-slot restarts](retry.md#5-what-remains-on-an-arbitrary-list).

The issue is the following. A fixed replacement of the
other arguments can miss exactly where a slot needs to
transmit a name. [Changing the other arguments at storage](outer_siblings.md)
treated this by restricting their types or testing a
fixed common replacement. We instead ask **which older
variables were actually read to transmit that name**.
If the same earlier variable is needed on every input
where a branch matters, use that very variable again
and skip storage. Otherwise the need for each earlier
variable is smaller. The theorem gives conditions under
which these smaller needs suffice for a fixed replacement.

This is a draft for [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9),
with [small checks](common_need.py). It has no independent
review or Lean verification. Section 6 gives a limit
to one of the tests.

## 1. Finite conditions

Use [the two levels](rows.md), [finite preparation](rows.md#3-removing-nesting-from-the-input)
and the [open and pure conventions](uniform.md#1-scope-and-the-spare).
Use long forms, αβη and fresh binders for simultaneous
substitution. Over one atom o of order one take arrow order
`max(1+domain order, range order)`. Set `S = o → o`,
`g : S → o`, `I = λx:o.x`, `J = λg.g I`. J has order four.
In a list for an order-five unknown seek one ground body
in its formal parameters (globals) and a spare b. It has
no direct access to g or p. A before request gives globals
over b,g and wants g I. A shift erases g to `λv.b`.
An inside request gives globals over b,p and wants p.
Keep these latter requests inside. Use the [hit comparisons](rows.md#1-terms-and-levels)
on denotable values, including the shift in before comparisons.

Group before requests by componentwise α-identical erasures.
Use [common sources and moves](probes.md#1-erasure-and-common-before-tests)
within each class. The two erasures are d₁,d₂. If there
are fewer classes use [restart](retry.md). If no query
over the globals returns opposite ground holes on d₁,d₂,
use [the union argument](union_probe.md). We may thus
assume there is such a query. There are r initial inside
inputs t, keeping their original indices separate.

Write `Y_s(c)` for a supplied head y with c in position i
and the other arguments s, its siblings. Each argument
binds a list of slots of types `oᵏ → o`, varying by slot
and position. A slot with k ≥ 2 branches. Its entry can be
a miss D (constant b), a hit H (constant p inside or g I
before), or a projection. A quiet entry is a miss or a
projection. A ground slot has no projections.

**Before test.** Use the [class quantifiers](outer_siblings.md#1-setting-and-extended-criterion)
on every continuing head and position with both classes.
Use the actual dark y on each class. Take arbitrary dark
siblings, and arbitrary successful c with the common
erased tree and quiet test within its class. Trim unused
quiet projections, retaining all directions used by any
member. Check either of the following.

* The first requirements under g agree per slot where
  present. Use [restart](retry.md#3-restarting-on-a-mismatch).
* Every branching slot of the active callback is needed
  in opposed directions on the two classes, first under g
  in both. There is at least one such slot. Apply the
  inside tests below for this head and position.

In the second case the paths to g consist entirely of
unaries. A slot first required under g in one member
cannot be early in another member of its class because
the early paths agree. Nonbranching positions and the
siblings may bind arbitrarily many slots. Optionally
[edit one slot at a time](first_difference.md#4-counting-and-a-weaker-test)
before reaching either alternative. Check the alternatives
on the resulting finite collection of heads as well.
Here only **original** applications of globals in the
continuing body start new checks.

**Probes.** At an initial inside input t choose the actual
y and vary its siblings s over all denotable values.
For a list σ of distinct slot names, each with a chosen
projection, let `Tσ(z)` denote the callback following σ
to z with p on every other arm. There are no ground
slots on such a path. Write U for an initial unary word,
also denoting its action on a ground term. With distinct
fresh ground names let the first branching test be

```text
Y_s(λslots. U (f z₁ ... zₖ)).
```

Call a result zⱼ named. Count t in D(y,i) if a named
result is possible for **some** U, f and s. The word
U need not be the same at different inputs. Test the
following two conditions at every t.

1. `Y_bottom(λslots.p) = p`, where bottom sets every
   sibling to a constant miss. Whenever `Y_s(U z) = z`
   for some s, require `Y_bottom(U p) = p`. The callback
   abstraction is understood.
2. Suppose `Y_s(Tσ(z)) = z` for some s and σ beginning
   with U then f at j. If the first branching test on
   **any** siblings s′ gives zⱼ, require
   `Y_s′(Tσ(p)) = p`.

In the introductory family a path to a name must use
only transmitting unaries and a possible projection of f.
Thus 1 and 2 hold. For several branching slots, condition
2 can require that later slots keep transmitting after
the first has selected its arm.

**Choosing between the two before classes.** For
each subset U of D(y,i), including the empty subset,
require at least one of the following.

* A query separates d₁ and d₂ and returns p or a hole
  on every t in U. Use two fresh ground holes.
* For every **proper** subset V of U we can prescribe
  also the directions on V. More precisely, for any
  arity k ≥ 2 of a branching slot in the finite library
  and any choice of one of k holes on each t of V,
  there is a ground query on k holes. On d₁,d₂ it
  returns the first and second hole respectively.
  On t in V it returns the requested hole or p.

Use only the globals, b and the indicated ground holes
in these queries. Renaming the two distinguished arms
or permuting all arms is harmless. These are [finite
positive tests](cuts.md#1-a-fixed-finite-family-of-global-tests).
For example, on t send p at a required hole and b
at the others. For an unspecified direction send p at
every hole. The tests on probes are finite too. To
identify a particular name first test with all holes
b to exclude p and then with just that name set to p.
Use the [finite denotable tables](rows.md#2-computing-the-finite-data)
for all application tests. When D(y,i) has at most
one member the query requirement follows from separation
on d₁,d₂ alone.

## 2. Which rows can need a projection?

Until either before class is lost use the [written and
implemented variables](ray.md#4-the-invariant-at-a-cut).
The written ones are the variables in the witness followed
for the existence proof. Give them promised entries, and
maintain terms on the actual physical variables dominating
these promises. Do all readings below on the written data.
They will be valid lower bounds after implementation.
In particular we maintain the following.

* Every written branching variable x projects on d₁,d₂,
  to different arms. This is about **written** variables,
  not the extra variables used in implementing them.
* Keep one ordinary inside group for each initial t and
  one reserved group for shifts from each before class.
  A group has one global input. At each written variable
  its projections within the group agree when present.
  Constants can vary. In a reserved group include the
  before quiet entries in this agreement.

At a step under the second before alternative the active
callback is M. On either class a its before path to g
is a unary word Wₐ. Its shift is that word on b.
On any row of the associated reserved group it becomes
a prefix of this same word ending at b or p. Indeed
normalize M after supplying the shared dark globals,
leaving old names and the fresh slots free. Every old
variable reached on the way to g transmitted there.
On the inside row it either transmits the same way or
cuts the path by a constant. In particular **no branching
slot is needed on reserved rows or new shifts**.

On each ordinary group apply the [path construction for
varying siblings](outer_siblings.md#ordinary-inside-groups)
using the written M and siblings. We recall just the
selection of the path. Normalize the arguments after
supplying the globals but keeping the old variables free.
At each old variable follow its one common direction,
choosing any if there is none. Actual rows may cut to
b or p there. This gives a common tree for each argument
up to such cuts. Remove repeated fresh reads along each
path by following the previous choice. At a prefix σ,
consider members whose active tree follows it and reaches
a next slot w. This w is common among them. Probe those
members with `Tσ(w z₁ ... zₙ)`. A result is p or a name,
since putting all names p improves the active tree.
Named results agree by [agreement of holes](siblings.md#3-a-path-in-a-family-of-partial-applications).
Extend by w at that arm if a name occurs, otherwise stop.
Also stop when no member remains at the prefix.
Write ρₜ for the final path.

Let U comprise groups where ρₜ contains a branching slot.
Take its first one f, with initial unary word W and arm j.
In this group call a row **participating** if its tree
reaches f and the first branching test at W,f on its own
siblings is named. By construction the name is zⱼ and
there is at least one such row. Thus U is contained in
D(y,i). In groups outside U there is no such row.

We can give the active argument sufficient fresh tests
with **no projecting branching entry except on participating
rows**, when no extra outer call is used. Indeed if the
tree stops before any branching slot use the original
positives with all branching entries D. If it reaches
f after W but the answer to that probe is p, then
`Y_s(W (f b ... b)) = p`. Use the unary stops up to f
and the final f hit. These tests are met by the written
argument and suffice by the displayed equality. At a
participating row use all original positive tests.
For reserved rows and shifts use the preceding paragraph.

## 3. Test the dependence on an older variable

Consider a group in U. Make the **common siblings** by
putting the common projection for each older written
variable (any if absent, I for unaries, b for ground).
Supply the globals at t. In this common tuple the
first branching test of section 2 still selects zⱼ.
The probe with `Tρₜ(z)` also gives z. To see the latter,
at the last extension the selected name was returned by
some member. Put p on the other arms. At the common
siblings the same name survives.

Here and below use this fact about common siblings.
Give each older variable a fresh unary tag applied to
the result of its chosen projection, to b at ground.
With these tags free the normalized probe is a word of
tags ending in b, p or a name. A row projecting uses I
at that tag. An assigned constant is obtained by using
a constant tag. This represents even a miss at a variable
with no common projection. Hence every named result on
a member is the common endpoint. Every old tag occurring
in the word must pass on **every** member obtaining a name.

For each old branching x, put t into Vₓ when its tag
occurs on the first branching test in this group. Then
Vₓ is a subset of U. We need the containment

```text
old branching tags on Tρₜ(z)  ⊆  old branching tags on the first test .
```

Otherwise change just an extra tag to constant b.
It leaves the first name unchanged, but makes the
full probe return b even with z set to p. These are
legitimate sibling values, since the change just makes
an old variable constantly b. This contradicts
condition 2 of section 1.

Use the following alternatives.

1. If a separating query is usable on U, use it.
2. If `Vₓ = U` for some x and U is nonempty, use x.
3. Otherwise replace the older variables to make fixed
   outer siblings as below.

In the first two cases we have one choice O over the
older context returning opposite ground holes before
on the dark inputs and p or a hole on **every
participating row**. For x, send the two holes at
its two distinguished arms and either hole elsewhere.
All participating rows project at x by the tag argument.
The projected choice is common wherever it projects
in a group.

In case 3 every Vₓ is proper in U. For each x take
the fixed query of section 1 with its two prescribed
before directions and the common specified direction
of x on each t in Vₓ. On those t the query can also
answer p. In the written siblings, replace x by
this query. Put every old unary to I and ground to b.
There are no other kinds of older written variables.
Use the resulting siblings only at the **outer** call,
writing Y* for the partial application.

* On the dark before inputs all previous branching
  projections are unchanged. Replacing a missed unary
  by I only improves a sibling. Thus the same sufficient
  before test works at Y*.
* For t in U the full probe with z set to p still
  gives p. Every old branching tag on this reading
  has its projection preserved or improved to H.
  This argument can first keep all used projections,
  make the other arbitrary replacements off the reading,
  then improve some projections to H. A replacement off
  the reading need not be a constant. In the original
  open first-order tree a change at an unvisited node
  cannot change the chosen path.
* At other t, use condition 1 on the empty path or
  on the named unary path ρₜ. It gives
  `Y*(Tρₜ(p)) = p` independently of the siblings.

The potentially large terms here prove existence
only. For each sibling separately synthesize a fixed
term on the globals and b passing **all positive
inside tests** of its constructed value at each dₐ
and t. These lists are bounded and effective.
At the dark assignments the [erased argument lemma](sparse.md#1-inside-observations-of-an-erased-argument)
transfers the improvement before. Take one answer
per feasible list. Thus all Y* needed for storage
come from a finite library independent of the number
of older names.

## 4. Realization and bound

In cases 1 and 2 use **no** outer block. Use the
tests at the end of section 2. Take A answering the
active child's inside obligations including the shifts,
using the unmodified child for existence. For each fresh
branching slot f with prescribed arms i,j before, write

```text
u z      = f z ... z
vₖ z     = f A ... A z A ... A       (z at k)
X z₁ ... zₙ = u (O (vᵢ zᵢ) (vⱼ zⱼ)) .
```

Here and below O chooses its first argument on d₁.
On quiet tests u transmits and O selects the required
arm whose v transmits. This persists on shift. Inside,
a fresh H wins. At a fresh projection the row participates.
If O projects and selects that arm, promise the same
projection in the written body. Otherwise promise H
since O already hits or the selected v returns A.
All promises improve the original required entries.
At D use D. Thus each new written branching variable
has the two specified opposed directions before and
at most one projecting direction per group. This works
simultaneously for any number of fresh branching slots
because **every** fresh projection is on a participating
row. Use ordinary fresh unaries and encode ground slots
by constant unaries read at b.

In case 2 do not introduce O as an arbitrary operation
depending on unbounded older data. On the dark before
rows require its selected holes. On a participating row
require the hole selected in its group or p. On any row
where a hit was specified require a hit at two b's.
The old implementation proves existence. Apply [inside
synthesis and factorization](outer_siblings.md#2-a-projection-with-a-unary-guard)
to get `G(P₀(l,r))` satisfying these requirements, with
fixed P₀ over the globals and retained blocks and one
unary G using old word places. This also handles any
increase from old promises to actual implementations.
The comparisons above concern arbitrary arguments, so
substitution below binders and multiple uses are valid.

In case 3 use [storage with changed siblings](outer_siblings.md#4-one-slot-in-each-of-the-other-callbacks).
For clarity, its two required conclusions are exactly the
ones in section 3, for the paths chosen **at this step**.
The same quiet move and unary stops work on each dₐ for
Y*. On each ordinary group the minimal positives of
`Tρₜ(p)` suffice for Y*. There is no need to transfer
any further names to Y*. The inner call still uses
the actual siblings.

At first placement apply Y* to a callback taking a
block F, with the real inner call at its body. On reuse
use just the inner call with the retained F. Combine F
and fresh f as in [the fresh-first table](siblings.md#2-the-fresh-test-goes-first).
A fresh constant wins, then a saved constant, and
disagreeing projections give a hit on existing rows
by a separate inside answer at the parent. Keep only
the path projections as written promises. For each
saved test in the minimal positives above the [fresh
comparison](outer_siblings.md#ordinary-inside-groups)
gives sufficient inner tests for the current M on
each member with these promises. The comparison uses
only the inner probes on participating prefixes.
On each before class use the quiet assignment in both
calls and the stops on the early unary path. On a
saved shift stop the inner test uses stops or the path
to its end. The same [reserved group comparison](outer_siblings.md#before-and-reserved-groups)
applies on earlier shifts, and a later shift inherits
the saved quiet entry. No branching projection is needed
there. Implement real siblings by their original positive
tests on all existing inside rows and at the erasures
as in [the earlier descent](siblings.md#5-descent-and-bound).

Start a record for each case 3 step, including head,
position, before quiet tests and paths, the choice of
Y*, and the path or absence at each initial inside index.
There is a finite computable overestimate N of records.
A repeated record can use its saved block because its
sufficient outer tests coincide, regardless of changes in
the real siblings. No ordinary group can acquire rows
from another input or reserved group. When all late
requirements agree use restart, retaining only new unary
and ground variables. Local steps and such restarts
preserve the two invariants in section 2. Cases 1 and
2 do not use any new raw blocks.

At any ordinary loss of a before class charge one full
block to each child. With only one class all later
conflicts disappear by the common quiet assignments and
restart. Thus **N + 2** promotions suffice per path.
This is induction on the before count, original global
depth and syntax size at locals, with the finite restart
measure at a single global head when necessary.
Implementations for old written variables are made
from fixed first-order heads over the bounded retained
blocks and unary names. The [bounded shapes for the
inside auxiliaries](colours.md#3-a-finite-list-of-operations-for-the-syntax)
include arbitrary words of old unary names. Thus the
[bounded promotion calculation](promote.md#6-termination-and-scope)
applies. It decides the covered lists.

For q original before requests and r inside requests
take zero on rejection. Otherwise obtain a witness,
expand, substitute any pure inhabitant for the spare
as required and long-normalize. At ground head depth h
with B ≥ 1 bounding [original tests per child per row](tokens.md#2-a-smaller-kind-of-move),
`(q+r) B^h` suffices. Apply this to the alternatives
of the finite preparation as usual.

## 5. An example using an earlier slot

Write `P = o → o → o`, `C = P → S → o`. Let
`w : C → o`, `y : C → P → o` and `e : P → S → S → o`.
Their orders are four, four and three. Thus this body
abstracted over them has order five. K forms a unary
constant. L,R are the projections.

```text
w (λx s. y (λf u. e f s u) x)

       w c                 y c d                e f s u
A      c L I               c d I                g (λz.f (s (u z)) b)
B      c D (K (c R I))     c D (K (c d I))      s (u (g (λz.f b z)))
T      c L D               c d D                f p b
T′     c D I               c D I                p
```

The results are g I, g I, p and p. At both w and y
only T can require a branching projection inside.
Thus the introductory conditions apply. At y the
first branching test on T reads x in the other argument.
This is case 2. Use x again, giving its two arms the
two corresponding v results. In particular x = L here.
At T′ the result is independent of x and f.

The two dark inputs are separated by
`w (λf u.u (f l r))`. However, **no fixed sibling
term in the globals and b** can supply the two required
directions before and transmit either arm on T. Use
the [three-coordinate relation](first_difference.md#5-a-limit-to-the-choice).
If none of three ground results is b the first two must
agree. Both w and y preserve it because B gives a miss
in the first slot of the outer call and T gives a miss
in the second. For e the first erasure always misses.
Thus the relation holds even if the putative replacement
uses w, y and e repeatedly. The desired answers at l,r
would be l,r and a non-b value, a contradiction.
This excludes a particular fixed replacement for y.
It does not exclude a different outer head.

## 6. Why the longer path is tested

The first branching test alone can overlook a later
use of an old variable in a sibling. At an inside input
take `y c d = c L d` with d unary and c of type C.
Both I and D for d give l on `λf u.f l r`. On the longer
path `λf u.f (u z) p`, I gives z and D gives b.
Thus the named result on this path can impose a new
requirement at the sibling even with the first choice
fixed. This fails condition 2. No claim about other
ways of solving that example follows.

Run `python3 -B common_need.py` for the typed examples,
the tag comparison on finite probes and the calculations
on fresh projections. The remaining question includes
longer paths with new dependencies and collections
of inputs where a proper subset of the needs already
has no common fixed reply.
