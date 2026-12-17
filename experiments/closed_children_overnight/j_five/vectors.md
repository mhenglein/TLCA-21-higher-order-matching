# Keeping a choice on each subset of the inputs

**Ordinary theorem for review at J.** With two erased
before inputs and **any number of initial inside inputs**,
the finite test in section 2 suffices for a computable
bound on simultaneous local returns. The inside inputs
can all distinguish one another. The test concerns the
supplied functions. No bound on the witness, on previous
variables or on the number of rows descended from each
input is part of the test.

For example allow a single argument c binding any number
of branching slots and any number of unary and ground
slots. The other arguments can bind any numbers of unary
and ground slots. At each inside input use either

```text
c d₁ ... dₘ D ... D
c D ... D ... (K (c d₁ ... dₘ ... I ...)) ...
```

where the first m slots branch. In the second line one
unary in the outer call returns the inner call, where
that unary is I. All other unlisted slots miss. K makes
a unary constant, D a miss. The d's may depend on the
other arguments in any way, but do not use c here.
They can vary independently, including new uses of older
variables on the **second** or a **later** branching slot.
There can be any number of such parameters and any others
binding no branching slots. At m = 1 the before supplies
are arbitrary. For m > 1 in this example assume that
no slot can have a common early arm as specified in
section 2. This includes before pairs with wholly
opposed literal projections.

The [earlier count](domains.md) allowed two sets of inside
inputs and required all older choices on a path to be
visible by its first branching probe. Here we keep an
extra record for **each nonempty subset** of the inside
inputs needing a fresh choice. A choice within a subset
is now a vector of directions. If a new choice depends
on an earlier one on the whole subset, it can reuse
**any** of the earlier vectors there. If it depends on
the earlier choice only on a proper subset, that smaller
problem already has a bound. Making this reasoning valid
requires a separate call for a subset, with a proof that
the call is harmless on the **other** inputs.

This is a draft for [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).
It relies on the linked ordinary arguments. The [local
checks](vectors.py) do not constitute independent review
or a Lean verification. The general bound is open.

## 1. Data at a call

Use [finite preparation](rows.md#3-removing-nesting-from-the-input)
with simultaneous capture-free substitution, long forms
and αβη equality. Use one atom o of order one and arrow
order `max(1 + domain order, range order)`. With
`S = o → o`, `g : S → o` and `I = λx:o.x` the target
`J = λg.g I` has order four. Unknowns have order at most
five, with arbitrary duplication, nesting and erasure.
The [open and pure conventions](uniform.md#1-scope-and-the-spare)
apply. At one prepared list seek a ground body over the
formal parameters (globals) and the spare b. Before, give
the globals terms over b,g and require g I. Inside give
them terms over b,p and require p. The body cannot name g
or p directly.

Identify before inputs with identical componentwise
erasures in long form up to α, replacing g by `λz.b`.
Allow at most two classes with dark tuples d₁,d₂. Leave
all r initial inside requests inside, with indices t.
Use [positive comparisons on denotable values](rows.md#1-terms-and-levels),
including the shift to the erasure for before comparisons.

At a global y write `Y_s(c)` for its supply with argument c
active and its other arguments (siblings) supplied by s.
Each argument is a callback binding a list of slots of
types `oᵏ → o` for varying k ≥ 0. When k ≥ 2 the slot
branches. A slot can project, miss at b (D) or hit
(H, constant p inside). A quiet tuple has no hits.
The diagonal of a positive-arity slot applies it to
copies of one argument. It transmits at a projection and
gives the corresponding constant at D or H.

Use exactly the [before quantifiers and preliminary reductions](domains.md#1-finite-hypotheses)
through the last restart or class removal. In brief, use
one common met sufficient move per erased before class,
with the quiet tuple trimmed to all the readings up to g
and then down to its bound variable. Keep all the
positives of the erasure. When possible
[edit a slot](retry.md#5-what-remains-on-an-arbitrary-list),
also in siblings. Check the resulting finite library.
If an early direction is missing on the other class
[remove a class](union_probe.md#3-removing-one-class).
There is also a stopping option **before** editing.
When all branching
slots are at i and none is read on the way to g on
either quiet test, keep this head. A slot with two
different quiet projections is called opposed. Keep
the remaining branching slots as well, each with
one preferred arm, the one projecting if specified
and an arbitrary one otherwise. Use this option only
if some slot is opposed. It suffices to find a passing
alternative at each simultaneous before test. For an
edit require success on all the subsequent tests at
its resulting head. The edit measure decreases. If no
alternative passes the criterion gives no verdict.

No test below is needed on a loss of a class, with no
branching slot left or if [no query separates the two
dark inputs](union_probe.md).

Thus it remains to check a head and an active position
i keeping both classes. Every branching slot
still present is at i. Every opposed slot has its two
quiet projections first used under g. If all possible
edits were made, every branching slot is opposed.
Denote the quiet tuples by δ₁,δ₂
and the slot words in c up to g by W₁,W₂. Take first
readings. These words consist only of unary slots which
transmit on **both** quiet tuples.

### Named paths

A path ν is a list of distinct positive-arity slots
with specified projections. `Bν(z)` denotes the callback
following that path to a fresh ground z, giving b on
every other arm. `Tν(z)` gives p off the path instead.
We call ν named on s at t if `Y_s(Tν(z)) = z` there.
This is equivalent to `Y_s(Bν(z)) = z`. Give all
the other leaves distinct fresh names. The normal
answer can only be a name, b or p. If putting p at
these leaves gives z, the answer was z already. The
converse uses b instead. Every prefix is named on
the same s. For T at p the shorter test is higher.
At b it is lower. Hence the answer on the shorter
test still distinguishes b and p in the named hole.

A **base record** R consists of the head, position,
quiet tuples and W words, with one path ρₜ per t
named on some denotable siblings there, or a marker
for absence or only idle rows. Include all these
possibilities in the test. An idle row is one where
`Y_s(λslots.b) = p`. For an opposed slot w let
`A_w` be the indices t at which ρₜ contains w at
one of the two before arms. At such an index write
`aₜ(w)` for the associated class, 1 or 2. The two
directions always mean **classes**, even at slots
whose arm numbers differ.

## 2. Finite test

First require `Y_bottom(λslots.p) = p` at every t
at the head and position being checked. Here bottom
gives every sibling the constant b.

For each base record R, opposed slot w and nonempty
subset G of `A_w` find the following finite data. They
can be different for different triples (R,w,G).
When there are several successes fix the first by a
fixed enumeration.

* For each present t, including idle markers, choose a
  path μₜ with `Y_bottom(Bμₜ(p)) = p`. For each t in G
  also choose a path ηₜ. Whenever the prefix of ρₜ
  **through w** is named on s, require that ηₜ is named
  on the same s. This is for all denotable s at t.
* At each positive-arity slot v choose a word `Dᵥ`
  of diagonals on slots of the saved block C. Use I
  for the empty word. Also choose one binary expression
  `P(C,l,r)` over the slots of C, b and the two ground
  holes. It is a finite tree of slot tests. Test these
  words and the expression as follows.

The tests of a path π are the following assignments to C.

```text
pass a strict prefix by the indicated projections, then H
pass the entire path by the indicated projections .
```

Unspecified slots take D. These are the minimal positives
of `Bπ(p)`. In particular there is **no** off-path
projection at a stop. A word at such a tuple either
passes or has the constant of its first nonpassing
entry. To scan a path, read its slots in order, applying
the word at each slot until a constant is found.

1. **Before.** At δₐ every word at a projecting slot
   passes and P selects the hole for class a.
   On every path test of Wₐ the scan of Wₐ never
   first stops with D. If the path test stops at H
   then this scan must also stop at H.
2. **Inside.** At every present nonidle index t,
   scan ρₜ on every test of μₜ, and also on every
   test of ηₜ if t belongs to G. The scan must
   pass or first stop at H.
3. **Taking the choice.** At t in G on every test of
   ηₜ, if the scan passes up to **and including** w,
   P must give H or the hole for `aₜ(w)`.

No data are needed for an empty G. All these tests
are finite. Remove repeats in words. In P prune
repeated slot tests on each path by taking the earlier
arm. No slot is assigned a nonconstant except a
projection. This preserves all tests, bounding tree
height by the number of slots. Use [denotable tables](rows.md#2-computing-the-finite-data)
for the applications. A ground result over b,p,z is
z precisely if it changes from b to p when z does.

### A simple way to pass

The following conditions suffice. Let Uₜ be the initial
unaries of ρₜ up to the first branch, or all of a unary
path. At a marker use the empty word.

* No named path has a unary after a branching slot.
* `Y_bottom(Uₜ p) = p`. At each t in G, if the prefix
  through w is named, so is `Uₜ (w,j)` where j is
  the specified arm at w. Here and below omit the
  slot abstraction in a path expression.

Take μₜ to be Uₜ and ηₜ to be `Uₜ (w,j)`. Put the
one-letter word checking v at each unary v, the
empty word elsewhere. Use C's slot w with l,r
on its before arms and b elsewhere for P. On ηₜ,
passing through w in the scan means all Uₜ passed
so w hits or gives its prescribed projection.
All other checks follow by scanning the unary
letters in the same order.

In the introductory family the first line of supplies
admits no named unary. In the second the indicated
unary must come first for any path to a branching
slot. Otherwise the outer call gives b instead of z.
On using that unary the inner call has only one
transmitting unary and the indicated d's, independent
of c. A named path needs the actual projection at
every branching letter in it. Hence it can omit
all such letters except w. Both required unary
tests succeed with the other arguments missed.

For m > 1 assume the following additional condition in
the introductory family. In the before tests using
the original head and continuing in c, if a branching
slot is used up to g by one class, the other trimmed
tuple does not have that same projection there.
Then remove a class at this step. Otherwise, if no
branch is used up to g and at least one is opposed,
take the stopping option above. When no slot is
opposed edit them all at once by [restart](retry.md#3-restarting-on-a-mismatch).
The before tests continuing at another argument use
this same edit since no branching slot there is needed
under g. This explains why one can test the displayed
forms directly. For one branching slot, an early use
already precludes opposed first uses under g. The
restart edit removes that slot whatever its earlier
arm. In particular the claim of arbitrary before
supplies for one branching slot needs no further
hypothesis on the edited heads.


## 3. Reading the written solution

We use a successful written body for the existence
proof. Give each written variable promised entries,
implemented by terms on physical variables which
dominate those entries. This includes shifts from
before. Keep ordinary rows for the descendants of
each t and reserved rows for shifts from each before
class. The latter do not count among the r indices.
The old assignments on an inside row persist on its
descendants.

A nonopposed branching variable made at the stopping
option is written henceforth with a unary guard and
its preferred arm. More precisely later uses of
`x(z₁,...,zₖ)` expand to `u(zⱼ)` with a fresh unary
u and the preferred j. Section 5 gives its entries.
Thus every **remaining** written branching variable x
has two opposed before projections. Where x projects
on reserved rows it agrees with its before class.
At a single index t, every ordinary projection of x
agrees with one before arm, common to all those
projections. Its class is the direction of x at t.
A written variable may miss or hit on other rows
of the very same index.

### The extra information

For every written branching x and **every nonempty
subset G** of indices on which x has a projection
somewhere at each index, maintain a list of labels.

* A label has support G, a direction vector in
  `{1,2}ᴳ`, a domain and one expression on the two
  ground holes. It selects the prescribed hole for
  class 1 or 2 on the corresponding dark quiet data.
  On each t of G in its domain it selects the hole
  of its vector at t or gives H. The domain is a
  predicate on retained entries and t, used only to
  justify comparisons.
* **Every** row of t in G projecting at x lies in
  **every** listed domain for G. Some label has the
  direction vector of x on G. Other labels can have
  other vectors. Keep also each listed label's
  earlier citations with the **same** support G, as
  specified in section 6.

No list is needed initially. On passing to fewer rows
or extending them by further tests keep the lists for
all subsets still relevant. Entries used to define a
domain are fixed on each descendant. No new ordinary
indices or projections of old x are introduced by
the construction.

### At a head

Use [the ordinary descent](short_save.md#at-a-global-step)
and section 1. At a loss of a class use a full fresh
block if needed. With at most one before class use
[the restart argument](retry.md). We assume no
older written branching variable was read up to g
in the **parent** on either class. Such a direction
would already permit [class removal](union_probe.md#3-removing-one-class)
there since the two old directions are opposed.
Without a separating query on the erasures use
[the union argument](union_probe.md) from the start.
Thus when needed we have a global separator which
can choose the two holes on d₁,d₂.

On ordinary row j use its actual written siblings
and active callback c. If nonidle, read the
[named path](short_save.md#the-path-for-one-row)
of c. Start with the empty path ν. At a fresh
slot v of c after ν ask for `Y_s(Tν(v z₁ ... zₖ))`.
On a name extend the path by that direction, on p
finish before v. A miss would contradict success.
At an endpoint it must be p. A repeat takes its
previous arm. Call the resulting path ρⱼ, and
use a longest such ρₜ at each t with nonidle rows.
With no nonidle row use the markers of section 1.

At each **single** t these paths are prefixes of
one list. To recall the reason, give the older
variables their common projections, arbitrary ones
if absent, and b at ground. Actual assignments cut
this tree at constants. Thus each reached fresh
head after an agreed prefix is determined. In the
siblings wrap the result at each old variable in
a distinct unary tag. With tags free a probe with
constant or named leaves gives a word of tags on
b, p or a name. A named result on the actual row
requires every visited tag to transmit. Thus the
next direction, when named, is common too. See
[the tag argument](short_save.md#compatibility-across-inputs).
No comparison between different t is needed here.

For any probe named by a row at t write Z for the
set of older **branching** tags read in its siblings.
Every row naming this probe projects at each x in Z.
The set is intrinsic at t given the written siblings
and common directions, by the same tag argument.
If a tag at ground had been reached, no row could
have given a name. Replacing the off-path p's by b
in a named reading does not change the tags. Indeed
leave both tags and off-path names free in the
argument of section 1.

### Substituting in the siblings

Take a collection of named probes at specified
indices. For each older branching x let Tₓ be
the indices at which one of these probes reads x.
All indices of Tₓ have a projection at x somewhere.
Where Tₓ is nonempty choose one of x's labels on
**exactly** Tₓ giving its vector. Route its two
holes to x's two before arms. If Tₓ is empty use
the global separator similarly. Put I at all older
unaries and b at older ground variables. Make
the replacements throughout the siblings. Call
the resulting application Y⁺.

This gives the original or better siblings on
dark quiet assignments. At a named probe at t it
gives a hit with endpoint p and off-path b whenever
the row lies in the chosen domains of the tags
**of this probe**. Indeed those tags give their
common direction or a hit, and unaries transmit.
The unvisited entries are immaterial. Indeed change all
unvisited tags to constant b. This leaves the same
named answer since none appeared in its tag word,
and gives D at every corresponding old variable.
Now put p at the endpoint. Allowing arbitrary
entries at the unvisited variables and raising any
visited projection to H can only improve the result. This reasoning uses the row's
membership in fixed domains, **not** transmission
by a written variable on that same row.

## 4. Two kinds of saved calls

The two kinds use different replacements for the
siblings. Each new call saves one full block at its
**first** placement. Later uses of the same record
use that block without another call. All records
here refer to one descent along a syntax path.

### The joint block F

Take every prefix ν of every nonidle ρₜ, including
the empty path. These are the probes for the
substitution of section 3. For each (t,ν) record
the set of chosen labels of all branching tags of
that probe. The joint key consists of R and this
array of sets.

Use one Y⁺ to bind F. At an ordinary row of index
t with a nonidle path, pay for the path tests of
the longest prefix π all of whose prefixes have
their recorded domains satisfied there. Use the
empty test path when even the empty probe lacks
the domains, or at a wholly idle index. In the
empty case the first requirement in section 2
suffices. Otherwise use the substitution result
at π. Paying means these tests on the argument
suffice for the hit, by the comparison order.

At every nonidle row j this π extends ρⱼ. Indeed
that row names every prefix through ρⱼ and thus
projects at each of their required tags. This
argument also works on **reuse**. All the relevant
domain predicates and paths are in the joint key.
A present row descends from one at first placement,
with all entries of the defining domains unchanged.
A row may now read further than its ancestor did.
The saved tests paid through π, which depended on
the domains and paths, not on the ancestor's own
reading length.

### The block C for a subset

For each triple (R,w,G) in section 2 take just the
probes ηₜ for t in G. They are named, since the
longest path at t names the prefix through w.
Make a **new** substitution as in section 3. Thus
each nonempty Tₓ is a subset of G. For each
nonempty T contained in G let

```text
L_T = union of the entire lists of x on T
      for the branching tags with Tₓ = T .
```

Use the empty set for an empty union. Put L equal
to the union of these L_T. Labels carry their
support, so L determines all the L_T. The key for
this block is `(R,w,G,L)`. In particular it does
not include the joint key.

For t in G define A(t) by requiring the domains
of **all** labels in L whose support contains t.
Every row naming the prefix through w satisfies
A(t). Indeed by the check on ηₜ it names that
probe, hence projects on all its older branching
tags. Each list included in A(t) comes from
such a tag. On any row at t satisfying A(t), the
specific labels chosen in the substitution are
available. At this Y⁺ use the path tests of

```text
ηₜ    for t in G on A(t)
μₜ    otherwise .
```

This suffices by section 3 in the first case and
the bottom test in the second. At a repetition
the same tests of C are still available. A(t)
is unchanged on descendants, with no dependence
on which tag used which label. In particular an
index outside G has its μₜ test even when the
new joint key refers to completely different
labels there.


## 5. One simultaneous implementation

Nest all the first placements at this step, in a
fixed order, around the actual fresh call.

```text
Y⁺₁(λC¹. ... Y⁺ₗ(λCˡ. Y(λh. M with the new slots implemented)) ...)
```

This notation includes F among new placements if
needed. Each Y⁺ has the original parameter and its
own siblings of section 4, independent of the new
bindings. Y has the actual siblings. All further
occurrences are inside M. Use fresh variables for
each copy. A nested expression used here can
duplicate or erase the enclosed call.

For each slot v of positive arity let Jᵥ be the
composition, in a fixed order, of the words Dᵥ
for **all** subset blocks of this step, using each
on its designated C, possibly saved much earlier.
Use I for an empty composition. Let E solve the
existing ordinary and reserved inside rows at the
parent. The written solution shows existence.
Use these replacements, where h is the fresh block.

```text
unary v      Xᵥ z = hᵥ (Jᵥ (Fᵥ z))
ground       Xᵥ   = hᵥ
branch v     u z  = hᵥ z ... z
             vᵢ z = hᵥ E ... z ... E              (z at i)
             Xᵥ(z₁,...,zₖ) = u (Jᵥ (Fᵥ b₁ ... bₖ))
             bᵢ = vᵢ zᵢ   at the two before arms if opposed,
                           at the preferred arm otherwise
             bᵢ = E        at every other arm .
```

For a nonopposed slot this depends on only the
preferred argument, so it gives the unary guard
of section 3. Only unary names are needed from h.
A ground entry can use a constant unary applied
to b. For any retained F the reading uses the
**joint** key, regardless of the separate C's.

### On ordinary rows

Take no fresh tests on idle rows. On a nonidle
row j use the minimal positives of `Tρⱼ(p)` if the
reading ended at p, or of `Tρⱼ(v b ... b)` if it
stopped before v at a p probe. These suffice for
the actual call by the reading. They permit fresh
stops by H or an off-path projection. In the second
case they require H at v if the whole path passes.

Read the written callback. Its joint path tests
extend through ρⱼ, allowing a stop at H. Every C
scan of ρⱼ passes or stops at H by section 2,
because this is a prefix of ρₜ. Interleaving the
scans in Jᵥ cannot introduce a first miss. Such a
miss would require an earlier hit in the **same**
scan at some earlier slot, which would already
have ended the reading. Within one slot an
earlier H in its word also wins.

At a fresh H, that hit wins immediately. Against
a fresh projection a first word hit or a joint H
wins. With all of these passing, F gives the
indicated projection. A fresh disagreement yields
H by the vᵢ test with E. At an arm outside the
displayed choices E gives H in any case. Otherwise
the two slots transmit the named direction. If
nothing stopped, the original p endpoint suffices.
The unextended last slot, possibly ground, only
needs a fresh H. All these comparisons are on
arbitrary ground arguments. They are valid under
binders and on repeated uses.

Promise to the written callback only the passes
taken on the path and its first necessary hit,
putting D elsewhere. In particular a projection
promised at an opposed w on row j of index t
has the following consequences.

1. `t ∈ A_w` and its direction is `aₜ(w)`.
2. The row named the prefix through w, hence is
   in A(t) for each applicable subset G containing t.
3. Every applicable C scan passed through w,
   including the test made **at w**.

This is a statement about promised entries on the
descendant rows. Physical assignments may give more
hits. No expression branches on these promises.

### Before and on reserved rows

We spell out the comparison since several saved
calls may be inserted at once. On a quiet assignment
use the same δₐ at every block. The replacements
transmit wherever required, by test 1 in section 2
and the two-arm or preferred-arm rule. Each outer
application has at least the original dark siblings
and can use the same sufficient move.

On the erasure of the before callback the entire
requirement is a stop on Wₐ, with identities earlier,
H at that stop and D elsewhere. On an older reserved
row the actual callback is a prefix of Wₐ ending in
b or p. These are [the unary comparisons](short_save.md#before-and-reserved-rows).
For clarity, every outer Y⁺ on an older reserved
row of class a satisfies

```text
Y⁺(λslots. Wₐ p) = p .
```

Put p for the surviving g in the successful parent
and miss at all older opposed branching variables.
This preserves the head, since none was read before
it. The diminished active callback is bounded above
by Wₐ applied to p, possibly after an earlier cut
to b. In the siblings raise old unary entries to I
and allow arbitrary entries at the old opposed
variables. Old ground entries were already b.
This proves the comparison, also if an outer
placement is acting on the immediate shift of a
preceding one. A nonopposed old variable has
already been expressed by a unary guard.

Thus on a reserved row use path tests of Wₐ in
every newly placed block and the minimal positives
of the actual prefix and endpoint in the fresh
call. Older blocks with this R were either quiet
on shifting or had the Wₐ tests. Read the prefix
in Wₐ order. The first H wins, and no first miss
can intervene by the scan requirement on Wₐ.
Full transmission of the prefix is needed only
at a p endpoint.

When a new shift is made at one of the outer
placements, earlier blocks are quiet, the shifting
block has a stop on Wₐ and subsequent placements
use the path tests of Wₐ. At the fresh call take
the path tests of Wₐ too. Indeed the actual
siblings with the quiet older entries allow Wₐ p
by replacing g by p in the original success.
The shifting block forces H by the end of Wₐ,
either at its own stop for F or by the scan test
for C. If the shift is at the fresh call itself
the fresh stop suffices. Use the stops only,
without the full pass, for this last shift. Thus
every immediate shift finds the needed hit. With
Wₐ empty there is no such shift to meet. All these
comparisons make no demands on E. They require
no older label to work on a reserved row.

## 6. How many labels are possible?

At a fresh opposed w take **every** nonempty subset
G of its projecting indices. These are subsets of
`A_w`, so the block C with key `(R,w,G,L)` has
already been provided. Give w on G the entire set
`L_G` from section 4. This is legitimate. Every
row projecting at w on t in G lies in A(t), hence
in each of these domains. If the vector
`a = (aₜ(w))ₜ∈G` occurs in `L_G`, this finishes the
list. Otherwise add a label

```text
(R,w,G,L,a) .
```

It has support G and vector a. Use P of section 2
on the C of the **first** placement of its key.
On each t in G take as its domain A(t) intersected
with the rows where the scan of ρₜ with that C
passes through w. Every projected row belongs
there by section 5. At any such domain row the
saved block has the ηₜ test and section 2 gives
the required hole or H. Its dark quiet choices
follow from the same test. This expression and
domain are fixed by the key even if no label was
needed at first placement. Every label cited in
L was already available before the placement.
In particular there is no reference to another
new slot in the same block.

When passing on `L_G` we keep all citations of the
same support. Indeed the union forming it took
the entire earlier lists on G. On a chain of new
labels referring to earlier ones of the same
support G, every earlier direction vector therefore
occurs in the next inherited list. The new label
is made only for a vector **absent** from that
list. The chain has length at most `2^|G|`.
All other citations in a new label have strictly
smaller support. The separate keys are essential
to this conclusion. A new label does not cite
one for an index outside G merely because a
different joint block is needed there.

### An explicit count

Let N ≥ 1 bound the number of base records R and
m ≥ 1 the number of slots at any callback, over
the finite library. Overcount choices of R,w,G
and vectors by `b₀ = N m 4ʳ`. Define

```text
n₀ = 0
for k = 1,...,r:
    s₀ = 0
    sᵢ₊₁ = b₀ 2^(nₖ₋₁ + sᵢ)       for 0 ≤ i < 2^k
    nₖ = nₖ₋₁ + s_(2^k) .
```

For support size k count by the length of a
longest same-support chain ending at the new
label. The right side counts every possible set
L of smaller labels or earlier same-size labels.
It bounds all labels of size k of chain length
at most i+1, so nₖ bounds all labels of support
size at most k. Put n = nᵣ. A sufficient budget
for the number of full blocks per syntax path is

```text
d = b₀ 2^n + N 2^(n r (m+1)) + 2 .
```

The first term counts subset keys. The second
counts joint keys with at most m+1 prefix entries
per t. Only the first placement at each key is
charged. This is at most one phase with two
before classes on a path. A class loss costs at
most one full block each time. A step removing a
class at the parent uses the smaller problems
there. No sequence of one-slot edits requires
charging more saved blocks.

### From a budget to simultaneous returns

Use [bounded promotions](promote.md#6-termination-and-scope)
as in [the two-set calculation](domains.md#6-the-bound).
Each new placement adds the raw retained slots
to the finite list of physical globals. The
applications of section 5 with only fresh unary
parameters are [finite operations with earlier
word places](colours.md#3-a-finite-list-of-operations-for-the-syntax).
For the sibling expressions at each application
use [inside synthesis](cuts.md#2-a-finite-obstruction),
including all required positives on the dark quiet
assignments. This uses the repository's projection
result based on Padovani's cellularization. The
substituted written arguments and their implementations
prove existence. The [erased argument lemma](sparse.md#1-inside-observations-of-an-erased-argument)
transfers the dark comparison before. Use the same
synthesis on the parent inside rows for E. The
implementation never has to decide whether a row
is in a particular domain. It prints the required
terms over the physical variables.

For existence use induction on class count, then
original global depth. At a fixed head the finite
editing measure decreases, and at a local head
use proper written subterms. A proxy using a unary
and a preferred arm only takes a subterm. New
ground answers, outer applications and sibling
syntheses are auxiliary operations, not new
instances requiring the depth induction on their
own syntax.

This gives a terminating decision for the covered
lists. Return zero for a negative list. On a
positive list print a witness, or find one by fair
enumeration following the decision. Expand it,
remove the spare as required and long-normalize.
For q original before and r original inside
requests, h its height in ground heads and K ≥ 1
bounding the [tests per child per row](tokens.md#2-a-smaller-kind-of-move)
in the original rule, take `(q+r) K^h`. This
bounds all simultaneous rows, hence the requested
local returns on some solution. Take finite maxima
over the relevant preparations. The argument uses
no a priori bound on h.


## 7. Three different inside inputs and a tag read later

Let `P = o → o → o` here, L,R the projections and
`flip d l r = d r l`. Use the body

```text
w : (P → S → S → o) → o
y : (P → P → o) → P → o
e : P → S → S → P → P → o

w (λx s v. y (λf h. e x s v f h) x) .
```

The globals have orders 4,4,3, so abstraction over
them gives order five. Take these supplies.

```text
       w c                         y c d
A      c L I I                     c L L
B      c D D (K (c R D I))         c R R
T      c D (K (c L I D)) D         c L (flip d)
T′     c R I D                     c L (flip d)
T″     c L D D                     c R L

       e x s v f h
A      g (λz. f (h (s (v z)) b) b)
B      v (g (λz. f b (h b z)))
T      s (f (h b p) b)
T′     f (h p b) b
T″     x (f b (h p b)) b .
```

A and B give g I, using v before g on B. At T
use s first, then x at L via the sibling of y.
At T′ that same use of x takes R. At T″ x is
used directly at L. All three yield p. Define

```text
q l r   = w (λx s v. s (x l r))
f₀ l r  = y (λf h. f l r) L
h₀ l r  = y (λf h. h l r) q .
```

The answers of q at T,T′ are l,r and f₀
gives l,l,r at T,T′,T″. These queries also
work on the erasures. Thus no two indices can
belong to one set as in [the previous result](domains.md).
An inside answer at the root is `e L I I f₀ h₀`.

At w the test is as in the family of section 2
with one branching slot, and at y the before
arms of both slots are opposed. At T the first
probe of y selects f's left hole even when d
misses. The probe continuing to h's right hole
now misses. On the actual d = L both probes
transmit. Thus the requirement about later
probes in [the earlier proof](domains.md#inside-tests)
fails. The new test uses a separate probe of h,
which works exactly where the longer named path
requires it.

For the subset of all three indices at h the
older x is needed on `{T,T′}` only. Use its label
on that proper subset. In contrast the placement
for h on `{T,T′}` can inherit x's whole list
there. Its vector is (1,2) and the needed one
is (2,1). It can add that second vector. For
`{T,T″}` use only the label on `{T}`. For f
none of these placements needs x. The example
illustrates how the count works. It makes no
claim that every placement is necessary in a
shortest answer.

## 8. A limit and checks

Even with a single binary f and a unary u the
test can fail. Take quiet tests (L,I) and (R,D).
At one inside input use

```text
y c d = c D (K (d (c L I) b)) .
```

With d = L the path `u (f,L)` is named. With
d at bottom only the empty path can be paid,
so μ is empty and its path test has all entries
D. The scan test then forces both words at u
and f to be empty. With d = L any nonempty
named η starts with u. Its first stop has H at
u and D at f. The empty η also has D at f in
its only test. But a P selecting the two quiet
holes has to start at f, since on the second
quiet tuple u misses. P therefore misses at
the indicated test despite the passing scan.

This rules out this particular certificate, not
a return bound on the example. The demand for
a scan outside a domain can be stronger than
what the current reading needs. The example
suggests checking which domains are available
already at an **earlier** prefix of that reading.

Run `python3 -B vectors.py` here. The
[checks](vectors.py) include the following.

* Both the original expression and its expansion
  with all seven subset blocks for x, fourteen
  for f,h and the two joint blocks. The five
  requests are checked by typed normalization,
  a finite observer and head reduction. Also
  three inside answers, fifteen open query
  outputs and two later-tag controls.
* 130,052 joint and fresh comparisons on 90
  paths with two unaries, binary and ternary
  slots and a possible ground stop. There are
  384 tests of labels and 1,870 projected
  branching readings. This includes a case
  with only one preferred arm.
* 65,856 abstract rows with three inputs, two
  possible tag dependencies and two domains
  per tag. All 40,346 orders of adding the
  distinct vectors on one to three indices,
  followed by reuse in the same order.
* The failing scan, including enumeration of
  all pruned trees and all paths of those two
  slots.

The tests do not implement the general synthesis
or establish a negative answer for any untested
list. More than two erased before classes and
arbitrary inside probes are still outside this
argument.
