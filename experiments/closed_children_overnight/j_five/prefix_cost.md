# Paying for a saved choice only as far as a row can read

**Ordinary result for review at J.** With two erased
before inputs and any number of inside inputs, the
[subset proof](vectors.md) still gives a computable
bound on simultaneous local returns with the test in
section 2 below. Two changes matter.

* No need to reach the active callback with all other
  arguments constantly b. One preliminary application
  covers any row already hitting or using an older
  branching variable on the way to the callback.
* At an index in a subset being served, it is enough
  to pay for the unary or branching tests through
  **its current prefix**. Whether a previously saved
  tuple can pay for that prefix can be decided in
  the proof using its earlier labels. This can work
  even though the [previous scan fails](vectors.md#8-a-limit-and-checks).

There is still a condition on the other indices.
The example in section 5 explains both the gain and
the limit. The calculation uses no assumption that
a witness uses a variable only once.

One sufficient family has arbitrarily many branching
slots in a callback. In the remaining cases after
the preliminary before reductions, assume that no
unary occurring on a before word is on a named inside
path. At a fixed such head and position assume also
that each inside index has its own set of positive
arity slots available for named paths, disjoint from
the sets for the other indices. Within its set an
inside input can have arbitrary orders of slots and
arbitrary dependencies of a transmitting probe on
the other arguments. No requirement is made on the
other arguments when the callback is constant.
Section 3 allows sharing, including sharing the
branching slot itself.

This is a draft on [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).
It uses the linked mathematical arguments and
[bounded checks](prefix_cost.py). Neither independent
review nor Lean verification is claimed here.
The general bound is still open.

## 1. Clearing the way to the callback

Use [the setting and before alternatives](vectors.md#1-data-at-a-call).
The atom o has order one, an arrow has order
`max(1 + domain order, range order)`. Use long forms,
αβη equality and simultaneous capture-free substitution.
The target `J = λg.g I` for `I = λx:o.x` has order four.
Use [preparation](rows.md#3-removing-nesting-from-the-input)
and the [spare and pure conventions](uniform.md#1-scope-and-the-spare)
at unknown order through five. A before request
gives the globals over b,g and requires g I. An
inside request gives them over b,p and requires p.
The ground body has the globals and b. Group before
requests by the long forms of their erasures, with g
set to `λz.b`. Use at most two classes. Keep initial
inside indices t distinct, even on identical inputs.
An ordinary row descends from a t. A reserved row
is created on shifting a before class to its erasure.

Use a successful written expression at the promised
entries of the older variables. Physical terms dominate
these entries in the [positive order](rows.md#1-terms-and-levels).
As in [the subset proof](vectors.md#3-reading-the-written-solution),
each remaining older branching variable has two
opposed quiet projections on the two before
assignments, one nominal direction at each ordinary
index where it projects and a list of labels on
each relevant nonempty subset. An entry can miss
(constant b, D) or hit (constant p, H inside).
At one inside index constants may vary across rows.
The diagonal of a slot applies it to the same argument
in every arm. A projection transmits its argument
on the diagonal.

Consider a step preserving both classes at y in
the same callback position i, with sibling arguments
s, actual active callback c and application `Y_s(c)`.
Apply the preliminary alternatives, including removal
of a class if any older opposed variable is used up
to g on that class. At the steps of interest the paths
up to g in c are unary words W₁,W₂, all transmitting
on both trimmed quiet tuples δ₁,δ₂. An opposed fresh
slot has distinct quiet projections, first needed
under g. Use [unary proxies](vectors.md#5-one-simultaneous-implementation)
for any other branching slot in the stopping option.

### The preliminary term

Let E solve the actual inside rows of the parent,
including the reserved rows. This exists by the
written solution. Write s* for the actual siblings
with **every older opposed branching variable**
replaced by a constant function returning E.
Use the one-hole expression

```text
K(z) = Y_s*(λslots.z) .
```

Wrap the whole implementation of this step in K.

**On a dark quiet assignment K returns z.** In
the before success use the dark head and siblings
and the actual active argument, as usual. Put
p for the surviving g head and all such g heads
in the active argument. Miss at every older
opposed variable in all the arguments. This
retains p, since no such variable was reached
on the way to g in the parent. Equivalently,
leave distinct rigid unary tags on all these
variables. No such tag is above the surviving
g. Giving the tags constant b and g constant
p proves the assertion by substitution. Improve
the active argument to constant p. Hence this
constant works with the diminished siblings.
Any entries at the older opposed names in the
siblings now suffice. On the dark data K alone
has no source of p. Its open answer has to be z.
This transmission persists on restoring g.

**On every inside row K returns z or p.** In
`K(p)` the active callback has improved to a
constant hit and every replaced variable has
improved to a hit. Thus the actual success
implies `K(p) = p`. A row where the original
`Y_s(λslots.b) = p` already has `K(b) = p`.
Take no further inside obligation on any row
where `K(b) = p`.

At every remaining ordinary row the empty
probe `Y_s(λslots.z)` is named, meaning that
it gives z. Moreover **none of the older
opposed tags occurs on this probe**. The
first such tag would be changed to a hit by
K, which has just been excluded. For a formal
check leave a free unary tag around each
variable with its actual entry. At the empty
probe the result is a word on the tags ending
in z. Giving these tags constant p implements
the stated change of the opposed variables on
the row. An old ground variable cannot be read
on a named probe, and every old unary read
there is I.

In particular, at a remaining ordinary row
the empty probe gives z even on the following
siblings s⁻. Put all older opposed variables
at D, all older unaries at I and all older
ground variables at b. Use the same nominal
siblings s⁻ on the whole index t. Every outer
sibling tuple of the subset construction
dominates s⁻. Thus the all-D test for a saved
block is always affordable. Reserved rows
which survive K use the previous comparison
on Wₐ without change.

K is placed **before** any new saved or fresh
call, including on reuse. It does not assume
that K will hit on rows newly created by
those calls. At its own input it needs only
the positive tests described above, using a
ground hole taking b or p. Obtain an actual
implementation by [inside synthesis](cuts.md#2-a-finite-obstruction).
As in the [factorization argument](outer_siblings.md#2-a-projection-with-a-unary-guard),
this has bounded shape apart from earlier
unary word positions. The one-hole form
adds no full block. No negative test on an
implemented sibling is needed.

## 2. A weaker finite test

Keep [base records](vectors.md#named-paths) R for
the rows surviving K, omitting wholly absent
indices. There are no idle rows left. A path ν
lists distinct slots and their projections.
`Bν(z)` is the callback following these to z
and putting b off the path. `Tν(z)` uses p off
the path. A named probe `Y_s(Bν(z)) = z` is
equivalently named with T, and so are all
its prefixes. The path tests of ν are the
indicated projections followed at any step
by a hit, or just the entire list passing.
Unspecified entries are D. These are the
minimal positives of `Bν(p)`.

For each t take a path ρₜ named on some
denotable siblings. In the proof this will be
the longest named reading on that index.
For each opposed w take any nonempty subset G
of the indices with ρₜ reading w at one of its
two before arms. Write `aₜ(w)` for the class
corresponding to that arm. Test all these
records as before. For each (R,w,G) choose
the following data, fixing one passing choice
for later use.

1. Use the [diagonal words Dᵥ and binary tree P](vectors.md#2-finite-test)
   with exactly the same before requirements.
   A scan of a path at a saved tuple C applies
   the Dᵥ in order until a constant is found.
   Require every Dᵥ at a quiet projection to
   pass, and P to give the designated hole on
   the quiet tuple. Scanning Wₐ at each of
   its path tests must pass or hit, and must
   hit if that test stops at H.
2. For t outside G choose a path μₜ satisfying
   the outside condition below. On every test
   of μₜ the scan of ρₜ passes or first hits.
3. At t in G let n be the position of w on
   ρₜ, starting at one. For 0 ≤ k ≤ n choose a
   path πₜ,ₖ supported by the first k letters
   in the following sense. **Either** πₜ,ₖ
   satisfies the outside condition **or** on
   all denotable siblings s whenever the
   length k prefix of ρₜ is named on s, so is
   πₜ,ₖ. On every path test of πₜ,ₖ the scan
   must pass or first hit over
   * the first k letters of ρₜ when k < n,
   * **all** of ρₜ when k = n.

   At k = n, whenever the scan passes through
   w inclusive, P on the saved tuple must hit
   or select the hole for `aₜ(w)`.

The **outside condition** on a path π at t is

```text
Y_s(λslots.z) = z   implies   Y_s(Bπ(p)) = p
```

for every denotable tuple s there. It always
holds for the empty path. It holds in particular
when the conclusion works at bottom siblings.
On application use s⁻ from section 1. These
checks are finite by [the denotable tables](rows.md#2-computing-the-finite-data)
and pruning repeats in the words and trees.
As in the [older finite test](vectors.md#2-finite-test),
one can compare a free z by testing b and p.
The older test suffices, using its μₜ at
every k < n and ηₜ at n. One may use the
older proof directly for that case.


## 3. Two ways to pass the test

Here are concrete conditions using only the order
of the letters. Work separately at each (R,w,G).
Use the notation for n above, with the value
allowed to differ between indices.

### Initial sets of letters

Choose a set V of positive-arity slots containing
the letters in W₁ and W₂. Suppose that

* for each t in G the members of V appearing
  on ρₜ are exactly its letters **strictly before**
  w, and
* no t outside G uses a member of V on ρₜ.

Use the one-letter diagonal v at v in V and
otherwise use the empty word. P applies C's
slot w, with its two quiet arms assigned their
holes and b elsewhere. On G take πₜ,ₖ to be
the actual prefix of length k. Each scan up
to k < n then passes or hits. At n all the
monitored letters precede w, so even the
complete path is safe. When they all pass, C
at w hits or has the named projection. Outside
G take μₜ empty. Both before words are checked
letter for letter.

One can allow any members of V on an outside
path if the subword consisting of them, in
that path's order, satisfies the outside
condition. Use that subword for μₜ. The same
scan proof works. In particular a unary need
not occur at the same position everywhere.

This proves the disjoint case stated at the
start. Take the union of W₁,W₂ and the strict
prefixes on G. It works also if all the inside
indices share a single final branching slot,
even with different choices there, provided
the earlier slots on the indices are disjoint
and absent from W₁,W₂, and the before words
do not occur on the inside paths. If another
opposed slot occurs earlier, use a new V for
that slot.

### Dropping intermediate branches

In the family of [the vector argument](vectors.md#2-finite-test)
one can take all unary letters for V and use
the initial unary prefix followed by w alone
at k = n. At shorter prefixes use the unary
letters of that prefix. On G the test of
the shorter path uses the **actual implication**
on each s in section 2, so it is enough for
these unaries to transmit with that s.
Independence from s is only required for
the outside condition where that option is
taken. In this family a named path has no
unaries following a branch. The checks for
the later w follow by looking at the fixed
tuple in the transmitting call.

## 4. Reuse and counting

Use the [reading of a written solution](vectors.md#3-reading-the-written-solution).
After K, for each row j at t take its named path
ρⱼ. Each is a prefix of ρₜ. For the prefix ν of
length k of ρₜ let Zₜ,ₖ be the older opposed
variables whose unary tags occur on its named
probe with the common old projections. At each
variable choose its nominal projection for t,
arbitrary if absent. At unaries take I and at
ground take b. The set Zₜ,₀ is empty by K. Each
row naming ν transmits all tags in Zₜ,ₖ.

These sets are nested as k increases. Otherwise
on the common data put D just at a variable
needed earlier but absent later. The later
probe is still named, so its prefix is named.
Yet the earlier probe now gives b by the tag
word, a contradiction. This uses just one
inside index at a time.

### Joint placement

First use [the joint key and block F](vectors.md#the-joint-block-f)
without a bottom test. In the outer siblings
replace each older opposed x required at any
named prefix by a matching label on the set
of t where it is needed, using the two quiet
arms of x. Replace unused x by the global
separator so routed, unaries by I and ground
variables by b. Use the largest prefix where
the prescribed label domains hold through
that prefix. Empty always suffices by K and
every row's own path is covered since all
required tags on that row project. The
domain and hence this choice of test persist
on any reuse of the joint key.

### Subset placement

At (R,w,G) use the tags of the original
prefix **through w** on each t in G. That
is, with n = n(t) as above, set

```text
Tₓ = { t in G | x belongs to Zₜ,ₙ } .
```

At each such x with nonempty Tₓ use one
matching label of x on exactly Tₓ in the
outer siblings. All other replacements are
as at the joint placement. In particular
there is no outside index in Tₓ.

For each t in G and k ≤ n record

```text
Lₜ,ₖ = union of x's entire lists on Tₓ
       over x in Zₜ,ₖ .
```

Use R,w,G and this array as the key for
the saved C. Each set in the array is
nested in the next at that t. At t use
the largest k ≤ n for which every label
in Lₜ,ₖ is in its domain. Pay the path
tests of πₜ,ₖ. At other indices pay the
tests of μₜ. The existence of k follows
from the empty first set.

To verify sufficiency, the outside option
uses s⁻ and monotonicity. For the other
option first give the original siblings
the common projections at Zₜ,ₖ and D at
every other older opposed variable. The
length k prefix is named there, by giving
constant b to the unvisited tags. Thus
πₜ,ₖ is named there too, by the implication
in the test. Put p for its endpoint and
improve to the modified siblings. Each
needed projection is available or improved
to H by its chosen label. No agreement is
needed on unvisited variables. This proves
the payment on that row, **including** when
its own active argument stops sooner.

On reuse the original domains are unchanged
on descendants. For an actual row j the key
pays through at least `min(n, length(ρⱼ))`,
since all the tags of this prefix are still
required to project on j. If the paid k is
less than n, the comparison of the first k
letters already covers ρⱼ. At k = n the
full comparison covers it. At any row now
projecting on the written w, k = n and the
scan through w has passed. These conclusions
are exactly what [the simultaneous implementation](vectors.md#5-one-simultaneous-implementation)
and its [label inheritance](vectors.md#6-how-many-labels-are-possible)
use. In particular the subset calls can be
nested with the joint call. On any immediate
shift one of the words Wₐ has a stop at the
shifting block, full scans or earlier stops
elsewhere. The first H wins. No requirement
on an ordinary row outside a tested prefix
has been used on a shift.

The new label domain at t is the intersection
of the domains in Lₜ,ₙ with the condition that
the saved C scan passes through w. All rows
promised a projection are in this domain.
It yields the correct hole or H on **every**
row there. Inherit all labels of support G in
the array. Any one of these occurs in the
list of a variable needed through w on every
t of G, hence it lies in Lₜ,ₙ on every such t.
If the needed vector is absent, add the new
label with the entire key. Every chain of
same-support citations still has length at
most `2^|G|`. Other citations have strictly
smaller support.

### A bound

With N base records, m an upper bound on
slots at a callback, r initial inside indices
and `b₀ = N m 4ʳ` use N,m at least one. Put
`a = max(1,r(m+1))` and

```text
n₀ = 0
for k = 1,...,r:
    s₀ = 0
    sᵢ₊₁ = b₀ 2^(a(nₖ₋₁ + sᵢ))      for 0 ≤ i < 2^k
    nₖ = nₖ₋₁ + s_(2^k)
d = (N+b₀) 2^(a nᵣ) + 2 .
```

There are at most a sets of earlier labels
per key. Thus nₖ bounds all labels through
support size k by the same chain count as
before. The first placements of all keys and
the class losses cost at most d full blocks
per path. The preliminary K consumes no such
block. The [calculation with bounded promotions](promote.md#6-termination-and-scope)
and the [depth descent for the subset proof](vectors.md#from-a-budget-to-simultaneous-returns)
apply without further change. In particular
the inside-only arguments including K have
bounded shapes apart from earlier unary words.
The inside synthesis uses the project's
projection result based on Padovani's
cellularization. No negative condition on
a row is needed for printing the terms.

Return zero on rejection after that decision.
On acceptance print an answer or enumerate
fairly to the first one. Expand, perform the
pure substitution if needed and long-normalize.
For q original before requests, h the resulting
ground-head height and B ≥ 1 bounding the
[original tests to one child per row](tokens.md#2-a-smaller-kind-of-move),
take `(q+r) B^h`. This bounds simultaneous
local returns for some solution. Use finite
maxima over relevant prepared alternatives.


## 5. A worked example and the shared unary

Use L,R for binary projections and `K₁(z)`
for the unary constant at z. With `P = o → o → o`
and `S = o → o` take

```text
w : (P → o) → o
y : (P → S → S → o) → P → o
e : P → S → S → o

w (λx. y e x) .
```

These orders are 4,4,3, and the abstraction
over the globals has order five. Supply

```text
       w c    y c d                              e f u v
A      c L    c L I D                            g (λz. f (u z) b)
B      c R    c R D I                            g (λz. f b (v z))
U      c L    c D (K₁(d (c L I D) b)) D         u (f p b)
V      c R    c D D (K₁(d b (c R D I)))         v (f b p)
Z      c L    c L D D                            f p b
Q      c L    d (c L D D) b                      f p b .
```

The first two give g I, the others p. At U
the unary u sends control through the older
x to the inner call with L. At V the second
unary v and the other arm are used. On Q the
outer read of x in y is necessary. If d is
at bottom there, even the constant callback
at p fails. In the preliminary term take
`q l r = w (λx. x l r)` and `E = e q I I`.
It gives the pin on all four inside inputs.
K in section 1 hits on Q and transmits the
hole on the other five inputs.

In the before tests for y, an early u or v
permits class removal, since it must miss
on the other class. In the remaining cases
the before words are empty. The only possible
nonempty named paths at U are u and u followed
by f at L. At V use v and then f at R instead.
At Z and Q the only possible letter is f at L.
Thus for the trial subset G take the monitor
set consisting of u for U in G and v for V
in G. On G use the actual prefixes and off
G the empty path. This passes for **all**
the possible records, including one keeping
Q after a different choice of sibling. At w
the only slot is x and the same test uses
no monitors.

The earlier scan of [the two-slot example](vectors.md#8-a-limit-and-checks)
still fails locally at U. The new test can
use the empty path at U while x's label
is unavailable. Indeed the tag is already
needed for the first named u. A row in this
case cannot ask the scan to pass that letter.
When u really is needed we can pay for u.
The argument works in the same way for v.

**Limit.** In the previous two-slot example
add a second inside input sharing the unary.

```text
U    y c d = c D (K₁(d (c L I) b))
V    y c d = c D (K₁(d b (c R I))) .
```

Take the record with (L,I) and (R,D) quiet,
the two paths `u (f,L)`, `u (f,R)` and G
consisting just of U. On the outside V with
d missed, a constant callback still transmits
but every nonempty path fails. Hence μ is
empty. Its all-D tuple forces empty words
at both u and f in the scan of V. At U the
last paid path must be empty or start with
u, by testing d = L for the implication or
d missed for the outside condition. In
either case its first path test misses at f.
But P must start at f since the two quiet
projections differ and u misses on the
second tuple. This contradicts the condition
on P. This is a failure of the specified
subset test. It does not show that saving a
block is necessary or that the list has no
bound.

Run `python3 -B prefix_cost.py` here. The
[checks](prefix_cost.py) include 18 typed
conversions covering the original and nested
terms and an intentionally wrong sibling at
one subset. They use long normalization, a
finite observer and head reduction. The
nested version tests the expansion at y
with seven subset calls and a joint call.
There are also six open preliminary probes,
the failure at bottom on Q, all 256 choices
of nonempty subset and named or absent
records in the four-input inside example,
291,100 comparisons with changing prefix
domains, 5,088 successful tag readings and
the shared-unary obstruction. The checks
do not implement unbounded search.
