# Waiting for the arm that needs an earlier test

**Ordinary theorem for review.** At
`J = λg.g (λx.x)` with at most two before
erasures and any number of inside requests,
the finite test in section 2 gives a computable
sufficient bound on simultaneous local returns.
It allows arbitrary numbers of parameters,
callbacks and slots. The test may fail. The
general bound is open.

In particular, at one call input U can read
a unary u before a branch f, while V reads f
before u. Another call can have the reverse
order. No fixed priority is needed in the
family in section 4. There U and V use different
arms of f. The arm used after u belongs to a
class transmitting on u. The same proof covers
more than two inside inputs.

The change is to test an older assignment only
**inside a selected arm** of a branching slot.
A stop at u in the older assignment can make
its f miss. We need to find out about this
stop only if the new call would actually pass
that arm of f to the following calculation.
The other arm can have a different test or
none. This also allows a request with many
older dependencies to share a unary with
one having none.

This note builds on [the subset calculation](vectors.md)
and [paying for a prefix](prefix_cost.md).
It is separate from [comparing the older tags](ordered_tags.md).
See [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9)
and the [local controls](arm_monitor.py).
There is no Lean verification or independent
review of this argument.

## 1. Data

Use one atom o of order one with arrow order
`max(1 + domain order, range order)`. Use long
forms, αβη equality and simultaneous capture-free
substitution. Put `S = o → o`, `I = λx:o.x`,
`g : S → o`. The target J has order four.
For unknown order at most five use [finite
preparation](rows.md#3-removing-nesting-from-the-input)
allowing nested and repeated occurrences,
and [the pure and open conventions](uniform.md#1-scope-and-the-spare).
A prepared list asks for a ground body over
its parameters (globals) and the spare b. It
cannot write g or p. Before inputs over b,g
require g I. Inside inputs over b,p require p.
Group before inputs by their long global tuples
on erasing g to `λv.b`. Allow at most two distinct
erasures d₁,d₂ up to α. Keep all initial inside
indices t distinct. There are r of them.

Use the [two-level comparisons](rows.md#1-terms-and-levels)
by preservation of hits, including shifts from
before to inside. An ordinary row descends from
a t. A reserved row comes from a shift. Each
global takes arguments called callbacks, each
binding slots of types `oᵏ → o` for varying k.
An entry is D (constant b), H (constant p
inside) or a projection. A quiet tuple contains
no hits. A slot branches for k ≥ 2.

Use [the before alternatives](vectors.md#1-data-at-a-call)
and [preliminary call K](prefix_cost.md#the-preliminary-term).
In brief, take common sufficient moves on each
class with quiet tuple trimmed to the readings
up to g and down to its binder, keeping all
positive shifted tests. Use the finite edits
and class losses there. For a step preserving
both classes in one active position with
branching slots left take its two quiet tuples
δ₁,δ₂ and early unary words W₁,W₂ up to g with
only first readings. Every letter of both
words transmits on both quiet tuples. All
remaining branching slots are in the active
callback, first used under g when opposed.
At an opposed slot the two classes project
differently. In the optional stopping case
keep a preferred arm at each nonopposed
branching slot, the projecting one if present.
Otherwise use all edits, leaving just opposed
branching slots. No new test is needed at a
step without opposition.

At active position i of head y put `Y_s(c)` for
the supplied application with c at i and the
sibling arguments s elsewhere. A path lists
distinct positive-arity slots with directions.
Let `Bν(z)` be the callback following the path ν
to z and returning b off it. Use `Tν(z)` for p
off it. Say ν is named on s at t if
`Y_s(Bν(z)) = z` there, z fresh. Equivalently
use T. Every prefix is named on those siblings.
Use the [proof by free holes](vectors.md#named-paths).
A path test passes its indicated projections
up to a stop H, with D elsewhere, or passes
the whole path, with D elsewhere. These are
the minimal positives of `Bν(p)`.

Keep the base record R of the head, position,
δ and W data and one path ρₜ per t named there
on some denotable siblings, or an absence
marker. After K no idle rows remain. Keep
only first readings of slots. A path letter
(v,j) is **used** if v is unary, j is one of
the two quiet arms of an opposed slot, or j
is the preferred arm of a nonopposed slot.
A usable prefix is an initial segment consisting
only of used letters. Write A_w for the t where
the opposed w occurs in a usable prefix. At
such a t its direction aₜ at w is the before
class selecting its arm. The shorter definition
of A_w here is deliberate. A first unused arm
will force H.

## 2. A finite test with separate arms

For every such R, opposed w, and nonempty
subset G of A_w choose the following data.
Fix a single successful choice per triple
by a fixed enumeration.

* For every used (v,j) choose a word Dᵥⱼ of
  diagonal tests on positive-arity slots of
  a saved block C. A diagonal applies the
  slot to copies of one ground argument.
  On C this word passes if all its slots
  project and otherwise gives the constant
  of the first nonprojection. It can be
  empty. Use one direction for a unary.
* Choose a ground tree P on the slots of C,
  b and two holes. At δₐ it must give hole a.
  The scan of a path applies the words Dᵥⱼ
  in order along its usable prefix.
* Require each Dᵥⱼ to pass at every δₐ
  selecting arm j of v. Scan Wₐ on each of
  its own path tests. Require passage or a
  first H, and require H if that test has
  a stop.
* At t outside G choose a path μₜ satisfying
  the outside condition below. On each path
  test of μₜ the scan of ρₜ must pass or stop
  first at H. Ignore absent t.
* At t in G let n be the position of w in
  ρₜ, counting from one. Choose πₜ,ₖ for
  0 ≤ k ≤ n. It must satisfy either the
  outside condition or the following one.
  On every denotable s naming the length k
  prefix of ρₜ it too is named. On each test
  of πₜ,ₖ require a passing scan or a first H
  on the first k letters of ρₜ when k < n,
  on all of ρₜ when k = n. At k = n if that
  scan passes through w inclusive require
  P to give H or hole aₜ.

As in [the earlier test](prefix_cost.md#2-a-weaker-finite-test)
the outside condition at t on π is

```text
Y_s(λslots.z) = z   implies   Y_s(Bπ(p)) = p
```

for every denotable s there. The empty path
works. All these tests are finite. Use the
[denotable tables](rows.md#2-computing-the-finite-data)
and prune repetitions of a slot on a branch
of P by its earlier direction. A constant would
already have stopped the branch. Use just first
letters of each kind in a diagonal word.


## 3. Proof and count

Use [the vector invariant](vectors.md#the-extra-information).
Keep entries of the successful written expression
as lower bounds implemented on the physical
variables. Every older branching x still so
represented has two opposed before arms and a
common projection at t wherever it projects,
one of those arms. At each nonempty subset of
its projecting indices keep a list of labels.
Each label has this subset as support, a vector
of before classes, a domain and one expression
selecting the two holes correctly before. On
each t in that subset, in its domain, the
expression gives the indicated hole or H.
Every projecting row at t lies in all the
listed domains and some listed vector is x's
vector on the subset.

### The tests at the two saved calls

Follow [the preliminary and prefix argument](prefix_cost.md#4-reuse-and-counting).
Here are the needed conclusions and the reason
the new A_w is sufficient.

1. Apply K, which transmits before and hits or
   transmits on all inside rows. It discharges
   every ordinary row not naming the empty path
   and every such named row needing an older
   branching tag in the empty probe.
2. On each remaining ordinary row j at t read
   the real callback by successive named probes.
   On a p probe at the next slot stop just
   before that slot. At a repeated slot take
   its earlier direction. The path ρⱼ is a
   prefix of the longest ρₜ. For each prefix
   the older branching tags needed in the
   siblings are common at t and increase by
   inclusion. Every row naming that prefix
   projects at each of its tags. These statements
   follow by leaving a unary tag at every old
   variable and inspecting the word to the
   name. Setting just a required tag to D loses
   even the test with p at the endpoint.
3. Keep the joint call with retained F. As in
   [the joint placement](prefix_cost.md#joint-placement)
   replace each older branching x in the outer
   siblings by one matching label on the set
   of indices where any named prefix needs it,
   routed to x's two quiet arms. Use a global
   separator for unused x, old unaries I and
   old ground names b. The [case without that
   separator](union_probe.md) already has a bound.
   Pay through the longest prefix with its
   domains available. The empty prefix always
   works by K. Thus F has path tests through
   ρⱼ on every actual row j.
4. For the separate block C of (R,w,G) use
   just the tags through w on the indices
   in G. Let Tₓ be the set of these indices
   needing x. Replace x with a matching label
   on exactly Tₓ or the global separator for
   the empty set. At t in G record Lₜ,ₖ, the
   union of **whole lists** on Tₓ of the x
   needed through k. Use the largest k ≤ n
   on which all these domains hold. Pay πₜ,ₖ.
   Outside G pay μₜ. Indeed on the length k
   prefix give all reached tags their common
   projections and put the other branching
   variables at D. This still names the prefix,
   so the second option for πₜ,ₖ implies it
   is named too. Improve to the actual labels.
   The outside option uses K's empty probe at
   all-D older branching entries and the same
   improvement. In particular on any actual
   row j with k < n one has `length(ρⱼ) ≤ k`.
5. A joint or separate call uses its first
   block throughout. The keys keep R and the
   array of sets of labels above, also w,G
   for C. Every domain uses only the earlier
   retained assignments and the index. Thus its
   value persists at reuse. The paid path is
   fixed on a descendant with the same key,
   even if that descendant reads a longer
   prefix than its ancestor did.

### The expressions

Nest all new saved calls around the real call
with fresh block h and actual siblings, as
[in the simultaneous construction](vectors.md#5-one-simultaneous-implementation).
All are inside K. Let E be an answer to the
parent's current inside rows, which the original
body supplies. For each used pair (v,j), let
Jᵥⱼ be the composition in fixed subset order
of all the Dᵥⱼ on their own saved blocks.
Put

```text
ground v     Xᵥ = hᵥ
unary v      Xᵥ(z) = hᵥ (Fᵥ (Jᵥ₁ z))
branch v     d(z) = hᵥ z ... z
             aⱼ(z) = hᵥ E ... z ... E               (z at j)
             Xᵥ(z₁,...,zₖ) = d (Fᵥ b₁ ... bₖ)
             bⱼ = aⱼ (Jᵥⱼ zⱼ)                     for a used arm
             bⱼ = E                               otherwise .
```

The position of aⱼ matters. The fresh mismatch
must be able to hit **before** inspecting the
word on that arm. Only unary parameters from
h are needed by the recursive body, also at
a nonopposed v where only one zⱼ is used.

Use the real call's fresh positives of `Tρⱼ(p)`
for a p endpoint and of `Tρⱼ(v b ... b)` for
an unextended last v. On an ordinary row the
following comparison is exact up to the first
hit.

* An h hit wins first. Against a fresh projection,
  an F hit wins. If both project, F takes the
  recorded direction. An unused arm gives E,
  and disagreement with h gives E by aⱼ.
* Only after those comparisons do we read the
  monitors of the agreed used arm. If any first
  miss were possible, that very scan would
  have had an earlier H by section 2. We have
  taken exactly its earlier words on this
  path, including their order within each word.
  So the miss is impossible. A first H ends
  the comparison.
* Passing until the end suffices because the
  endpoint was p or the fresh test has a final
  H. A ground v needs just that H.

Promise written projections only on the passes
and the required first H if any, giving D at
the other slots. Pruning repetitions preserves
this reading. Any projection promised at w
is therefore at a t in A_w, with all the
relevant scans passing through w. This is
also why none of the words for other arms is
needed on this row.

On the two quiet assignments all copies project
on the required arm and precisely its words
pass. On a reserved row the only possible
path to consider is a prefix of Wₐ. Use the
[reserved and new shift tests](vectors.md#before-and-on-reserved-rows).
Briefly, each placement can pay for Wₐ on the
erasure with the quiet older entries and on
earlier reserved rows. No older opposed variable
was read up to g or a class could have been
removed. Give all of them D and the surviving
g a constant p, then improve the active callback
to Wₐ on p and restore any branching entries
in the modified siblings, with old unaries I.
Read the unary prefix in the actual call first
at h, then F, then the scans, letter by letter.
The first required H again precedes any miss.
An immediate shift has a stop at the shifting
call, quiet earlier blocks and the full test
list of Wₐ at later ones. This guarantees a
hit. No branching arm or E is needed there.

### The number of labels

For a new w projecting on a subset G inherit
every label of support G recorded at that C.
It lies in Lₜ,ₙ at every t in G. Add the key
of C with the vector of w only if this vector
is new. Its expression is P on that first C.
At each t the domain asks for all Lₜ,ₙ domains
and for the scan of ρₜ at C to pass through
w inclusive. Section 2 implies the required
hole or H there. Every row projecting at w
satisfied all the conditions by the simultaneous
comparison. Thus every label cited on the same
support, including its predecessors there,
was inherited. Its vector cannot occur again
on a chain. Other supports in this key strictly
decrease.

With N ≥ 1 base records, m ≥ 1 bounding slots
at a callback and r initial inside inputs, take
the [same count](prefix_cost.md#a-bound)

```text
b₀ = N m 4ʳ          a = max(1,r(m+1))
n₀ = 0
for k = 1,...,r:
    s₀ = 0
    sᵢ₊₁ = b₀ 2^(a(nₖ₋₁ + sᵢ))      for 0 ≤ i < 2^k
    nₖ = nₖ₋₁ + s_(2^k)
d = (N+b₀) 2^(a nᵣ) + 2 .
```

There are at most a sets of labels per key.
The iteration uses the chain length bound
`2^k` on a given support. The last two blocks
allow class losses. All the changes are finite
operations in [the calculation with d promotions](promote.md#6-termination-and-scope).
The older words, siblings, E and K use the
[same inside synthesis](cuts.md#2-a-finite-obstruction)
based on the project's projection result using
Padovani's cellularization. As [in the vector
proof](vectors.md#from-a-budget-to-simultaneous-returns)
first decrease the number of classes on splits
or terminations and descend at the remaining
calls into original callbacks after finite edits.

On rejection take zero. On acceptance print
a witness or enumerate fairly to the first one.
After expansion, any pure substitution and
long normalization, for ground-head height h
use `(q+r) B^h`, q before requests, B ≥ 1
bounding [tests to one child per original row](tokens.md#2-a-smaller-kind-of-move).
Take maxima over the finite preparation. This
bounds simultaneous local returns on some
solution.


## 4. An automatic family

At every relevant R require W₁,W₂ both empty.
For every opposed w require the following for
t in A_w whose prefix before w is **nonempty**.

1. No other index in A_w uses that same arm j
   at w.
2. Every slot before w on ρₜ projects at the
   quiet assignment selecting j. Its projection
   need not be the one on ρₜ.

In 2 an extra unary identity can be kept in a
quiet tuple if the move with the enlarged tuple
remains sufficient with the same shifted tests.
This is a finite check of sufficiency, in
addition to meeting that tuple. Keep the
earlier class loss options before enlarging.
The comparison uses these enlarged tuples
throughout. No unobserved identity is inferred
just because the written callback does not use
the slot.

To pass section 2 choose P to apply C_w to
the holes at its two quiet arms, b elsewhere.
For t in G put on its w arm the diagonals of
the strict prefix of w, in order. There is
no conflict even with many indices using the
same arm and w first, since their words are
empty. Do nothing at all other places.
Inside G pay the prefix through w at k = n
and the empty path otherwise. Outside G pay
the empty path. The only possible actual
monitor on an ordinary path is therefore on
the stated arm inside G and only after all
its predecessors have passed. It hits at
the first earlier C stop or passes. In the
latter case C_w is H or projects correctly.
Quiet transmission follows from condition 2.
Both W words are empty, so the scan has no
shift stop to preserve. This last hypothesis
belongs to the automatic family. The general
test in section 2 also allows nonempty words.

### A family with opposite priorities

Let `P = o → o → o` and `C = P → S → o`.
Take any number of parameters of type
`C → P → o` using on the two before erasures
the functions

```text
A     y c d = c L I
B     y c d = c R D .
```

Use either of the following on the inside
inputs. K makes a unary constant and L,R
are binary projections.

```text
first u       c D (K (c L I))
first f       c (λl r.d (c R I) b) D .
```

For each parameter at most one index takes the
first line. There can be any number taking the
second. One may freely change the index between
parameters. Other parameters without branching
slots have no restriction.

At an unresolved step the only possible
continuing argument is c. If the f directions
are not both needed under g one can edit f.
An early u allows a class loss since B misses
there. Otherwise the before words are empty.
Keep the supplied identity on A, which suffices
by the formula itself. On the first inside line
the only nonempty named paths are u and u then
f at L. On the second they are f at R and f
at R then u, with d projecting left. (The
variables l,r need not occur on the latter
line.) This follows by substitution in the
two probes. In particular no new direction
arises if d itself hits or misses. The two
conditions hold. Two parameters exchanging
the inside lines between U and V would
require opposite priorities in [the preceding
test](ordered_tags.md#1-finite-hypotheses).

### A three-call check

Use two such globals y,w. Give U the first
line for y and the second for w. Give V the
second for y and the first for w. Take e of
type `P → S → P → S → P → S → o` and use

```text
y (λf u. w (λh v. y (λk a. e f u h v k a) h) f) L
```

with e supplied by

```text
A     g (λz.f (u (h (v (k (a z) b)) b)) b)
B     g (λz.f b (h b (k b z)))
U     u (h b (v (f (a (k p b)) b)))
V     f b (u (v (k b (a (h p b))))) .
```

Here the three globals have orders 4,4,3.
The abstraction over them has order five.
A,B give g I and U,V give p. At w on U, d
needs the L supplied by f. At the last y on V
it needs the L supplied by h.

In the implementation at each position take
F, then C for the index starting at u, C for
the index starting at f, C for both indices,
then the fresh call. The notation f,u here
is local to that position. Give the first
singleton C the sibling D. Use the preceding
first singleton's stored branching slot as
sibling at the other saved calls, L at the
root. Give the actual earlier implementation
to the real call. The test on the L arm uses the
saved unaries of the first singleton and the
pair at L alone. E can be the original closed-up
body on these same globals. Unused preliminary
and identity operations can be omitted in this
direct check.

Putting this test on u itself instead loses
both inside answers. For example the sibling
D at the first singleton can give the outside
input a missing unary, which the outside
reading reaches only after taking R. Changing
just the middle F sibling to D in the good
version loses U alone.

## 5. A remaining obstruction

Change the second inside supply to

```text
c (λl r.d (c L I) b) D .
```

Give the first line to U and the changed
second line to V. Consider the record with
`u (f,L)` on U and `(f,L) u` on V and take
G consisting only of U. At V with d missed
the outside condition forces the empty path.
Hence the words at (f,L) and u must both be
empty, since any first test on the all-D
assignment misses. At U every allowed path
at k = n is empty or starts at u. Its first
test misses at f. But P must start at f since
it must select opposite holes on the two
quiet tuples and u misses on B. This refutes
the test of section 2 on that record. It does
not rule out a different choice of before
steps or a bound by another argument.

Run `python3 -B arm_monitor.py` here. The
[checks](arm_monitor.py) cover 16 typed rows of
the alternating example and variants by long
normalization, a finite observer and head
reduction. They also cover 64 named path tests.
With a binary and ternary branch, two unaries
and a ground slot they check 362,134 comparisons,
including 45,366 bypasses at the other arm
and 39,120 domain checks. They also exercise
fresh disagreement and the common-arm failure.
These checks concern the formulas. They do
not implement the unrestricted search.
