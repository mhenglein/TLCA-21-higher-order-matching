# Checking an old projection before reaching its arm

**Draft return bound at J.** Two inside inputs can require
an old choice in turn, yet both reach the same arm. In
[the example](#5-an-alternating-family) the history rule
checking both inputs at that arm keeps making new labels.
Checking each one **earlier**, on its own unary, uses four
labels and five placements at every length from five steps
onwards. Both claims are about these rules on the given
chain. The same input has a short solution.

Sections 1 to 4 give a computable sufficient bound on
simultaneous local returns under a finite test with at
most two different before erasures. One part of the test
can be used on its own.

> At every remaining call and for every group needing a
> branching projection, find a slot on its way to that
> projection used only by that group. By then the same
> earlier choices must suffice as at the projection itself.
> The preceding slots and the projection must pass at the
> quiet assignments using the chosen site. Keep this extra
> test off the words up to g, or check the direct
> sufficiency condition of section 2 for the affected
> classes.

This allows different groups at different arms and
different heads. There can be **arbitrarily many** initial
inside inputs and arbitrarily many changes in which ones
use the earlier choices. Section 4 makes the conditions
in this statement precise.

This is ordinary mathematics for [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).
It uses the linked proofs. There are [bounded checks](early_check.py),
with no Lean verification or independent review of the
result. The unrestricted case at J remains open here.

## 1. What is stored

Use one atom o of order one, arrow order
`max(1 + domain order, range order)`, αβη equality, long
normal forms and simultaneous substitution avoiding
capture. Write `S = o → o`, `I = λx.x` and `g : S → o`.
The target `J = λg.g I` has order four. The unknowns have
order at most five. Use [finite preparation](rows.md#3-removing-nesting-from-the-input)
for repeated and nested occurrences and the
[open and pure conventions](uniform.md#1-scope-and-the-spare).
One prepared list asks for a ground body in its leading
parameters (globals) and a spare b. It cannot use g or p
directly. On before inputs the globals are over b,g with
goal g I. On inside inputs they are over b,p with goal p.

Erase g to `λv.b` and p to b. Group the q before inputs
by α-equality of the erased long tuples. Use [restart](retry.md)
below two classes and [the union argument](union_probe.md)
if no ground query on the globals, b and two holes selects
opposite holes on the two erasures. Otherwise denote
the two classes by A,B, their erasures by dᵢ. Keep all
r initial inside indices t. Two indices are compatible if
no such query separates their erasures. This is decidable
by [query synthesis](cuts.md#1-a-fixed-finite-family-of-global-tests)
using the projection decision based on Padovani's
cellularization.

Use exactly the [preliminary alternatives](simultaneous.md#1-setting-and-reductions)
and [finite records](components.md#1-data) R in the
separate-requirements argument. Require a passing choice
for each before case, also on edited heads. Recall the
following data.

* At the remaining steps both classes continue in one
  argument c of a head `Y_s(c)` with siblings s. Its
  slots have type `oᵏ → o`. They miss at b (D), hit at
  p (H inside), or project. The quiet tuples δᵢ have
  no hits. Every branching slot has k ≥ 2 and two
  different quiet directions, first needed under g.
  The words Wᵢ through the slots up to g use only
  unaries transmitting at both quiet tuples.
* A path lists distinct positive-arity slots with arms.
  Write `Bπ(z)` for following it to z, b elsewhere,
  including the slot binders. A named path at t gives
  `Y_s(Bπ(z)) = z` for a fresh z there. Use one path
  ρₜ named on some denotable siblings, or absence.
  At compatible indices require prefixes of one list.
  In an actual application take the longest resulting
  reading after the [preliminary operation](prefix_cost.md#the-preliminary-term).
* Make one vertex per transmitting unary and per quiet
  arm of a branching slot. Shorten just before the
  first letter without a vertex or failing its optional
  [filter](simultaneous.md#2-the-finite-test). Write σₜ
  for this shortened path, empty at absence. At each
  vertex v group the indices reaching v on σₜ by
  connected components of compatibility **among
  those indices**. A coordinate a is R, a vertex v(a)
  and one such nonempty group G(a). Write a(t,k) for
  the coordinate reached at position k on σₜ, counting
  from one. Write π(t,a) for the prefix through a.
* Use the [inheritance relation](components.md#2-two-finite-relations)
  a ⪯ c. Generate it in R by reflexivity, transitivity
  and the following link on a common t. On every
  denotable s there, a hit of `Y_s(Bπ(t,c)(p))`
  implies a hit of `Y_s(Bπ(t,a)(p))`. Declare a empty
  when a ⪯ c for some c with a hit at bottom siblings
  through c on some index of its group.

Here are the precise facts used about the older
requirements. At step j let Q(j,a) be the earlier
branching events needed at a, and D(j,a) the union
of their certificates. Events belong to retained steps.
Use the [tag proof and label invariant](components.md#3-why-the-comparison-works).
A tag is an older written branching variable visited in
the siblings on the named probe. Every such variable
projects on that reading. Its label contributes the
event in the specified direction whose group contains
G(a). The common prefix, tags and directions on a group
follow along its compatibility edges. Moreover,

```text
Q(j,a) is empty at a declared empty coordinate.
a ⪯ c   implies   Q(j,a) ⊆ Q(j,c).
```

For the second property replace just one tag by a
constant miss. On the same row naming both prefixes,
the changed siblings lose the hit where the tag was
used, and preserve it where unused. The implication
on denotable siblings thus forces inheritance.

Use the [same joint placement](simultaneous.md#where-the-facts-come-from).
Bind a block Fⱼ at the first use of the key consisting
of R and label-direction sets per t and per **original**
prefix through ρₜ. On repeats use that bound block.
Its ordinary entries on t are path tests for a prefix
of ρₜ. A path test passes a strict prefix then has H
at the next slot, or passes the whole path. Use D
elsewhere. If D(j,a) holds on a row of t in G(a),
the paid prefix includes π(t,a). The key ensures this
even after reuse. The fact of (j,a) is the specified
projection at that arm of Fⱼ on the prescribed test.
On actually reaching the coordinate in the written
reading D(j,a) holds. These statements concern
ordinary rows, descended from an initial inside t.

## 2. What a reserved row can use

A reserved row comes from shifting a before input
to its erasure inside. For each class h use either
of the following rules. Make this choice for the
whole part retaining both classes.

**Ordinary shift rule.** At any R the prior block
F of this record may have δₕ or **any path test
of Wₕ**. This is [the usual reserved comparison](vectors.md#before-and-on-reserved-rows).

**Direct rule.** At every remaining step with
branching require that on dₕ with the given dark
siblings, the quiet test at δₕ **alone** on the
active callback suffices before. Check this
implication for all denotable before callbacks
at those siblings. Include the edited heads.
With this rule use just δₕ as the promise for F
also on every reserved row of class h.

Here is the proof. Choose this rule only for the
class passing the condition throughout. All earlier
blocks in the **joint placements** can be promised
quiet at this class on such rows by induction.
The siblings in a new outer placement dominate the
dark siblings at the quiet assignment. Indeed they
use label selectors routing to the two opposed arms
on these earlier quiet blocks, the dark separator at
unused branching variables, identities at old unaries
and b at ground. This remains true on older reserved
rows with those earlier joint blocks quiet. One may
use these promises in synthesizing the outer siblings,
including the corresponding positive inside tests.

Before, take just the quiet test on the active
callback of the outer placement. Hence it creates
no new shift there. Inside on an older reserved
row of this class, require the enclosed term to
hit at the same δₕ. This suffices. For the fixed
dark head and siblings, replace p in any inside
callback by g I. A hit at δₕ gives g I there,
so by the direct rule the application gives g I.
The dark application before this substitution
could only give b or p, hence gave p. Improving
the siblings preserves the hit. Shifts made by
other calls later retain the earlier quiet entries.

This establishes the induction. It concerns just
the saved blocks. At the **fresh** call and the
other operations retain all the usual obligations,
including stops on Wₕ. The δₕ entries pass that
word. A direct test at a single new head would
not by itself guarantee quiet entries in the
older blocks used by its siblings.

## 3. A finite test for placing the checks

Use events only at **branching coordinates** c.
Q and D are still defined at every coordinate.
For each such c in R choose a subset B(c) of the
coordinates of R **containing c**. Fix the choices
per record. Compare retained step i with later
step j of the same record by

```text
i ≤[c] j   iff   D(i,a) ⊆ D(j,a)   for every a in B(c).

K(j,c) = D(j,c) ∪ {(j,c)} ∪ {(i,c) | i ≤[c] j} .                (1)
```

For each such comparison to be used, the following
one plan for c must pass. It specifies a unary
expression Jᵤ at every vertex u, possibly identity.
It can use the globals, b, the earlier block Fᵢ
and one ground parameter E. Use the inside answer
to the current parent for E. Run the expressions
along a word by composing them in that order,
outermost first, on a ground hole z. This scan
must hit or transmit whenever indicated below.
On supplied data its ground answer with z free
can only be p, z or b.

1. **Quiet.** For each h and vertex u used at
   δₕ, require Jᵤ to transmit there with the old
   block at δₕ, globals dₕ and E at b. A branching
   vertex is used only at its own arm.
2. **Reserved.** On dₕ at E = b use every allowed
   old block in section 2 for this class. Require
   a hit or transmission on every prefix of Wₕ.
   The direct rule makes this automatic by test 1.
3. **Ordinary.** For each t and 1 ≤ k ≤ |σₜ|,
   put b′ = a(t,k). Take the longest prefix of
   σₜ ending at a coordinate a with either
   * a declared empty, or
   * a in B(c) and a ⪯ b′.

   Use length zero when necessary. Denote the
   resulting length by ℓ. Use every path test
   of **each** prefix of ρₜ of length at least
   ℓ as the old block. On t with E at p require
   a hit or transmission on the first k letters
   of σₜ. When b′ = c require a **hit** if the
   old block lacks the stated projection at c.

The third test may have ℓ **larger** than k.
Also all the tests concern a proposed replay.
They make no assumption about comparisons that
will become true on particular histories.

**Effectivity.** These are finite positive tests.
For a scan with a required hit, guess its first
hit, require safe readings through that position
and force a hit there. For an optional hit allow
also safe readings all the way. A safe reading
uses input p with required result p. For a forced
hit use b with required result p. Earlier hits
can only help. A quiet reading uses p for z, and
the supplied dark data have no other source of p.
After the finite guesses solve one independent
[inside problem](cuts.md#1-a-fixed-finite-family-of-global-tests)
per Jᵤ, treating its fixed list of inputs as
additional parameters. This gives actual expressions
when possible. In the reverse direction a working
plan gives such guesses. Identity and words of old
diagonals alone will suffice in section 5. A diagonal
applies a slot to copies of the same argument.

**Graph test.** Use the [dependency graph](components.md#2-two-finite-relations)
on branching coordinates of all R. At source c
inspect just a in B(c) not declared empty. Draw
an arrow to every branching coordinate f in any
record with G(a) ⊆ G(f), marking it if a ⪯ c
fails. Keep any mark on parallel arrows. Require
no directed cycle containing a marked arrow.
This is the last check.

## 4. Soundness of the construction and the bound

Use the [fresh call with unary parameters](simultaneous.md#5-replaying-the-checks).
Inside each vertex u, in place of its extra list of
diagonals, compose the Jᵤ from **all** comparisons
`i ≤[c] j` in (1). Use a fixed order. Keep the filter
on the outside of this composition. Call the saved
call's test and the fresh slot test first as there.
Thus on a branching slot an extra check runs only
on an agreement at that arm. A disagreement can
use E. A fresh hit still wins immediately. No check
is required on an unextended final slot needing
just its fresh hit.

Fix one comparison and an ordinary row still
reading at position k of σₜ. D(j,b′) holds there.
Hence the defining coordinate for ℓ, if present,
has D(i,a) true. For an empty coordinate there
are no parents. In the other case use (1) and
inheritance at j. Thus the actual earlier Fᵢ test
is among the ones considered in test 3. Its paid
path may depend on the row. The very same test
is used at every position in this scan.

An extra check cannot introduce a first miss.
If this happened at a vertex, the same scan up
to that vertex must already have given a hit at
an earlier letter by test 3. This would have won
even among all the other checks. The same argument
at k with b′ = c shows that a passage through c
forces the old projection in (1). In particular
an extra check may secure that fact **strictly
before** c. Combining the results for all the scans
gives every fact of K(j,c) on any row promised a
written projection there. On quiet and reserved
rows use tests 1 and 2, respectively. A reserved
row need only follow a prefix of Wₕ before an
earlier hit or the required stop. Its earlier
block is covered by section 2. Increasing E from
b preserves the lower bound.

A certificate contains the whole certificate of
each of its events. This follows as in [the
component proof](components.md#3-why-the-comparison-works)
since c belongs to B(c) and comparisons at c are
transitive. Apply that same label lookup. Use an
older label with the same support pair if every
one of its component events belongs to the new
certificate there. Otherwise use the present
Fⱼ slot on its quiet arms and retain the step.
Keep joint placements by key even for steps
not retained.

**Termination.** The [well-quasi-order proof](components.md#4-termination)
applies with B(c) in place of the full predecessor
set there. To see the crucial step, take an owner
(j,c) and collect the parents in Q(j,a) over
B(c). Their coordinate types are targets of the
arrows from c. Within the same strongly connected
component each such arrow is unmarked. Hence
the parent belongs to Q(j,c) and is below its
owner in the order of certificate membership.
All other parents are in strictly lower components.
The minimal bad sequence argument of Nash-Williams
therefore gives a well-quasi-order on the parents
collected in a putative minimal bad sequence.
The finite product of finite-set orders over B(c)
then gives two steps with (1), contradicting
badness. A product over the components of a label
excludes infinitely many new labels.

Consequently the [abstract tree calculation](components.md#4-termination)
using (1) returns a maximum depth H. Parent sets
are still chosen at **all** coordinates, using
earlier branching events, containing supports and
the emptiness and inheritance conditions. Require
at least one new label per retained step. For
N bounding the records and m the slots per callback,
both at least one, use

```text
L = mH
d = 2 + N · 2^(2r(m+1)L) .
```

There are at most L labels on a path, at most
r(m+1) label-direction sets per key and at most
two class losses. Plans introduce no new keys.
Their number of compositions is bounded by the
retained steps times the number of branching
coordinates per record. Take their implementations
from the finite test. The [bounded promotion proof](promote.md#6-termination-and-scope)
with d now gives the decision exactly as in the
[simultaneous calculation](simultaneous.md#6-the-bound).
The auxiliary expressions do not require an
additional recursive answer to the matching
problem. They are supplied by inside synthesis.
The decision checks syntax printing to real terms.
It covers a successful term by the reductions above.

For the original [single-source moves](tokens.md),
return zero on rejection. Otherwise print a
witness or enumerate to one after deciding yes.
Expand, fill the spare when necessary and take
long normal form of ground-head height h. If M ≥ 1
bounds the children from one row, `(q + r) M^h`
bounds all simultaneous local returns in some
successful derivation. Use maxima over preparation
choices and sums for lists needed together.

### A sufficient condition using one earlier slot

For every branching coordinate c take B(c) = {c}.
The graph test is then automatic. On the common
prefix through c on G(c), find a vertex u through
which **only** these indices pass. Allow u to be
the last vertex itself. Write a for its coordinate.

* Require c ⪯ a. A sufficient test is the implication
  from a hit through u to one through c at one common
  index, on every denotable tuple of siblings.
* On each δₕ using u require every **slot** of
  the prefix through c to project. Its direction
  need not agree with the inside direction.
* If u is in Wₕ use the direct rule for that class.

At u use the old diagonals of the whole prefix through
c, in prefix order. Use identity elsewhere. At u the
paid prefix already extends through c, even on an
actual shorter reading reaching only u. A stop in the
old block hits and otherwise the desired projection
holds. No other ordinary input encounters the check.
The other hypotheses give tests 1 and 2. This proves
the criterion at the start.

## 5. An alternating family

Use `P = o → o → o`, `C = P → S → S → o`. The parameters
are Z of type `C → o`, Y₀ and Y₁ of type `C → P → o`,
e of type C and the spare b. Their orders are 4,4,4,3,1.
Abstraction gives order five. Write L,R for the binary
projections, `K a = λ_.a` and `a_d = λz.d z b`. Define

```text
Bᵤ(c) = c L I D                  Bᵥ(c) = c L D I
U(c,w) = c D (K w) D             V(c,w) = c D D (K w) .
```

Use the following table. In the two inside rows write
u₀ for `Bᵤ(c)` and v₀ for `Bᵥ(c)` in this table only.

| Input | Z c | Y₀ c d | Y₁ c d | e x s t |
|---|---|---|---|---|
| A | `c L I I` | `c L a_d I` | `c L I a_d` | `g (λz.s (t (x z b)))` |
| B | `c R I I` | `c R I I` | `c R I I` | `g (λz.s (t (x b z)))` |
| U | `U(c,u₀)` | `U(c,d u₀ b)` | `U(c,u₀)` | `s (x p b)` |
| V | `V(c,v₀)` | `V(c,v₀)` | `V(c,d v₀ b)` | `t (x p b)` |

**Why the test covers the list.** Every surviving
branching slot is the f in the first callback
`λf u v.…` of Z or either Y. The sibling d binds
only ground variables. An edit removing f leaves
no branching. Both classes pass the direct test
at all these heads. At a fixed dark d the supply
is one literal application. Before, trimming
unused quiet projections keeps the test sufficient
by monotonicity.

At U all nonempty named paths are prefixes of
`u (f,left)`. At V use `v (f,left)`. On the U
path at Y₀ both nonempty prefixes ending in p
hit precisely for `d p b = p`. At Y₁ use the
corresponding statement for V. Every other such
hit is independent of d. These assertions follow
by substituting a path callback in the table.
A wrong first slot misses and the inner call
can only transmit on the displayed direction.
Thus each group at the left arm can use its own
preceding unary with c ⪯ a. The inputs are in
different groups since e separates them using
constant s and t. There is no right group.
The old unary transmits wherever the chosen
vertex is used, and f projects at both quiet
assignments. This proves all three conditions
of section 4, including at shortened records.

**A chain.** Use Z first at step 0, then n calls
at steps j = 1,…,n to Y₀ for odd j and Y₁ for
even j. Each call binds `xⱼ,uⱼ,vⱼ` at its first
argument. Use `d = xⱼ₋₁`. End in `e X s t` with

```text
s = u₀ ∘ … ∘ uₙ                t = v₀ ∘ … ∘ vₙ
X l r = x₀ (x₁ (… (xₙ l b) …) b) (x₁ b (… (xₙ b r) …)) .
```

In the left argument use `z ↦ xⱼ z b` for j ≥ 1,
in the right `z ↦ xⱼ b z` in the same order.
At n = 0 put X = x₀. At A,B the assignments are
(L,I,I) and (R,I,I) throughout and the W words
are empty. At U suppose
all earlier x,u are L,I. With the current slots
left free, every later call first enters its
callback, so reaching e exposes the current u
as first head. Even a later use of x at d lies
inside a later unary argument. The outer call
therefore takes the constant in the current u.
The preceding d, if used, is L, so the answer
is exactly the inner call with the current x,u
at L,I. Induction gives p. After passing the
current u the current x is read by its immediate
successor if that successor is charged,
and otherwise at X. In the latter case the later
d's that intervene use only later x's at L.
Thus with the current u set to I the next head
is the current x, in its left direction. There
is no read of the current v. At V interchange
u and v. This verifies the raw chain for all n
and the displayed longest readings.

The cost of the U left event at an odd step is
the previous label's U left certificate. V has
empty cost. At even positive steps interchange
the two indices. This follows from the single
occurrence of d on the named probe at the
charged index and no use on the other. At
step zero both costs are empty. The same costs
apply at the corresponding unaries. The
comparison requiring **both costs at once**
on this history gives the [unbounded sequence
of new labels](components.md#6-a-limit-of-the-proof).
Each earlier occurrence of the same record
requires a distinct singleton at its charged
index. This also proves that the failure of
that rule can arise with actual named readings.

### Earlier checks

For each earlier comparison at U insert just
the old u diagonal followed by the old f
diagonal, **at the new u**. For V insert v
then f at the new v. Use no replay at f itself.
The two comparisons can now be made separately.
In the table, 0,…,4 denote the steps issuing
labels and placing blocks. Retain a step for
later comparisons only when it issues a label.

| Step | Replays for U | Replays for V | Label used | Joint block |
|---|---|---|---|---|
| 0 | none | none | 0 | 0 |
| 1 | none | none | 1 | 1 |
| 2 | none | none | 2 | 2 |
| 3 | none | 1 | 3 | 3 |
| 4 and later even | 2 | 2 | 2 | 4 |
| 5 and later odd | 3 | 1 and 3 | 3 | 3 |

At step 3 the U cost is the event of step 2
on U, which does not include the U event of 0.
But V is free at steps 1 and 3. Thus the new
certificate at V includes the V event of 1.
That inclusion is exactly what permits the
comparison on **both** indices with 2 at step 4.
The next odd step now uses label 2 in its sibling,
just as 3 did. The costs and keys repeat from
then on, proving the table by induction. We can
use the indicated earlier labels and placements.
There is no claim of minimality.

The typed check uses E = `e L I I`. At a new joint
block use the previous label's selector for d,
and at a fresh call the previous implemented x.
For saved F,U₀,V₀ and fresh f,u,v set

```text
x′ l r = f w w                w = F (f l E) (f E r)
u′ z   = u (U₀ (Jᵤ z))       v′ z = v (V₀ (Jᵥ z)) .
```

Use these primed slots in the continuation.
Interchanging the earlier unary tested at u or
v loses V already at step 3. Leaving out that
unary happens to work in this layout, which
reads all earlier unaries of the same kind first.
In general the old path test with H at u and D
at f would miss on a bare f test.

## 6. Checks and remaining case

Run `python3 -B early_check.py` here. The tests
cover 144 typed rows up to eight links with
four variants, plus four typed controls from
[the shift example](recheck.md#5-a-shift-that-cannot-be-omitted).
They use long normalization, finite observation and
separate head reduction. The local placement checks
run over 300 combinations of head, quiet masks and
path lengths, with 240 quiet and 2,052 ordinary
prefix tests. On 81 steps the two history rules
use 81 and four labels respectively.

The direct condition matters. On a reserved
test passing just u of W, the old f can be D.
Appending its diagonal at u would miss. Also,
in [the other alternating chain](alternating.md)
one reading starts with u then f, the other
with f then u. Neither slot belongs to just one
input. The earlier-site argument does not cover
that situation in general. Neither example forces
a long chain in the original problem.
