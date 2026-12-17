# Two conditional choices before the first call

**Draft ordinary theorem at J.** Here is a computable
sufficient bound on simultaneous local returns for
two erased before inputs and at most two groups of
initial inside inputs. It uses the two finite hypotheses
in section 1. Allow any numbers of parameters, other
arguments and slots, with arbitrary slot arities.
In particular there is **no test on the order of
the named inside paths or on how late they can
need an older variable**.

The price is the availability of two choices at
the start, usable under different conditions. A
further condition concerns shifts in saving a new
choice. Neither is assumed in the general question.
This is work for [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).
See the [checks](anchors.py). There is no independent
review or Lean verification of this draft.

A selector that works on *every* return of an input
can be too much to ask. We keep two selectors whose
availability can itself be tested at the relevant
arm. For a third choice needed in opposite directions
by the two groups either we can end one reading,
we can borrow an earlier choice, or the earlier
variables split into disjoint sets. In the last
case we can save the new choice independently of
how many older ones we have accumulated.

## 1. Conditions

Use [the two-level problem](rows.md#1-terms-and-levels),
one atom o of order one, and arrow order
`max(1 + domain order, range order)`. Take long
forms, αβη equality and simultaneous capture-free
substitution. Let `I = λx:o.x`, `S = o → o` and
`P = o → o → o`. With `g : S → o` the target
`J = λg.g I` has order four. At unknown order
through five use [finite preparation](rows.md#3-removing-nesting-from-the-input)
and the [pure and open conventions](uniform.md#1-scope-and-the-spare).
This permits nested occurrences, duplication
and erasure. A ground body can use its parameters
(globals) and a spare b. It cannot write g or p.
Before requests give supplies over b,g and ask for
g I. Inside requests give supplies over b,p and
ask for p. Erase g and p to constant b at their
types. Use the following partitions.

* At most two classes A,B of before requests,
  equal erased global tuples within a class up to
  α in long form. Denote these tuples by dₐ.
* At most two groups of initial inside indices t,
  with no query on the globals returning opposite
  holes on any two erasures in the same group.
  This always allows two indices. Use the [finite
  query calculation](cuts.md#1-a-fixed-finite-family-of-global-tests)
  to find a partition if one exists.

At fewer than two before classes use [restart](retry.md).
With only one inside group use [a saved prefix](short_save.md).
The new assumptions are for the remaining case.
Use positive comparisons, including the shift from
before to inside. An ordinary row descends from a t.
A reserved row comes from a shift. Globals take
arguments called callbacks, binding slots of types
`oᵏ → o` with varying k. At a slot D misses (constant
b), H hits (constant p inside), and the other
entries are projections. A quiet tuple contains
no hits. A branching slot has k ≥ 2.

### Two initial calls

For each a in A,B use a fixed application Zᵃ
with one callback argument. Here is a sufficient
literal form. Write L,R for the binary projections
π_A,π_B. Write K for making a constant function.

```text
Zᵃ : (P → S → o) → o

on dᵢ    Zᵃ c = c πᵢ I           if i = a
                 c πᵢ D           otherwise
on t     Zᵃ c = c D (K (c πₐ I)) .
```

These can be globals. More generally enumerate
globals with a designated callback and fixed
other arguments, for example from the finite
list obtained as in [the test with larger siblings](outer_siblings.md#7-a-test-with-larger-siblings).
It also suffices to provide two particular such
applications for checking. At the callback
distinguish a binary slot and a unary slot.
Check the following using [denotable values](rows.md#2-computing-the-finite-data).

* On dᵢ a single quiet tuple, without any inside
  test, suffices to make the dark application hit
  before. Its binary entry is πᵢ and its unary
  entry is I at i = a. We can give the latter D
  at the other class as in the literal form, or
  use I there too.
* On every t the application hits at the callback
  `λslots.u (f p b)` for a = A, `λslots.u (f b p)`
  for a = B, with f,u the indicated slots.

The initial calls are included in the ordinary
input language. Their use does not add symbols
to the problem. We will charge one full block
for each.

### When a new choice needs to be saved

Use [the before alternatives](vectors.md#1-data-at-a-call)
with **all** possible single-slot edits taken
until a class is lost or no such slot remains.
As usual, one successful course of edits covering
all subsequent tests suffices. At an unresolved
step both classes continue at one position i of
a global y with sibling arguments s. Write
`Y_s(c)` for that application with c at i.
Use dark head and siblings before. Let δₐ be
the quiet tuple trimmed to the readings up to
g and then to the bound name under g, taking
the union for the class. Wₐ lists the first
readings in the callback up to g. Every branching
slot left is at i and opposed, with two different
quiet arms first used under g. Every letter of
either W word is a **full** unary slot, transmitting
on both quiet tuples. An early direction missing
on the other class would allow class removal.

At such steps with opposition require that the
single test at δₐ **alone** at position i suffice
for the dark application with its given dark
siblings on each class. Keep testing sufficiency
on every before callback. This is an extra finite
test on the relevant before data, including at
edited heads. In particular it holds when both
W words are empty. The erased callback then has
no positive tests, and the dark siblings are
kept. The extra test will only be used at the
separate placements in section 4.

One may retain an additional quiet unary identity
if the written callback still meets the enlarged
tuple and the required sufficiency tests pass.
Apply the earlier loss and edit alternatives
first. Use the chosen quiet tuples throughout.

## 2. Which earlier entries suffice?

Nest one call of each Zᵃ around the whole expression,
with distinct fresh bindings. Write Pₐ,Uₐ for its
binary and unary entries. Use the specified quiet
tests before and the minimal positives of the stated
callback inside. On every ordinary row we have

```text
Uₐ is I or H,     Uₐ = I implies Pₐ is πₐ or H .
```

Indeed the three possibilities in the unary-first
test are a stop at u, passage at u followed by a
stop at f, and full passage at the prescribed arm.
These entries persist on descendants. Before, Pₐ
takes the arm of the current class, and Uₐ passes
at least on a. On a shift of an inner call the
already placed blocks are quiet. We make no claim
about ordinary tests on these reserved rows.

Call `Uₐ = I` the domain of the initial choice
αₐ. Its expression on holes l,r is `Pₐ l r`.
We follow a successful **written** expression
with promised entries for its names. Promises
are lower bounds, implemented by terms on the
actual retained names. At every older written
branching variable x keep these properties.

* Its quiet projections are opposed. On ordinary
  rows the projections in a group, where present,
  agree and take one of those two arms. Call the
  corresponding class the direction. If x projects
  in direction a then the row lies in the domain
  of αₐ.
* If x has projections in both groups with different
  directions, also keep **one** label with that pair
  of directions. It has an expression on two holes
  choosing by class on both quiet assignments.
  Its domain depends only on retained entries and
  the initial index t. At each t where x has a
  projection somewhere, the expression on the
  entire domain at t selects the indicated hole
  or gives H. Every projecting row of x is in
  that domain.

We call the second kind a mixed label. These
properties persist under restriction and extension
of rows. They are empty requirements initially.
In the [ordinary descent](short_save.md#at-a-global-step)
an older opposed variable read up to g on any
class permits class removal at the parent. Thus
we exclude such reads in the case to be proved.

### At a remaining head

Use the [preliminary term](prefix_cost.md#the-preliminary-term)
with an inside answer E for the parent, available
by the written solution. The preliminary term
uses the real siblings with each older branching
variable replaced by a constant function returning
E, and a constant callback returning the hole.
It transmits before and hits or transmits inside.
Discharge its hits. At each remaining ordinary
row j, the empty probe on the actual siblings
returns its fresh name even giving all older
branching variables D, old unaries I and old
ground variables b.

Use the [named readings](vectors.md#3-reading-the-written-solution).
A path ν lists distinct positive-arity slots
with projections. `Bν(z)` follows ν to z and
gives b off the path, `Tν(z)` gives p instead.
A named probe gives z at a fresh endpoint z in
the application with either of these callbacks.
Read the written callback. At a new slot v
after ν ask for `Y_s(Tν(v z₁ ... zₖ))`.
Continue by the returned name, or end just before
v on p. A repeated slot takes its earlier arm.
Otherwise the ground endpoint must be p. Write
ρⱼ for the path, ρₜ for a longest one at t,
and use an absence marker when needed.

Within each group the lists are prefixes of
one list. On every common named prefix the set
of older branching variables consulted in the
siblings is the same. We call these its tags.
Here we use [the common reading argument](short_save.md#compatibility-across-inputs).
Actual rows cut the common nominal readings of
old variables at constants. A different reached
head or two different names would separate the
erasures. For tags put a distinct unary around
the result of each nominal variable. A free
reading gives a word on a name. Every reached
tag must transmit for a named result. A tag
in only one of the two sets would allow a
separating query by
giving it a constant at a second name. Repetitions
do not matter. Sets grow by inclusion with the
prefix, since setting a visited tag to D loses
the shorter probe even at endpoint p. Any row
naming a prefix projects at all its branching
tags. No assumption that new tags cease to
appear is needed.

Keep the base record R of head, position, δ and
W data and the ρₜ including absence. For a slot
w named in a group let σ be its common prefix
through w. Write Z for the tags of this particular
prefix and a for the direction at w, if w is
opposed and its arm a quiet one. All of σ, Z
and a here are relative to w and the group.
Only σ and a need be read from R.

### The joint placement

Over all named prefixes of all the ρₜ, consider
each older branching x. If the probes needing
it ask for one direction a, use αₐ. If they
ask for different directions, use its mixed
label. If no probe needs it, use P_A. Route
the two holes to its two quiet arms. Put I at
each old unary and b at each old ground name.
Use these replacements only in the siblings of
an outer call. They preserve or improve the
dark quiet assignments.

Save a full block F from this call, once per
joint key. Take R and, at each (t,prefix), the
set of labels chosen for its tags. Pay for
the longest prefix ν whose labels and those
of all its prefixes are in domain, using the
minimal positives of `Bν(p)`. The empty prefix
is always available after the preliminary term.
These tests have the stated projections then
a first H, or all projections, with D elsewhere.

This works by [the tag substitution](vectors.md#substituting-in-the-siblings).
On a row witnessing the named probe, give
unvisited old variables D. The name survives.
On the current row the used choices supply
exactly the directions needed or H, even if
some written variable no longer projects there.
Giving p at the endpoint therefore suffices.
The actual path ρⱼ is covered since its tags
project. This also proves reuse. A descendant
can read further, but all recorded domains and
paths still determine the same paid prefix as
at first placement.

## 3. The tests at an agreed arm

Let h be the fresh block in the real call with
the actual siblings. For a ground slot use hᵥ.
For a unary v use

```text
full                          hᵥ (Fᵥ z)
passes only on class a         hᵥ (Fᵥ (Uₐ z))
passes on neither              hᵥ E .
```

For a branching slot w of arity k put

```text
d(z)   = h_w z ... z
vⱼ(z)  = h_w E ... z ... E           (z at j)
X_w(z₁,...,zₖ) = d (F_w b₁ ... bₖ)
bⱼ = vⱼ (Uₐ (Jₐ zⱼ))                at the quiet arm of a
bⱼ = E                               elsewhere .
```

The additional unary Jₐ will transmit on the
quiet assignment of a. The default is I.
Only unary parameters from h are needed.

Read ordinary tests as in [the arm comparison](arm_monitor.md#the-expressions).
Use the fresh positives of `Tρⱼ(p)` at a p
endpoint, `Tρⱼ(v b ... b)` if stopping before v.
At the unextended v only hᵥ = H is required after
passage. On the path an h hit wins, then an F
hit wins, and F projections have their designated
directions. A fresh disagreement with F or an
extra arm gives H by E. This happens **before**
any arm test. A unary missed on both quiet
assignments likewise forces H if reached along
the path. A Uₐ test gives I or H inside. Thus,
until the first hit, the only new obligations
are the Jₐ tests on agreed arms.

Promise only the passes actually used and the
first needed hit. Give D elsewhere. In particular
a branching projection at w must be in a group
whose path reached w, with no extra arm or
doubly missed unary through w, and with its
specified quiet direction a. Its row has
`Uₐ = I`. For each earlier branching direction
or earlier singly transmitting unary of class b
on that path it also has `U_b = I`. No domain
is inferred from simply being an inside row.

### For each w separately

Only groups whose longest path could so reach
w need consideration. If there are fewer than
two, or they prescribe the same direction, use
the default tests. No mixed label is needed.

Otherwise the two arms belong to different
groups. We can test **at the arm of one group**
without risking a miss on the other. For a
group of direction a write b′ for the other
class. Use the following cases in order.

1. Suppose a tag in Z projects in direction b′,
   or some strictly earlier branching direction
   or singly transmitting unary in σ has class
   b′. In the arm of a take for Jₐ the expression
   P_b′ applied to z at a and E at b′. On the
   quiet data of a it transmits. At agreement
   in this group all tags in Z project, and
   all the earlier letters passed. Hence
   `U_b′ = I` on the row, so P_b′ gives the
   other arm or H. Jₐ hits. Leave the other
   test at the default. A projection can no
   longer be promised in both groups.
2. With no such conflict, if the two Z sets
   intersect, choose any common x. Its directions
   are the two required ones. Use the default
   tests and inherit its mixed label unchanged.
   Every projecting row of w projects at x.
   This proves the domain obligation, including
   at every t where w can project.
3. Otherwise the Z sets are disjoint. Use the
   following additional placement.

## 4. A mixed choice independent of older mixed labels

Take one new key (R,w). On first use save a block C
by one more outer application. In its siblings
replace x in the Z set for a by Pₐ routed to the
quiet arms of x. There is no conflict by case 3.
Use P_A for the others, I for old unaries and b
for old ground names. These substitutions use
**only the two initial blocks**. The extra quiet
test in section 1 applies, as the dark siblings
are preserved or improved. This placement needs
no new shift. On an older reserved row the empty
path suffices by [the reserved comparison](vectors.md#before-and-on-reserved-rows).
Indeed that argument permits even W applied to p
at this outer callback, and constant p is higher.

On an ordinary row of t in the group of direction
a with w present in ρₜ, pay for `Bσ(p)` if
`Uₐ = I` and for the empty path otherwise. Use
the empty path if w is absent from ρₜ. The empty
payment follows from the preliminary term.
For σ every tag in Z uses Pₐ and needs precisely
direction a, so the same tag substitution as for
F proves sufficiency. This payment is determined
by R,w and Uₐ. It persists on descendants even
if the identities of the tags change at reuse.

At the arm of a let Jₐ apply the diagonals of
the C slots **strictly before w on σ**, in
that order. Each diagonal repeats its ground
argument at every arm. All those slots project
in δₐ. For a unary this uses the exclusion of a
miss on both classes and of a conflicting single
class. For a branch both quiet assignments
project. Thus Jₐ transmits on the required
quiet assignment. On ordinary agreement after
Uₐ passed, C paid through w. The diagonal word
hits on a first stop in the strict prefix or
passes. No miss can intervene.

The mixed label (R,w) uses C_w alone with its
two quiet arms going to the corresponding holes,
b elsewhere. At t its domain requires w in ρₜ,
`Uₐ = I` and passage of the strict prefix on C.
There C_w selects a or hits. Every promised
projection satisfies this domain. These facts
hold already for the C of the first placement,
since the paths, quiet arms and initial blocks
are fixed. The label cites no previous mixed
label. In case 2 we inherit the original label
itself, without adding a new name.

### Putting the calls together

Within the preliminary term put the newly
required C applications first in a fixed order,
then the new F if needed, then the real call.
Omit already placed applications, using their
earlier blocks. Use fresh binders everywhere.
No replacement in any outer sibling needs an
entry of a block newly placed at this step.

On the quiet assignments the unary and branch
formulas give the required projections whenever
specified, and dominate D elsewhere. On reserved
rows and new shifts at F or h, use [the comparison
on the two W words](vectors.md#before-and-on-reserved-rows).
Only full unaries are read, so the only operations
used are `hᵥ (Fᵥ z)`. A first hit on that word
precedes any miss. No current C test, choice,
E or Uₐ is needed. This includes shifts at later
steps with the present blocks quiet. Section 1
excluded any new shift required at Zᵃ or C.
The comparisons hold for arbitrary ground arms
and repeated uses, so they persist under binders
and duplication.

### Count

Let N ≥ 1 bound the number of records R and
m ≥ 1 the number of slots in a callback. Write
r for the number of initial inside indices. Set

```text
L = 2 + N m
d = 2 + N m + N 2^(r(m+1)L) + 2 .
```

L counts the two initial labels and all possible
mixed labels. The budget d counts the two initial
calls, separate blocks, joint blocks with at most
r(m+1) subsets of the labels, and class losses.
This counts full blocks along a syntax path during
the construction. Equality of names means reuse
in that path, never across unrelated branches.

Use [bounded promotions](promote.md#6-termination-and-scope)
as in [the vector bound](vectors.md#from-a-budget-to-simultaneous-returns).
All substitutions and E and the preliminary term
use the same [inside synthesis](cuts.md#2-a-finite-obstruction)
on the physical variables, based on the project's
projection result using Padovani's cellularization.
The successful written terms give existence.
The operations which still introduce unary names
are finite with earlier word places. Induct on
class count and original global depth, using the
finite edits at a head and proper subterms at
local heads.

For a rejected list take zero. For an accepted
one print a witness or enumerate fairly to one.
Expand, remove the spare as required, and long
normalize. For q original before requests, ground
head height h of that witness and B ≥ 1 bounding
[tests per row to one child](tokens.md#2-a-smaller-kind-of-move),
take `(q+r) B^h`. Take maxima over finite
preparation. This bounds simultaneous local
returns on some solution. It is not a bound
on all written solutions.


## 5. Sharing an arm when the orders disagree

Use the literal Zᵃ. Write `C = P → S → o`.
At two globals y,w of type `C → P → o` take

```text
A      c d I
B      c d D
U      c D (K (c L I))
V      c (λl r.d l b) (λz.d z b)
```

for y applied to c,d. Exchange U,V for w.
Use e taking four successive pairs P,S, giving

```text
A   g (λz.x (s (f (u (h (v (k (a z) b)) b)) b)) b)
B   g (λz.x b (f b (h b (k b z))))
U   s (u (h (v (f (a (k p b)) b)) b))
V   s (f (u (v (k (a (h p b)) b))) b) .
```

A written solution is

```text
Zᴬ (λx s.
  y (λf u.
    w (λh v.
      y (λk a.e x s f u h v k a) h) f) x) .
```

The Z globals and y,w have order four, e order
three, and the abstraction has order five. Use
the first Zᴬ in the written expression in addition
to both initial calls in section 2. In this example
each joint placement can use P_A for the earlier
branching variable in its sibling. The real calls
use the implementations of the earlier variables.
All named branching directions are left. So no
mixed block is required. The tests on the two
quiet arms use U_A and U_B respectively.
Use the original expression for E in this check.

The hypotheses apply to the whole lists.
On the dark inputs each displayed head has
just one direct call of c when that argument
is active. For y,w the dark sibling d can
supply D or either projection. Its value is
fixed before invoking c. The corresponding
single quiet tuple suffices, retaining unary
identities if necessary. There is just one
branching slot there, so editing it removes
opposition entirely. Positional names are fresh,
and the occurrence of d in an argument under
a binder never captures that binder.

At y take the record with paths `u (f,L)` at U
and `(f,L) u` at V. The corresponding
[separate arm test](arm_monitor.md#2-a-finite-test-with-separate-arms)
can fail when serving U alone. At V with d = D
the empty probe names its endpoint but no
nonempty path hits at p. The outside scan
therefore cannot monitor either of the two
letters of this path. At U a first stop on
every permissible nonempty test misses at f,
and the empty test also misses at f. Yet the
two-hole expression would have to start at f
since u misses quietly on B. Thus the failure
is the same as in [the common-arm limit](arm_monitor.md#5-a-remaining-obstruction).
At w the roles are reversed. Changing the
last line for y to `c L (λz.d z b)` gives
a related local test where only the **second**
probe on the V path needs d. That variant
still satisfies section 1.

### Why a fixed choice cannot just replace x

For the unmodified family, there is no global
binary term using only the globals and b which
selects L,R on d_A,d_B and gives **any**
nonmissing entry at U. The same holds at V.
Interpret o by three values 0,1,2 with b = 0.
Take triples of values at d_A,d_B and the
chosen inside input, with p = 2 there. Relate
them if some component is zero or the first
two agree. At arrows require preservation on
related arguments. The globals preserve this
relation.

* For either Z, the first slot triple has D
  inside and the second has D on one dark input.
  For a head using the first inside line the
  same argument works with d in the dark calls.
* For the other line, the first slots are
  `d_A′,d_B′,λl r.d_t′ l b` where the primes
  denote the three supplied siblings. Apply the
  related d′ to the first argument triple and
  the second triple with last coordinate set
  to zero. The latter is related. The unary
  triple has D on B.
* The erased e is constantly b on both dark
  inputs. The spare is related to itself.

Induction on terms gives the claim by applying
the proposed selector to the constant triples
of 1 and 2. A nonmissing inside entry would
produce `(1,2,v)` with v nonzero. This also
rules out a selector which hits instead of
projecting inside. It does not exclude the
conditional choices carried by two retained
blocks.

## 6. Disjoint tags followed by a common one

Here y takes `c : C` and two binary siblings
d,j. Use the same initial calls and put

```text
A    c L I
B    c R D
U    c D (K (d (c L I) b))
V    c (λl r.j b r) D .
```

Use e on x,s,r,t,f,u,h,v giving

```text
A    g (λz.x (s (r (f (u (h (v z) b)) b) b)) b)
B    g (λz.x b (r b (t (f b (h b z)))))
U    s (t (u (f (v (h p b)) b)))
V    s (t (f b (h b p))) .
```

Take

```text
Zᴬ (λx s.Zᴮ (λr t.
  y (λf u.y (λh v.e x s r t f u h v) f f) x r)) .
```

For this direct check we can use the first
two source calls themselves as the initial
blocks. Their entries in named projections of
x and r have the promised domains, since s,t
precede those uses. At the first y, x is needed
at U and r at V. Save C with siblings x,r.
The left arm tests the saved unary of C. The
right arm needs no diagonal. At the next y
the common tag f can use the mixed choice C_f
in **both** sibling positions of the joint
placement. The actual call keeps its real
arguments. Here again the single quiet test
suffices at every unresolved step, and abstraction
over the globals has order five.

Omitting the left diagonal loses U. Adding
it on the right as well loses B and V.
Replacing C_f by x alone loses V and replacing
it by r alone loses U. The example tests the
formulas, without claiming that every solution
must use these blocks.

### Checks and remaining question

Run `python3 -B anchors.py` here. The [script](anchors.py)
checks 56 typed rows of the two examples and
variants by long normalization, head reduction
and a finite observer. It also checks 64 path
probes, four later dependencies, 13,754 instances
of the sibling relation and 148,638 comparisons
of the mixed construction, including 744 domain
checks. The finite checks are not the theorem.

The two initial applications and the extra
quiet test are sufficient conditions only.
A retained application which requires a shift
can require a stop on an early unary even when
its intended inside probe ends before that
unary. A test made only at the later branching
arm does not account for this stop. The general
question also allows arbitrarily many before
classes and independent inside directions.
