# A return bound for three different erased inputs

**Draft theorem for independent review.** For the fixed target
`J = λg.g (λx.x)` with order-five unknowns, a prepared list
has a computable sufficient bound on simultaneous local
returns if its inputs have at most **three different erasures**.
There is no bound here on how often one input can be used or
on the number of requests with the same erasure. The three
inputs can have arbitrary types through the stated order.
No agreement of projections or condition on global queries
is required.

In particular this covers **every three prepared requests**.
The new step reduces the number of before inputs at a cut.
If a request uses a local selector on the way to g, another
term may be able to supply g I on that branch. There is a
decidable test for such a replacement, including what the
term must do on all other requests. It can serve one request
even when another request needs the same branch to transmit
a bound variable under g.

The bound for more than three erasures remains open here.
This is an ordinary proof on a draft branch, with [bounded
checks](three_inputs.py). There is no Lean proof or
independent review. The proof uses the earlier [finite
preparation](rows.md), [one-before calculation](one.md),
[common tree](forks.md) and [one inside replay](outsider.md).
We explain where their hypotheses are needed.

## 1. Exact problem and measure

Use one atom o of order one and arrows of order
`max(1+domain order, range order)`. Take `S = o → o`,
`I = λx:o.x` and `g : S → o`. J has order four.
Use long normal forms, αβη conversion and simultaneous
capture-free substitution. A prepared list asks for
one ground body over the unknown's formal parameters,
called globals, and a spare b. The body cannot write g
or p. The globals have orders at most four. At a before
request supply them by terms over b,g and require g I.
At an inside request use terms over b,p and require p.

Use the [input reduction](rows.md#3-removing-nesting-from-the-input)
including repeated or nested occurrences. The hypothesis
is on one list per unknown after the finite choices.
Use the [closing and pure conventions](rows.md#1-terms-and-levels).
For open substitutions close extra names and collapse
extra atoms. In the pure case check inhabitation of the
original type, even on an empty list, and use a pure
inhabitant's long body to replace b at the end. This
can only improve positive tests. Rename under binders.

Erase g to `λh.b` and p to b, normalizing afterwards.
Count **componentwise α-identical** tuples just once.
This uses the given representatives. No test of equality
on arbitrary higher types is assumed. Turn each initial
inside request into a before one by substituting g I
for p in its supplied values. The old ground result was
b or p. This transformation is exact by substitution
and leaves its erasure unchanged.

By the [packing construction](uniform.md#2-a-common-type-for-all-the-parameters)
we can take the slots bound inside the body to be binary,
allowing also unary and ground variables in intermediate
problems. Packing preserves the tests both ways and
cannot increase the number of erased inputs. This proof
needs no bound on the number of calls in a packed prefix.
One may instead retain globals that already bind only
such slots. The global list used in the search is fixed.
A local at a cut has ground inputs only. On before rows
it has a projection or a constant miss D. Inside also
allow the constant hit H at p. D is least, H is greatest
inside. The [two-level comparison](rows.md#1-terms-and-levels)
includes the shift inside on before assignments. All
sufficient tests and comparisons use denotable values.

Group before requests with one dark input d, requiring
the same old local entries within that class. This holds
initially with no locals. Write Q for the set of remaining
before classes and R for the list of inside rows. Each row
of R has one of the at most three d as its input and an
arbitrary assignment of old locals. We prove the result
even at cuts with any finite R of this form. In particular
R is not restricted to rows with one local hit.

**Ordinary steps.** Use the [common continuation](probes.md#1-erasure-and-common-before-tests)
within each class and the [sparse moves](sparse.md) across
classes. A global step sends a whole class to at most one
argument with a common new quiet block of projections and
misses. It can also send inside tests on its d to any
arguments. An inside row gives only inside rows on the
same input. Keep the old entries, shifted when necessary.

For clarity, common erasure picks the same source because
each dark ground leaf in the long supplies is b or a
cut-off g. Distinguish these leaves by fresh names in
each written copy. The selected leaf of the dark ground
answer is independent of the request in that class. On
success it had to be a cut-off g on each request. At
the supplying global site the argument demands can all
be inside. Above it, in the erased head, distinguish
also the separate applied occurrences of each supplied
argument. The same occurrence gives the source on all
members of the class. Set the surrounding ground binders
to b and erase all copies in the inputs of that occurrence.
This gives its common quiet block. The [applied-subterm
proof](sparse.md#3-one-test-for-a-surviving-application)
justifies the one before test together with the positive
shifted tests. These choices can be made afresh at each
head. This is the [class version of the ordinary rule](heads.md#1-inputs-queries-and-moves).

**Measure.** Use maximum global-head depth in the long
body. Give local heads cost zero plus the maximum of
their children's depths, and b depth zero. Every child
of a global step has strictly smaller depth than the
parent. Substitution for old locals by any first-order
expressions on new locals, b and ground holes cannot
raise depth, even with copied arguments. Indeed a path
through the replacement enters at most one of the old
arguments before continuing. This statement concerns
the substitutions from a given witness to a smaller
problem. The terms used for reconstruction can have
greater depth.

## 2. Base cases and splits

Use [inside synthesis](cuts.md#2-a-finite-obstruction)
on R, rejecting failure and retaining a common inside
solution A if it exists. When Q is empty this decides
the problem. The finite binary queries used below are
also effective by [the inside test](cuts.md#1-a-fixed-finite-family-of-global-tests)
based on the repository's projection result using
Padovani's cellularization. A query uses only globals,
b and two ground holes. To distinguish two dark inputs
it must return opposite holes. On restoring g a
projection persists because erasure in a long ground
tree cannot turn another head into a fresh free hole.

With one before class use [the one-before proof](one.md).
There are at most two other global inputs. For a class
the same proof applies to every member at once. Splits
use the common local projections and erased input.
The unary substitutions use those same projections and
an inside answer. The resulting words concern only
inside rows. Each retained letter passes at every
member of the class, and the new spare is missed there.
Keep all members together on the [ordinary steps](#1-exact-problem-and-measure).
In the finite table count the one before slot as a
whole class. A move can pool the finitely many shifted
tests of its members, so increase the one-step row
bound accordingly. Equivalently use the same reductions
of [section 4 there](one.md#4-three-inside-rows-suffice)
to get a finite set of templates and the minimum-depth
comparison of section 7 below.

Take any available local split without misses, discharging
hits and grouping by projection. A total global query
selecting two branches on the represented inputs and
the erasures of Q also gives a split. Use a split only
if all groups are smaller. Substitute away unanimous
local projections. These rules are exact by reusing
the same witness on sublists and applying the separating
operation to recombine answers.

In an unsplit solvable problem with Q nonempty some
class w is **uncovered**, meaning its d is absent from R.
Otherwise normalize the witness with globals supplied
on each represented input, leaving locals free. A b
head would fail that input. Different local heads give
a total separating query by giving different constants
to those locals. A common local head persists before
and has no miss anywhere. This gives a split or a
unanimous projection, proving the [covered obstruction](cuts.md#4-a-necessary-condition-at-a-mixed-cut).

Thus there are at most two represented inside inputs.
The difficult case is a query separating those two but
missing the uncovered input. We first give a reduction
that works even with no such query.

## 3. Moving a before class inside

Suppose a class a gives old local x projection j. We
give a finite sufficient rule. Its success **removes one
entire before class**. Try the rule independently for
each such pair a,x.

**First problem.** Seek a term D₀(z) with an extra
ground local z. Its requirements are

| Rows | Requirement |
|---|---|
| a before | g I with z missed |
| Every old inside row | p with z missed |
| Each other before class k selecting j at x | p on dₖ with k's old locals and z set to p |

This has one before class and the same pool of inside
inputs. On a the resulting open term gives g I even
with z free. Its long normal form still gives g I when
z becomes b, which is possible only if z was absent.
On an old inside row it is constant at p, by the same
argument. On each listed k it must transmit z exactly
on the dark data. The only source of p in that test
was z. The projection persists on the actual before
inputs. There are no obligations on other before classes.

**Second problem.** Keep every other before class and
all of R. Replace a by **one** inside row on dₐ with
its old local entries, except x becomes H. This problem
has one fewer before class. Solve by induction on `|Q|`.

If both problems succeed, implement x in the second
answer by

```text
λz₁ ... zₛ. x z₁ ... z_{j−1} (D₀(zⱼ)) z_{j+1} ... zₛ .
```

The x in this expression and all locals used by D₀
are the original ones. Make one simultaneous
capture-free substitution. On each remaining before
row the value of x is unchanged, including the shift.
On R it can only improve. On a this is constant at g I.
Substitute g I for the single pin of the added inside
row in its successful conversion. With globals still
erased this gives exactly the required before hit.
Restoring globals preserves it. Thus the rule is sound
even when the altered selector is called under a binder,
or repeatedly in distinct arguments.

**When the rule must work.** Fix any successful body M.
On a, normalize with the globals supplied but the old
locals free. Follow the prescribed projections to g.
Call each local visited on that path early. This path
is common to the class. It is the path to b in the
erased tree, since the original success reaches g.
If x is early, M itself solves the second problem.
On the new row the first visit to x returns p.

If no other before class selects j at x, M also
solves the first problem, ignoring z. More generally
suppose just one other class k selects j and the
represented inputs are precisely dₐ and dₖ, distinguished
by a query. At a use M. At k use the following term
Tₖ(z). Supply M with the before globals of one member
of k, leaving the locals free, and cut each outermost
g call, including its argument, to z. This first-order
tree gives z on k's quiet locals. On every old inside
row of dₖ it gives p, since the erased tree already
gave p with those cut points set to b. Combine M and
Tₖ(z) by the query. It selects on both before classes
and on all of R as required. This proves existence
for the first problem without requiring the algorithm
to have M.

The restriction to a use on the way to g is important
for the existence argument. For `g (λv.x b v)` at x = R,
the first use is under g. Replacing x by a constant
at g I gives `g (λv.g I)`, a miss. The algorithm does
not guess where a use lies. It checks both smaller
problems. We only infer restrictions on a possible
solution **after all these attempts have failed**.

## 4. The cut without separation

There may be zero or one represented inside input,
or two which admit no separating query. Use the
[common-tree construction](forks.md#3-one-tree-for-the-inside-inputs).
Here is the check of the additional condition in
that construction.

With at most two before classes there is no binary
local that both conflicts and has a before miss.
With three classes such a partial variable has a
different prescribed projection at each of two
classes and is missed at the third. Neither of the
two can read it before reaching g. Otherwise section
3 would have succeeded using the unique arm. This
is exactly the extra test of the common-tree proof.
It holds for every current witness by the failed
attempts. Within a class the path is common.

In brief, apply [unary reduction](one.md#3-replace-old-locals-by-unary-tests)
to unopposed variables and normalize the inside
trees. Where two trees differ in the next local
head on a path, supplying the earlier projections
and different constants there would separate the
inputs. Thus they agree up to cuts at b. The first
conflicting variable in their union has to project
on **every** before class. With three classes it is
reached before g on at least one, since every
represented input then has a before class. So
it cannot be partial. Its two branches divide Q
into smaller nonempty groups. Route later choices
through this selector and repeat within each group.
The second split, if any, has only two classes in
its group.

This gives [the template](forks.md#4-recording-at-most-two-splits)
with at most two splits and five unary lines.
The transformations use first-order expressions on
new locals, preserving the prescribed directions for
the whole class on each before input. The comparison
by ordered subsequence on each line needs no increase
of global depth. We need neither a price for the
restart library nor inheritance of an extra witness
condition. We will test section 3 again at the next
cut.

## 5. Two separated inputs with three before classes

Write a,c for the covered classes, with inside inputs
t,u respectively. Write w for the uncovered one.
**Each local read on the way to g in a or c takes the
same projection as on w.** Indeed suppose a reads x
with direction j different from the entry at w, even
allowing a miss there. Only c could also select j.
Both possibilities for the first problem are covered
by section 3. The second problem succeeds because x
is early. Symmetry gives the assertion for c.

Take any current solution M. Let Wₐ and W_c be the
sequences of local variables along these paths to g,
retaining just first readings. In each sequence every
letter has the indicated projection on w. Every old
inside row of the corresponding input must find a hit
or a different projection along the path before any
miss. Otherwise it would reach a miss or the erased
g and give b. This is only a necessary statement about
the first departure. The original computation can
have substantial work after a different projection.

### The first private letter

Call a local full if it has one and the same projection
on all three classes. In each word retain the prefix
of full letters up to the first non-full letter, say x
in Wₐ. Then x agrees on a,w. It is missed or takes
another direction on c. It cannot occur at all in W_c,
by the displayed assertion. We call it private.
The corresponding letter of W_c, if any, is different.

Replace a full letter by a unary name on its prescribed
child, at every use in M. Give this name I on every
before class. Implement it by the old letter on its
argument at the prescribed position and A on every
other arm. On an old inside row it passes on the
prescribed projection and turns any different one
into H.

At a private x retain a parameter of its original
arity and before vector. We need its **constant hit**
on rows of t passing the full prefix. The following
term implements it. Write j for the common direction
at a,w. On formal ground arguments z first call the
old x.

* On arm j read the rest of Wₐ after x, ending in zⱼ.
  Use the unary tests just described in the directions
  on w, including for any later non-full letters.
  These tests use A on every other arm.
* On any other arm i give a term transmitting zᵢ
  on c and giving p on every inside row. Use T_c(zᵢ)
  from section 3 on u and A on t, combined by the
  separating query.

This transmits the correct hole on a,w. On c it keeps
the miss or transmits c's chosen hole. On each required
inside row either x immediately hits, a different
projection gives p, or the remaining sequence catches
the necessary departure. There is **no reliance on
the old alternate branch ending immediately**.
Use the symmetric construction at c.

All remaining non-full old locals may be represented
by one variable per arity and before vector with
no inside requirements. Implement such a variable by
one corresponding old local. Use the private variables
as specified even if a vector is repeated.

### A finite template

A common initial segment of the two full prefixes can
be represented by its first letter, implemented by
the segment. On what remains use [the three-letter
rule](triple.md#three-retained-letters-suffice) with
no non-full letters. Thus at most four full names
need be kept. Delete all other full letters to I in
the changed body. Expanding the retained names by
their implementing words and taking first readings
recovers each full prefix separately, including
opposite orders. Every such implementation passes
on the three before classes.

For each shortened prefix require a test at every
position with earlier letters passing and that one
at H. If there is a private letter require a final
test with that prefix passing and the private letter
at H. Set every unmentioned entry to D. There are
at most `2(4+1) = 10` inside tests. The altered body
passes them by following the original erased path
until the indicated hit. If there is no private
letter the whole path was full and cannot require
an endpoint test at b.

On each old row the implemented prefix either
hits or passes. In the latter case a private letter
is necessary and its implementation hits. Thus each
old row dominates a template demand after implementing
the new names. All before behaviour required of
the names is retained. The substitutions leading
to the template, as distinct from its implementations,
use first-order names and have not increased depth.

## 6. Two separated inputs with two before classes

This case matters even when all the original requests
were before. One class can disappear leaving arbitrarily
many inside rows on its input. Let a be the covered
class with input t, w the uncovered one and u the
remaining inside input. Again, every letter on the
path to g in a projects the same way on w. If not,
its a arm is unique and section 3 would succeed.

Use [the guarded words](outsider.md#3-a-guarded-word-on-each-input)
and [one replay](outsider.md#5-one-replay-at-the-extra-input).
We spell out the hypotheses since the starting rows
here need not come from that proof's descent.

* The t word follows the path just described. It
  consists entirely of full unary tests, and ends
  at b. No conflicting selector is reached. Thus
  **there is no terminal selector J₀ to protect**.
  No assumption on entries at inherited selectors
  is needed.
* Use the ground h missed before and hitting on R,
  implemented by A. The guard G passes on a, may
  miss on w and hits on R. Implement it by Tₐ(z)
  on t and A on u. For a local missed on w use h
  or G on a's prescribed child as appropriate.
  For an unopposed local projecting on w use its
  unary test. Orient a conflicting selector with
  L on w and R on a. Guard its R arm by G. These
  changes preserve the before computations and
  can only improve the inside answers.
* The word at u reads unaries and takes L at
  selectors, retaining first readings. R now
  answers through G. Thus it ends at b or a
  successful endpoint. Up to its first selector
  F it has a unary prefix β. Every unary passes
  on w. A unary missing on a is absent from
  the t word.
* Use the [five-name shortening](outsider.md#4-shortening-the-two-prefixes)
  on the t word and β. It also ensures that a
  retained unary in the rest of the u word uses
  only unaries occurring at u. Keep F if present
  and let it stand for all selectors. If absent,
  one unused representative suffices. When present,
  in every such application put `F (V l) (G r)`.
  V passes on w, is allowed to miss on a, and
  replays the entire original u word as unary
  tests. At old selectors use the L arm with
  A on the R arm.
* The [template tests](outsider.md#5-one-replay-at-the-extra-input)
  now suffice. A hit before F is recorded in the
  shortened prefix. At F require R or else L and
  a hit of V, or in the good-endpoint case also
  allow a full pass with all remaining required
  letters passing. On each old row one of these
  tests is met. Test the t word by prefix hits
  alone. At most `5 + 5 + 3 = 13` inside tests
  are needed in this version.

This is exactly the forward first-order substitution
and reverse domination of that proof. The use of
one word per inside **input**, no matter how many
old assignments it has, is essential. All before
obligations use the common local vectors of their
classes. This argument uses neither the hypothesis
on inherited selectors there nor its minimum-price
proof. Section 3 supplies the needed restriction
at the current cut directly.

## 7. Effective termination

Induct on the number of before classes. Inside-only
and one-class calls are already decided by section 2.
For a fixed larger count search as follows.

1. At entry and after an ordinary global step, take
   the reductions and splits of section 2. On fewer
   classes use the inductive decision. Reject the
   covered obstruction after the splits. Try section
   3 for every pair. These calls use strictly fewer
   classes. Accept if both problems of one pair succeed.
2. Otherwise use section 4, 5 or 6 as applicable.
   Guess a covering template. In the common tree
   every unary line has length at most the old
   variable count. In the other two cases there are
   boundedly many new variables, vectors and tests.
   In all cases guess before promises shared within
   classes and inside promises covering at least
   one template test per old row on its own input.
   Check simultaneous implementation for each new
   local by [inside synthesis with ground holes](forks.md#5-the-template-search).
   At a direction give p to just the required
   hole. On dark quiet data this forces the exact
   projection, which persists before. At a hit
   use all holes b. These are finite choices with
   constructive reconstruction. No guess of M or
   of a bound on its size is involved.
3. Prune if a preceding template of this search
   embeds in the new one. Use equality up to
   numbering for the two finite families. Use the
   [line subsequence comparison](forks.md#5-the-template-search)
   at equal finite control for the common trees.
   Match all before classes and global inputs,
   including the full list of surviving requests.
4. At a retained template do the local reductions
   and splits again. Use smaller-class decisions
   as needed. Take an ordinary global step on
   each remaining nonempty branch. Recurse at its
   children. Fill any unconstrained argument with
   the spare at ground type.

For fixed class count, splits reduce row count,
and removing unanimous projections reduces local
count at equal row count. Successive templates have
an intervening global step. The comparisons give
a well-quasi-order on the finite union of families,
by finite products and the word case of Higman's
lemma. No infinite path survives. This reasoning,
finite branching and termination of the inductive
calls give a terminating search.

Soundness uses reconstruction by the sufficient
moves, verified promises and section 3. For
completeness choose a minimum-global-depth solution
at a retained template. Reductions up to the next
global step do not increase this depth. If a
solution remains to be sought at that step, a
witness without a local head is available after
the reductions. Its arguments have strictly
smaller depth. On continuing past section 3,
the forward transformations produce the next
templates without increasing it. Thus the minima
strictly decrease along the indicated descent.
An embedding gives an earlier witness from a later
one at no larger depth, contradicting this decrease.
This proves completeness without needing the search
to compute a minimum.

**Bound on the original request list.** On failure
return zero. On success print, expand and normalize
the reconstructed witness, including any pure
replacement. Measure its height h in **all** ground
heads. Let K ≥ 1 bound the total number of child tests
of one original [single-source move](tokens.md) on
one row, computable from the original finite menus.
For n original requests use `n Kʰ`. The derivation
on this witness has at most that many rows on a cut,
hence at most that many simultaneous local returns.
Take the finite maximum needed in the original
preparation. This is a sufficient bound for some
solution. It is not a uniform bound on all witnesses.


## 8. A replacement that has to transmit

This example is at a cut, with two old locals x,v.
Use `P = o → o → o`, `C = P → S → o` and a global
`Y : C → P → S → o`. It has order four. Abstracting
over Y,x,v gives order five. Write L,R for the two
projections, K for the constant-function constructor
and D for constant b at the indicated arity. Use

```text
c₀ = λf h.h (f b b)
M  = Y c₀ x v
```

Here are four before requests. The first two are
different before and identical after erasure.

| Label | Y applied to c,f,h | x | v |
|---|---|---|---|
| a | `f (c f h) (g I)` | R | D |
| a₂ | `f (c f h) (g (λz.f b z))` | R | D |
| c | `h (g (λz.f (c f h) z))` | R | I |
| w | `g (λz.f z (c f h))` | L | D |

Take as R in the problem all inside assignments on
these inputs for which M gives p. On the first
erasure this means x hits or x selects left and v
hits. On the second, v hits. On the third there
are none. Both a requests use x early. On c the
first use of x is under g.

The query `Y c₀ (K (K l)) (K r)` chooses l on
the first erased input, r on the second and b on
the third. Use it with l = M and `r = v z` to
make D₀(z). With z missed this succeeds before
on both a requests and on all inside rows. With
z = p it gives p on the quiet c test. In the
second problem M still works. Replace x there by
`λl r.x l (D₀(r))`. All four before tests and
all old inside tests still succeed. Using M alone
in place of D₀(r) loses c because it puts g I
where c needs r. This displays the role of the
last line of the table in section 3.

Run from the repository root with Python 3.9.6.

```sh
python3 -B experiments/closed_children_overnight/j_five/three_inputs.py
```

The [program](three_inputs.py) checks the orders and
erasures and makes 161 typed tests on that example.
It also checks the late-use failure and 12 before
directions for the private implementation. For the
two full prefixes it checks all 4,225 pairs of words
without repeats on four names. With and without
a two-letter continuation starting at a private
letter, it checks 135,720 minimal departures by hit
or change of direction. Those departures use a
successful alternative arm. The proof only needs
that an alternative is possible. These bounded
checks do not run the recursive decision procedure.
