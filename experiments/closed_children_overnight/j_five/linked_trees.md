# Several link calls for one projection

**Order five at J. Draft theorem for [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).**
In the input family of section 1 there is a computable
sufficient bound on simultaneous local returns. A test
on the main chain can depend on several links on either
before input. One choice may depend on further choices.
The final arguments and the links may themselves take
functions and be used inside arguments to themselves.

This removes the [one-link restriction](link_deadlines.md#8-checks-and-limit)
and allows function arguments. It also removes the
[fixed A direction](branch_sites.md#8-scope-of-the-checks)
for shared slots in the indicated tree case. It keeps
the before root forms, the main-chain and inside tests
and a coverage condition at the final test. We make
no unconditional decision claim. The proof allows
unrestricted witnesses for these inputs. It is ordinary
mathematics for review, without Lean or independent
verification.

**How the bound is obtained.** Write down the word of
visits that produces one projection. Different links
in that word can have different functions. In section 6
reversing two of them changes the answer from yes to
no, even allowing all witnesses. First show that the
words are enough, including when an earlier slot misses
or returns a hit. Then the [single-line theorem](one_line.md)
decides whether a finite sequence of blocks can implement
all the words. It combines separate calculations for
the different arguments. Finally print a term and
count the rows it can produce.

## 1. Setting

Use the [prepared lists](rows.md#1-terms-and-levels).
There is one atom o of order one and arrow order is
`max(1+domain order, range order)`. Equality is αβη.
Use long forms and capture-free simultaneous substitution.
The fixed target is `J = λg.g (λv:o.v)` of order four,
with `g : (o → o) → o`. The body of the order-five
unknown can use its leading parameters and a spare b,
but cannot write g or p. Two before inputs A,B want
`g (λv.v)`. A nonempty finite set T of inside inputs
t wants p. The spare can be an argument. Apply
[the closing convention](uniform.md#1-scope-and-the-spare)
for extra names and atoms, or for pure solutions.

Use `Bₙ = oⁿ → o` for n ≥ 0 and let C range over
`Bₙ₁ → … → Bₙₕ → o` for h ≥ 0. The lists may differ.
At least one of the arguments below has order three
for exact order five. There is at least one parameter
of each kind, all of order at most four.

* A final F takes a list of C's and returns o. Its
  before supplies start `g (λv.… )` with bodies
  over the arguments, b and v. Inside use any
  supplies over the arguments, b and p.
* A continuing Y takes a distinguished c of type C
  and links d, also of C types, and returns o. The
  variables bound in c are the slots s. Before use

```text
Y_A(c,d) = c (W₁(c,d)) … (Wₕ(c,d))
Y_B(c,d) = c (V₁(c,d)) … (Vₕ(c,d)) .
```

  Each W,V of the slot type uses only c,d,b and
  the indicated binders. There is no restriction
  on how many times or in what order they are used.
  Inside allow any Yₜ over b,p satisfying the
  conditions below.

Write D,H for constant b,p. A dark value is over
b alone. At C, use trees on the formal slots with
leaves b or, inside, p. A slot of arity zero is a
head with no children. Reduce repeated formal slots
along a path to the previously used arm. The first
use of a constant would have ended the reading.
These finite trees represent all denotable values
for testing at this level. Use the [substitution
order](rows.md#1-terms-and-levels), including the
inside shift at earlier levels. At Bₙ use D,H
and the projections inside, D and the projections
in the dark case.

### Conditions

1. Write ⁺ for replacing the b's of a particular
   supply by p. Test on all inside arguments

```text
Yₜ(c,d) hits   implies   Y_A⁺(c,d) hits.                        (1)
```

2. At each s require that Vₛ itself be constant b
   or that there exist t on which every hit of
   Yₜ has some passing test of c with D at s.
   Other slots in that test are unrestricted.
3. For F take any two tuples of reduced dark
   trees giving v in the respective before
   bodies under g. Compare at each argument,
   starting at the root. Require that wherever
   the path so far has identical formal heads
   on A and B, a B head still needed to return
   v has a head on A. The two new heads need
   not agree. Stop the comparison down a path
   after distinct heads. Only B nodes visited
   in returning v need be tested. No coverage
   is required in the other direction.

A node is visited when putting a fresh unary
guard at it above its result makes that guard
occur in the normal word ending at v. Giving
the guard I leaves v, so the only other heads
of this word can be guards. This also works
with all guards present at once. Thus these
conditions are finite. For first-order F
arguments condition 3 says that an argument
used on B must also be available on A. One
can use the stronger path inclusion condition
of [the earlier test](link_deadlines.md#1-precise-input-family).

### Reductions used

We recall the arguments from [the tree case](branch_sites.md#1-supplies-and-a-finite-test).
They need no restriction on the directions of
slots for the following purposes.

* Check the inside demands alone, rejecting if
  they have no solution P₀. Call V ⊆ T free
  if one global query on two ground holes
  selects the first on A⁰ and V, and the
  second on B⁰. Here ⁰ erases g to constant b.
  The query can use the parameters and b but
  no slots. Use [inside synthesis](cuts.md#1-a-fixed-finite-family-of-global-tests)
  via the projection decision based on Padovani's
  cellularization. Positive first-hole tests
  suffice by disjointness below. When T is
  free solve A with T and B alone by the
  [one-erasure result](common.md), and use the
  query to combine the answers. Assume now
  T is not free.
* At bits forbid two hits, and at functions
  relate denotable values taking related arguments
  to related results. The globals respect this
  disjointness on A⁰ and t by (1) and the
  erasure of F. At ground a hole selected on
  A⁰ thus precludes p or any other hole on t.
* Follow main c bodies. A hit on t requires
  another hit of c by (1). On B the before
  supply starts at c. By condition 2 every old
  slot therefore has a D on some such reading
  and that D persists down the chain. This
  rules out a slot as head. The spare also
  fails. A successful answer has a chain of
  Y's to a first F without any assumption
  about its link or final argument syntax.
* Call each Y occurrence of that chain a block.
  On erasing g, each of its main callbacks is
  constant b even with its own slots arbitrary,
  by induction back from F. Thus on erased
  links a,b′ the incoming assignments are

```text
Aₛ(a) = Wₛ(D,a)       Bₛ(b′) = Vₛ(D,b′) .
```

  They are computed from the outside in. A
  projection attained on erasure persists on
  restoring g. The needed paths to v persist
  on erasure since no earlier closed argument
  can manufacture the fresh v.

## 2. Computing the words

An **address** is an argument number and a path
of child numbers in its reduced tree. For a head
at that address, give the formal slots above it
the path projections. Give the remaining formal
slots distinct fresh constant names. The answer
is the name of the head there. This is the
address test of [the tree argument](branch_sites.md#2-a-test-through-a-part-of-a-link).
Disjointness implies that an inside tree opposed
to a dark A tree agrees on its formal heads or
cuts to b, until a b leaf of A. Indeed with the
path fixed one can give the two competing names
opposite bit assignments.

### Initial positions

Choose F and dark trees satisfying its before
tests. Trim unvisited B subtrees to b. This
preserves v by setting their unused guards
to constant b. Use as positions the formal
heads in the **A** trees. At the two trees use
the following plans.

* At A alone write the A head with a plain
  site above it. Its children remain on A
  alone. A leaf b with no B requirement
  can be replaced by P₀.
* When both heads are required keep a common
  head, continuing down the children, or
  split. At a split use the B tree literally
  on the second arm. Use the A head on the
  first, with children on A alone. Equal
  heads may split too.

Condition 3 covers every needed B head.
These plans have [the closure property](one_line.md#1-finite-input-and-exact-problem).
A new split makes the remaining A descendants
plain. It need not change the A heads.

For each t put distinct unary tags above the
A heads and p at the b leaves. Apply Fₜ.
Require a word wₜ on p. There is one letter
for every visit to a position, including
repetitions. This calculation is independent
of all the plan choices about how to transmit
the heads. For R a set of positions let T(R)
consist of the t visiting a position in R.
Declare R free if T(R) is free. This family
is downward closed.

### Block data

Choose Y and two tuples of reduced dark trees
a,b′ for the links. Use just slots s for which
Aₛ(a) projects. Classify by Bₛ(b′). The same
projection makes a neutral, another projection
a choice, and D an A test. These are exactly
the three kinds in the [single-line calculation](one_line.md#1-finite-input-and-exact-problem).

For each such s, leave its ground holes free
and evaluate Wₛ(D,a), after putting a different
unary guard over each formal head in the links.
This gives a word ρ(s) on the chosen hole. Its
letters are the link addresses. An address is
always visited after its ancestors. Distinct
calls of the same link need not reach the
same addresses. Keep the order in this word.

The finite test of lists Lⱼ uses all positions j.
For each t concatenate the lists along wₜ and
take first occurrences, giving π. Form Pπ by
testing these slots on their A directions, with
b on the other arms, and ending at p. Let a|π
keep just the nodes in the words ρ(s) for s
in π, using b elsewhere. Require

```text
Yₜ(Pπ,a|π) hits.                                               (2)
```

The reader set of a link address e is
`R(e) = { j | some s in Lⱼ has e in ρ(s) }`.
Retain a only at addresses with nonempty reader
set. Compare with b′. Use the same kept, split
or plain plans as for F, with one change.
At a subtree needed on B alone simply write
the B tree. There is no inside requirement
there, as proved in section 3. A b on both
sides may use b. These are precisely the
link plans offered by the block. The data
are finite and effectively enumerable.

## 3. The guarded word calculation

We prove the transfer of [the full word test](link_deadlines.md#2-the-exact-effect-of-one-call-on-a-word)
to these blocks. In an inside calculation the
upper call

```text
Y*(c,d) = c (W₁⁺(H,d)) … (Wₕ⁺(H,d))
```

dominates Yₜ by (1) and monotonicity.

Let w be a word on p of current slot tests
in their A directions and old unary guards.
Use b on every unused arm. Write π for the
first current reads. Suppose (2) holds.
Give a|π a free unary guard above every
retained head. Then Yₜ on this callback
and these links gives exactly the effect
of substituting ρ(s) for s in w, up to
first occurrences. The old guards remain.

Indeed Y* gives the indicated word. With free
guards the A path for each s still ends at its
chosen hole on changing b to p and the inner
D to H and deleting the unvisited subtrees.
One way to see this is to give the possibly
cut subtrees their own guards before evaluating.
Unvisited ones do not occur in the result.
Put D at all those guards. No visited part
has changed. Replacing the original b's and
inner D by fresh constants could not change
the result either. Putting b back could not
turn a different endpoint into the selected
hole or remove any guard.

The actual Yₜ result is also a word on p by
(2) at identity guards. Deleting repeated
current slots at this test is valid on all
first-order values. On every assignment of
I,D,H to guards the actual result is bounded
by the upper one. A missing letter contradicts
this by putting D there and I elsewhere. A
reversal does so by putting H at the earlier
letter below and D at the earlier letter
above. The upper word uses **all** available
guards. Hence first lists agree. This proves
the substitution assertion. It remains true
on replacing guards by whole words, including
ones with common letters.

The word can also be used as a lower bound.
For the callback it is enough to prove domination
by the actual continuation when all slots have
their A projections, D or H. A successful path
uses the prescribed projections up to a stop
or the end. Give unused slots D. This is a
lower successful assignment even if the original
tuple had other projections. Monotonicity
therefore gives domination everywhere. For the
links it suffices to dominate the guarded a|π.
All other subtrees have bottom requirements.
This explains why an early hit or a cut in a
different call of the same function does not
require a further case here.

## 4. Why arbitrary successful syntax gives these data

Take the dark trees of the actual erased arguments.
Use all their A heads at F. We give details of the
order argument since allowing a choice to depend on
several links is the point of this question.

### Raw writings

For a position use the address test on A⁰ leaving
**all** main slots free. For a link head use it
leaving all strictly outer slots free. Follow
the open normal result on their actual assignments
to the formal name. This gives a direct word of
slot reads, all projecting on A. At a link head
use this word **through** that head, including
the route through ancestor nodes. Do the same at
each initial position. These readings give the raw
slot words in the finite problem. For the moment
ignore their division into parts.

To see how they compose fix any one block i and
guard every actual slot of i separately. Recompute
the inner assignments, leaving the guards free.
On the A route to a name, a direct read of a slot
of i contributes that guard. A direct read of a
slot of a strictly inner block contributes the
word computed by its W with the guards in its
links. All assignments outside i are computed
with this same variation, not frozen after the
original evaluation.

Here is a justification of the rule for a link.
With older guards free normalize the link, keeping
its own formal slots free. It has guard words above
formal heads and leaves. Reduce repeated formal
slots. This is valid for each I,D,H guard assignment
and hence gives the same orders of first reads on
any route to a hole. The address test reads the
guard words from the root **through** the indicated
head. We may repeat this entire prefix at that
head. Under any concrete guard assignment reaching
it the earlier guards on this path have already
transmitted. In particular this preserves first
reads even for nested calls with different formal
arguments. It now suffices to substitute these
prefix words for their address tags in ρ(s).
Only visited addresses matter. Guards over an
unused b leaf do not contribute to a route to
a hole.

This proves by induction that for each block at
each position, its list of first guards is the
Lⱼ of the [word expansion](one_line.md#1-finite-input-and-exact-problem).
It also proves the support assertion used below.
Every direct read at an address has its slot
listed on all the readers of that address,
including when another use of it came first.

### The tests on t

On t replace main calls by Y* with the actual
globals in all links and final arguments. A hit
persists. Disjointness between the erased A and
the upper assignments holds successively by
applying the relation to W with D against H.
At F a t head therefore agrees with A, or
cuts to b, as long as A has a formal head.
Putting p at the A leaves and restoring any
such cut cannot lose the hit. Thus wₜ ends
in p. Every visited formal head really projects
to that name in the t address test. To check
this, mark the first cuts to b. A path through
a cut would end at b even on the upper input.
Replacing any subtrees at A leaves by p can
only end the path earlier. More formally, put
a unary guard at each of the replaced leaves.
Changing it from I to constant p truncates
the normal word at its first occurrence.
A b cut in a discarded suffix is irrelevant.

For a visited head, vary just the slots of
block i and recompute all inner assignments.
The address tests reach the same name on A⁰
and t. Their first reads of i agree. A slot
read on only one side could be set to constant
1 there and D opposite, with names 0 on that
side and 1 on the other. A reversal could
be tested with constant 1 at the earlier
slot on each side and D opposite, with names
0. Both contradict disjointness. Projecting
directions agree by the same relation. This
is [the address comparison](branch_sites.md#reading-a-position).
It applies also with all old slots varied
independently to compare direct reads.

Now mark the actual slots of i on t, retaining
any constant stops for the moment. The prefix
duplication argument above applies to the
guarded final arguments. Truncating at the
A leaves keeps an initial segment of their
combined guard word in Fₜ. All retained slot
reads project. Thus π in (2) is a prefix of
the projecting first reads in the callback
at i on its upper tuple. In particular this
is not an inference from independent successes
at the separate arguments.

Leave just this Yₜ actual with the other main
calls upper. The result still hits. Its links
are disjoint from the dark a. Apply
[the prefix test](branch_sites.md#2-a-test-through-a-part-of-a-link).
For clarity, the links must retain the dark
heads in ρ(s) for each projecting read s
of π. A first b cut on the route loses that
hole even with the remaining b leaves raised
to p. Enlarge the callback to the path with
p on every side arm, and the retained link
trees by p at cuts. The hit persists. Changing
the path endpoint to b now loses even the
upper hit. Assign distinct ground names to
the p sources. The selected one in the actual
calculation had to be that endpoint. Restore
b on side arms and at link cuts. This gives
(2) and proves that at every relevant link
address all t in T(R(e)) reach the A name.

### Dividing the writings into parts

At paired heads, compare the two address tests
with all old slots free. Every t visiting the
site projects there on the A name. If the first
open heads differ, the readers are free. Indeed
give all the old slots distinct constant names,
with distinct names for the formal holes as
well. All relevant t select the A name by
disjointness and the projection just proved.
Send the B name to the second hole and every
other name to the first. This global query
permits the required split.

A common neutral head can be fixed to its
projection on A, B and all relevant t and
the comparison repeated. There are finitely
many old slots. At a common formal name one
can keep the head. At a common slot of different
directions, split with that choice. Preceding
neutral reads give the common part. If a
fixing suppressed repetitions one can keep
them in their original order, since they are
neutral. After a split take the remaining A
reads as an arbitrary word. At a site on A
alone take the entire A writing as arbitrary.
These rules give actual plans, keeping all
L lists. The argument needs no fixed A value
for any slot across different link assignments.

## 5. Sufficiency and the return bound

Use the [single-line theorem](one_line.md) for these
finite data. If accepted take its printed sequence
in order from the first F outwards. At each block
abstract fresh slots for c. The links refer only
to strictly outer blocks. Use the chosen tree plans.
At a slot test in an arbitrary word use its required
A arm. In a common word put the continuation on
both used arms, allowing them to coincide. Use b
elsewhere. At a selector put the two continuations
on the different arms or use the witnessing global
query if empty. Use the literal B subtree on the
second arm. All duplications are capture-free.

From outside in on erasure the required projections
hold. On A the printed links retain the nodes
visited by each listed slot, and on B they retain
every required head. At b a tree may increase.
Induction down the common portions and then on
the respective arms proves this, since the
selectors are available in scope. The projections
used by the final tests persist on restoring g.

On each t use wₜ with its letters replaced by
the writings on the A route, including the
chosen local selectors. This gives a lower word
at F on the indicated projections, D and H. A
global selector used on a visited head transmits.
An unvisited node can be cut, since its guard
does not occur in the word. Now process each
block in order. Its retained link nodes in (2)
have t among their readers, so their words give
the required lower bounds with the A arms.
The slot substitutions of section 3 are precisely
those of the finite calculation. First occurrences
along wₜ are determined by the first lists at each
j. Thus each step preserves a lower word on p
and the final empty word gives a hit.

This proves the decision in the stated family.
On acceptance take the constructed witness or
enumerate until finding one, now justified by the
decision. Normalize with all auxiliaries expanded.
For ground-head height h and M ≥ 1 bounding the
number of tests per row across all children in
a move of the [single-source rules](tokens.md),
use `(2 + |T|) M^h`. The bound counts all rows
at any node and hence bounds simultaneous local
returns. Use zero on rejection. It is not a
minimum claim.

## 6. Reversing two calls changes the answer

Here is a whole family with a short independent
invariant in the single-line search. Write
`S = o → o`, `P = o → o → o`, L,R for the
binary projections, K,K₂ for constant formation
and I for the unary identity. Use

```text
Y : (P → S → o) → o
Z : (S → S → o) → S → S → P → P → o
F : S → P → o .
```

The parameters have orders 4,4,3. The unknown
also takes b and has order five. Give any word
w over d,e,a,r. The first two are unary links
and the last two binary links of Z. Let `A_w`
be the unary composition in that written order,
outermost first, interpreting d,e as themselves
and each binary q as `λv.q v b`. Let
`B* = λv.a b (r b v)`. With c the callback
of Y and f the callback of Z, the supplies are

| Row | Y c | Z f d e a r | F h X |
|---|---|---|---|
| A | `c L I` | `f A_w I` | `g (λv.h (X v b))` |
| B | `c R D` | `f B* D` | `g (λv.X b v)` |
| 0 | `c D (K (c L I))` | `f A_w D` | `X p b` |
| 1 | `c (K₂ (c L I)) D` | `f D (K (f A_w I))` | `h (X p b)` |

**Exact answer.** A solution exists if and only
if w starts with d or e. In particular `da` works
and `ad` fails. The empty word fails. Repeated
links and arbitrary length are allowed.

To check (1), at Z on row 0 increase D to I
and the internal b's to p. On row 1 if the
inner call misses, both outer slots have D
and the outer call misses by monotonicity.
The same argument works at Y. The first slot
has the required D test on row 0 at Y and
row 1 at Z. The second is D on B. Condition
3 holds directly. Use `F I L` for P₀.

If the first letter is unary take

```text
Y (λx u.
  Z (λz k. F (λv.k (x v b)) (λl r.z (x l r))) u u x x) .
```

On A and B, z transmits. On row 0 the first
Y assignment gives x a miss and u the result
of the inner call as a constant. In that inner
call x is L and u is I, so the result is p.
Thus A_w hits via u **before** testing x.
On row 1 h reads k and the inner Z call then
reads x first among Y's slots. The inner Y
call passes, so the outer one passes. This
uses two blocks.

For the converse, the full set {0,1} is not
free. Use the [agreement relation](link_deadlines.md#7-two-calls-are-needed)
on A⁰,B⁰,0,1. Over a ground set containing b,p
and two fresh elements require agreement of
the first two outputs whenever none is b. Use
related functions on all related inputs. At
both Y and Z each outer slot is constant b on
at least one row, so the slot tuples are related.
At F the before erasure gives b. All expressions
preserve the relation. Two distinct non-b holes
common to the rows therefore exclude a global
separator.

At F the two directions at X must differ. Its
readers include both inside rows. Its initial
Q must therefore be paid, and only x of a Y
block can pay. Moreover whenever x occurs in
that block's L at X it must be preceded there
by u. Indeed row 0 reads just X and an x-first
probe fails (2).

Suppose w is empty or starts with a binary link.
There is a permanent invariant on the X line.
There is a first outstanding Q and no arbitrary
gap before it. This holds at the start.

* To place x before that Q would first require
  placing u there. This cannot be done in a
  common gap. Thus this Q cannot be paid.
* Before it, the only possible placement is
  the first slot z of Z, projecting on **both**
  sides. Its second slot misses on B. For empty
  w there are no link insertions. Otherwise the
  first binary q of w has to be L on A and R
  on B. Indeed both binary links must be R to
  pass B*. This first site needs a split with
  X among its readers. It therefore inserts
  a new Q before any new arbitrary gap. There
  is no earlier insertion in this step that
  could have used the same site. Grouping
  leaves a first Q as required.

This proves the invariant and precludes success
for every witness. Even in a positive instance
one needs Y and, to introduce any arbitrary
gap before a first payment, Z. The displayed
two calls are minimal.

For `da` the required order is visible in one
Z placement. With a common diagonal probe at X
the d site gives an arbitrary gap for u. Next
the a site needs a payment with x. Its common
gap can test x, meeting both requests. If one
assigns **one** number to z and insists on a
strictly earlier payment and a strictly later
use of the opening, this forces
`z < u < x < z`. Even changing the number of
blocks cannot achieve the strict version.
Every z used before a first payment needs its
own earlier x, which again needs u from an
earlier z. A finite line would have a first
one. The separate sites are essential for
that rule.


### Using functions at the links and at F

This example can also require arguments that
take functions. Use

```text
C = (o → o → o → o) → o → o → o
[q] l r = q (λi j k.q (λi′ j′ k′.j′) i j) l r .
```

Replace each of the four links and the two F
arguments by one of type C. At each use in the
supplies read a binary by `[q]`, a unary by
`λv.[q] v b`. Leave the Y parameter unchanged.
These operations commute with substitution.
An arbitrary solution at the higher types yields
one at the displayed types by defining the new
parameters from the old ones by those wrappers,
at all four rows. In the other direction give
`λf l r.x l r` for a binary x, and
`λf l r.u l` for a unary u. Decoding then gives
the original functions by βη. Thus the criterion
is exact at the higher types as well.

Condition 3 still holds. The h argument is not
needed on B. If the two X trees start at the
ternary f, reduce its repetitions. Its children
can only be l,r,b. In the bracket the middle
child must be l or r. With l the bracket uses
the first child, with r it returns r. To return
the first input, A needs l in both the first
and middle positions. These positions cover
every B visit. The third child is not used.
Other common heads have no children. The
inside and chain conditions follow from the
same tests on the decoded functions, raising
new b's only in the upper estimate.

## 7. Checks and limits

Run `python3 -B one_line.py` for the
[combinatorial checks](one_line.md#7-controls)
and `python3 -B linked_trees.py` for the
[example](linked_trees.py). The latter checks
340 typed rows on the 85 words of length at
most three, with 42 positive answers for the
given term. It tests all 60,480 combinations
of words of length at most two, inside rows
and reduced Z arguments, with 16,240 hits.
For 1,365 words through length five it checks
the 65 distinct first lists by the backward
calculation on just the two decisive block
patterns. This last test does not by itself
exclude different witnesses.

There are 168 further typed checks with function
arguments, both using the literal encodings and
exercising the nested calls via
`λf l r.f (x l r) (x l r) b` for a binary and
the corresponding expression for a unary.
The repeated tests have the same effect on a
projection or constant. All 52 successful pairs
of reduced X trees pass coverage, including 36
with common head f. The typed checks use long
normalization, the finite observer and a
separate head calculation.

The [single-line proof](one_line.md) requires
that the A visit words stay fixed when a kept
position is turned into a split. Condition 3
ensures this. At a B-only head with no A head
one may have to stop on some inside inputs but
continue on others. The preceding extraction
does not justify (2) for such a use. Also the
two before forms and the comparison (1) are
still real restrictions. The problem for
arbitrary order-five inputs at J remains open
in this work.
