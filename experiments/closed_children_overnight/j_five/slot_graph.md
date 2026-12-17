# A finite test for several slots and several links

**Draft theorem at J for [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9).**
One order-four parameter can introduce several binary
functions and require several earlier choices at once.
Its action on an inside input can be an arbitrary supplied
term subject to **one finite comparison** with a particular
before input. No list of stopping tests or order of reads
has to be supplied. [The comparison](#2-a-single-comparison)
gives all the needed tests by marking a single leaf.

For the class in section 1 this gives a decision and a
computable sufficient bound on simultaneous local returns.
When no direct separator works on every inside input, we
also compute the least length of the main chain. In
[the example](#8-two-links-at-the-same-step) a single
call forces two different links. The earlier choices really
must be made separately. Even changing the whole witness
cannot reduce three main calls to two.

The proof extends [the graph of terminal and link demands](mask_graph.md).
It uses [inside synthesis](cuts.md#1-a-fixed-finite-family-of-global-tests)
from the project's projection decision based on Padovani's
cellularization and the [one-erasure result](common.md).
This is ordinary mathematics for review, with
[small computations](slot_graph.py). No Lean verification,
independent review or unrestricted bound is claimed.

## 1. Setting

As in [the earlier graph](mask_graph.md#1-inputs) use
αβη equality, long forms, simultaneous capture-free
substitution and one atom o of order one. Arrow order
is `max(1 + domain order, range order)`. At the order-four
target `J = λg.g (λv.v)` use two before requests A,B for
`g I` and a nonempty set T of inside requests t for p.
The order-five unknown can use only its leading parameters
and a spare b, with unrestricted copying. See
[the preparation](rows.md#1-terms-and-levels) for the
extra names and atoms of open solutions. One may include
b as an argument to obtain a closed pure witness.

Take any number of the final parameters F of the earlier
graph. Each takes first-order arguments of ground arities
including zero. Its body on A,B is `g (λv.W)` for any
tree W on the arguments, b and v. On t it is any tree
on the arguments, b and p. Assume there is at least one
such F and at least one of the following parameters Y.
Write

```text
S = o → o           P = o → o → o
C = P^a → S^h → o
Y : C → D₁ → … → Dₖ → o         Dᵢ = o^{n_i} → o .
```

Powers list arguments. The counts and arities may vary
with Y. Allow zero links. Assume some Y has at least
one slot for exact order five. Write c for the argument of type
C and d for the tuple of **links** of types Dᵢ. A block
means an application of Y with the variables x₁,…,xₐ
and u₁,…,uₕ of the long body of c. They are its **slots**,
of types P and S respectively. The head parameters have
order at most four. Write L,R for the binary projections,
I for identity, D for constant b and H for constant p,
at the required arities.

Impose these forms on the two before supplies.

```text
A    Y(c,d) = c L … L (λz.W₁) … (λz.Wₕ)
B    Y(c,d) = c (λl r.V₁) … (λl r.Vₐ) D … D .
```

Each W is any tree of link applications on b,z. Each
V is any such tree on b,r. These are trees of first-order
queries. Each V must be able to return r for some tuple
of link projections and misses. These tuples need not
work simultaneously. No g occurs here. In particular
A may require several links in a particular order to
pass one unary. B can demand different links at different
binary slots.

On t take **any** supply for Y over b,p passing the
following comparison. This includes cases using p in
the supplied Y. All earlier mask calls are included.

## 2. A single comparison

Let Y⁺ be the supply at A with **its own** occurrences
of b replaced by p. Do not replace b in the arguments
subsequently given to this term. Write δ⁺(d) for the
slot tuple supplied to c there. Require

```text
Yₜ(c,d) hits    implies    Y⁺(c,d) = c(δ⁺(d)) hits.           (1)
```

Test all denotable inside arguments. These are finite
tables by the [order-five search](rows.md#2-computing-the-finite-data).
For c one can simply enumerate trees on the slots
ending in b or p without repeating a slot along a path.
A constant stops at its first use and a projection makes
later uses redundant. For a link use the projections,
D and H. The input test concerns only supplied data.

**Interpretation.** Condition (1) at all the Y's is also
equivalent to the absence, for this t, of a global query
giving the first hole on A⁰ and the second hole or p
on t. A⁰ erases g to constant b. A global query uses
the original parameters, b and the indicated ground
holes but no local slots.

For one direction interpret the atom as bits 0 < 1,
with b = 0 and p = 1. Use the denotable inside values at
each type. Relate two bits unless both are 1. At arrows
require related results on all related denotable arguments.
All terms in related assignments preserve this relation
by induction on terms. Denotability is preserved by
substitution. The F's are constant b on A⁰. For Y on
related arguments compare A with Y⁺. Its internal b,p
are related and all other operations are the same.
Then use (1) on the second side. Thus disjointness holds
at all globals. Giving the two holes respectively
1,0 on A⁰ and 0,1 on t excludes the indicated query.

Conversely suppose a denotable tuple violates (1).
Choose representatives over b,p. Replace **in the tuple**
every b by the first hole, every p by the second.
Apply the global to these arguments. On A⁰ the result
is b or a hole. Substituting p for the internal b,
b for the first hole and p for the second gives the
failed Y⁺ test. So A⁰ selected the first hole. On t
putting b and p in the holes gives the original hit.
This is the excluded query.

### What can be removed from a successful probe

In a successful inside application follow c on δ⁺(d).
Record the first occurrences of the slots which project,
up to but excluding a constant if one is met. For any
prefix π of this list write Bπ(p) for the callback that
follows exactly these slots to p, with b off the path.
Binary directions are left and unary directions transmit.

For each unary in π, evaluate its W in Y⁺. It must give z,
so each link read there projects. Keep these projections
in a tuple dπ, putting D in every other link. Then

```text
Yₜ(Bπ(p),dπ) hits.                                           (2)
```

Indeed enlarge c to the path with p on **all** other
branches too. This dominates c on every tuple of slots,
by examination up to the first departure or constant,
discarding repeated tests. Also raise each unused link
to H. The application still hits. Change just the p
at the path endpoint to b. On δ⁺ of the enlarged links
the path still transmits to that endpoint. The unchanged
link projections suffice for each W, so this time (1)
forces a miss. Give every source p a distinct name in
the successful calculation. The open ground result can
only be b or one of the names. It must have been that
endpoint. Therefore all other p's of the callback and
the links can be changed to b at once. This proves (2)
even with copying, arbitrary side branches and p's in
the supply itself.

This is why the comparison uses Y⁺. The earlier links may
be needed only on part of a path. At a projected slot
the observed choices in the W suffice, regardless of
which other applications the supplied functional made.

## 3. Separating before inputs and filtering inside inputs

Require a common expression P₀ for the inside inputs as
in [the earlier graph](mask_graph.md#1-inputs). For any
V ⊆ T say V is **free** if a global binary query selects
L on A⁰ and every t in V, and R on B⁰. Here B⁰ likewise
erases g. Check by the [projection decision](cuts.md#1-a-fixed-finite-family-of-global-tests).
A positive left test at t could in general allow a
constant p, but section 2 rules it out when A⁰ gives L.

If T is free, solve A with all inside tests, and B
alone, by the [one-erasure bound](common.md). Combine
their answers by this selector. On restoring g the
selected open holes on A,B remain selected. Erasure
could not have turned any other head into a hole.
Both subproblems are necessary, so this decides the
case. Below assume T not free.

**Forced chain.** For every binary slot x of each Y
there is an input t on which any successful application
has a passing c test with D at x. Otherwise on every t
we could find a success without such a test. In it c
with its slots free must start with x. Giving H to all
other slots would work at a different first head or p,
and b is impossible. The first slot in (1) then projects
left, so by (2) the probe testing x alone to p, with
all links D, hits on every t. Choose fixed projections
or misses making this x give R on B, possible by section 1.
Use as callback this x on two holes. On A it gives L,
on B it gives R, and the probe hit persists on every t
since the links increased. Hence T would be free.

Follow a successful term. The miss just obtained at each
x persists through all later main calls by (1), which
always gives another passing assignment to the main
callback. Each u is D on B. Thus no old local or spare
can be the head. This forces a chain of calls down the c
positions ending at F, without restricting any link or
terminal argument.

**A filter for B.** For a set I of visiting inside inputs,
a filter on a ground hole transmits on B⁰ and transmits
or gives p on I. Require a hit on a specified subset
even with the hole set to b. Use inside synthesis to
test these finite promises. On a fixed I choose the
largest subset that can be discharged in this way.
Composition combines any two such sets. Outside it
in I the chosen filter must transmit.

For the remaining V in I there is a common-head rule.
Take an expression that projects on B⁰ and is not a
constant miss on any member of I. First specialize the
globals, leaving older slots and its ground holes free.
On B⁰ and all t in V it has the **same first head**.
To prove this put different fresh names at the holes
and at all older slots as constants. The results are
non-b, since a b head would already have missed. Map
the B⁰ name to a fresh hole and all other names to P₀.
An inside result already equal to p remains p. This
gives a filter discharging every input whose first head
was different, proving the rule.

**A and B together.** If V is not free and a first-order
expression projects on A⁰,B⁰ and all t in V, its first
head with older slots free is common on all these
inputs. Use distinct names again. All t must choose the
A⁰ name, by disjointness on arguments made constant at
these holes. If B⁰ chose a different name, identify just
that name with the right hole and all others with the
left. This would witness freeness. In particular, if the
A⁰ and B⁰ projections differ, the first head must be
an older x, selecting R on B⁰. A u would miss there.
The same follows for equal projections if an older
variable is read on A⁰.

## 4. Finite terminal data

Use the [terminal paths and words](mask_graph.md#2-turn-the-terminal-tests-into-words)
with the following addition for B-only arguments. Here
is the full rule.

Guess F, a path to v on A and one on B, giving consistent
partial choices α and β of argument directions. At a
position used on B alone guess an input set I and a
filter as in section 3. Guess which members of I it will
discharge. Promise only transmission or a hit on the
others. Also choose literal or stop. Read the tree of t.

* Where α is defined write the position and follow α.
* At B alone require t in I. End successfully without
  writing the position when discharged. Otherwise follow
  β without writing it in the literal case. In the stop
  case write the position and end successfully.
* At positions used on neither side end successfully
  without writing the position. A p leaf succeeds.
  A b leaf discards this guess.

Write wₜ for the word. The available positions are
those of α and the B-only stops. For a subset S of
positions write T(S) for the inputs whose words contain
one of its letters. Choose Q among the available
positions with β defined, including all stops and
all positions where α and β differ. Its members need
a terminal selector. An available position with β
defined outside Q will carry no tests in the graph.

The inside choices matter only when the inside tree
visits them, and P₀ is used for an early successful
end. In particular a filter need not be safe on an
input not visiting its position. This formulation
allows finite guesses of I before the truncations
that may shorten the words elsewhere.

## 5. Graph on the remaining choices

Use the graph of [the earlier proof](mask_graph.md#3-the-finite-graph)
with the following edges instead. Terminal demands
are the j in Q whose T({j}) is not free. Link demands
are sets S of positions with T(S) not free. Begin
with just the terminal demands. Keep identical pending
sets once.

Process a proposed chain from the innermost block
outwards. For an edge choose Y and do the following.

1. For each available position j choose a list Lⱼ of
   distinct slots of Y. The list may be empty and must
   be empty on β positions outside Q. For each u
   listed anywhere, prescribe a path to z in Wᵤ.
   Use consistent link directions on all these paths.
   Call this partial assignment a.
2. Concatenate the Lⱼ along each wₜ and keep first
   occurrences of slots. For **every prefix** π of
   this list require the hit (2). Use a on just the
   links in the prescribed W paths for unaries of π,
   and D on all other links.
3. Pay one or more remaining demands. Assign each
   payment to a binary slot x. For terminal j the
   slot must be **first** in Lⱼ. For a set S it must
   **occur** in Lⱼ for every j in S. For every paying
   x prescribe a path to r in Vₓ. Their link directions
   must be consistent with each other. Call this
   partial assignment b′.
4. Remove the paid demands. For every link i where a
   and b′ are both defined and different form

```text
Sᵢ = { j | some u in Lⱼ has i on its prescribed path } .
```

   If T(Sᵢ) is not free, add the set Sᵢ. A demand
   removed in step 4 can be added again. Link
   assignments with a single required direction
   use literal projections.

Accept when nothing remains. With m available
positions there are at most `2^(m + 2^m)` states.
The number of links per block need not be one.
New sets can be added in a batch. All the choices
and checks are finite. Minimize the accepting
distance over the terminal data.

## 6. Why a solution gives a path

At the first F the fresh v in each before row has
to go through actual projections in the visited
arguments. No earlier expression can capture it.
Erasing g in those arguments and all links preserves
these projections. Thus we get α,β.

Inside, **replace each main call by Y⁺**, keeping
its links and callback. This is a comparison for
the proof, not a symbol in the witness. Each
replacement preserves a hit by (1) and monotonicity
in denotable inside arguments. On the resulting
assignments all binary slots project L. Every unary
uses its W with internal b replaced by p.

As in [the first-reads argument](mask_graph.md#4-the-first-readings-in-an-arbitrary-solution),
each assigned column respects disjointness between
A⁰ and a t. This follows successively by the
corresponding W formulas. Each visited α position
therefore projects in the indicated direction on t.
Take the list of older variables read directly by
its argument with the holes free. The order of first
reads is the same on A⁰ and every such t. For a
variable read on just one side set it to constant 1
there and D on the other, using 1 at the holes of
the other side and 0 on the first. For a reversal
put constant 1 at the earlier of the two variables
on each side and D at the later, with holes 0.
Both experiments would contradict disjointness.

Expand this list whenever a u is read. Its W must
reach z on A⁰. On t it must reach z too. Along
the path on A⁰ every link projects. A projecting
link on A⁰ can only give the same projection or
miss on t. A miss in W would lose the transmitted
argument. Thus the path is identical and all the
link projections agree. Insert their direct reads
in order immediately at the u, expanding in turn
at older unaries. This goes towards strictly older
blocks. It gives the same order of first reads
on both sides. Deleting repeats of the same name
before expanding is harmless because its first
occurrence already inserts its whole list.

At positions used only on B take as I the inputs
actually visiting the position. Use the maximal
filter of section 3. On the remaining inputs take
the common head with B⁰. If it is a hole, use the
literal. Otherwise use stop and count only the
first x, which must select R on B⁰. With no
remaining inputs use literal. At positions used on
neither input simply truncate. This gives exactly
the words needed in section 4. The truncations
cannot require any additional visits. Activate in Q
also every shared position with an older read on A⁰.
At every non-free activated α position the common
head with A⁰ and B⁰ is an older x selecting R on B⁰.
At a non-free stop this was obtained from the filter.
Use the corresponding block as payer.

For each block take as Lⱼ just its own slots in first-read
order at j in the expanded calculation. At a shortened
stop use only the one first head as stated. The choices
of paths in W follow A⁰, and those in V for paying slots
follow B⁰. They are consistent because the links have
one fixed assignment on each of these rows.

**Checking all prefixes.** Use the original supplied
Yₜ at this block. Replace all earlier and later main
calls by their upper forms as above. In particular
any later calls still in c are now upper forms even
when the slots of the current block vary. The whole
calculation still hits. All preceding main calls now
give just the indicated assignments to earlier slots.
So (1) and (2) apply to this very c with the actual
links d. The prefix obtained from the words and Lⱼ
is a prefix of the projecting reads of c on δ⁺(d).
Indeed the later upper forms apply their callback
once. At a later u, on the route to its z, the
queries of links insert their actual lists precisely
there. At a later x the left arm is taken directly.
This is substitution of first-order trees. At a
literal omitted position the open result was the
hole itself. A cutoff discards only a suffix.
Every counted slot transmits, including the x read
at a stop. The links dπ in (2) are therefore exactly
the prescribed ones. This proves step 2.

Finally, when step 4 produces a non-free set, its
link has different projections on A⁰ and B⁰,
and the prescribed A⁰ projection on every input
in T(Sᵢ). The common head must be a strictly older
x selecting R on B⁰. It occurs in the inserted list
at **every** position of Sᵢ. Assign the payment to
that block. Equal pending sets need only one such
payment. Proceeding from the inside out, skip any
block assigned no payment. All prerequisites of a
retained block can be paid by blocks still to come.
This gives an accepting path no longer than the
original chain.

## 7. Why a path gives a solution

Print one block per edge with the first edge
innermost. Use the selected x of a paying block
as selector at the positions and links it pays.
Use global selectors at free sets. For link i
select between its a and b′ holes by the appointed
selector when both directions are needed and differ.
If there is one direction use its projection, if
none use D. Every reference is in scope because
new link demands can only be paid by outer blocks.
A merged demand uses one selector for all its
owners, with each owner's own hole numbers.

Before, induction from the outer blocks inwards
shows that all paying x's give R on B⁰, all
listed unaries transmit on A⁰, and every x gives
L on A⁰. It uses just the prescribed V and W paths.
This proves the required projections also before
erasure.

At each available terminal position begin with
the α hole or P₀ at a stop. Wrap the lists of
tests around it. Place the **outer blocks' tests
first** in reading order, keeping each Lⱼ in its
given order. Test u by application and x by
`v ↦ x v b`. At an activated position use its
appointed selector first, placing this expression
on the left and the β hole on the right. When the
selector is an x, remove its own first test from
the relevant list. This puts that x first in the
whole position without changing its place relative
to any other test of *its own block*. Outside Q
on a shared position the lists are empty and the
holes agree. Implement B-only literals as prescribed.
Put the chosen filter around the result at every
B-only argument. Use P₀ alone at positions used
on neither side. Abstract the formal holes in
each argument. The required before observations
now follow.

**Inside invariant.** At t first consider just the
terminal call. Its demand on the blocks is bounded
below by the word of the listed tests in wₜ with
endpoint p, using the order just printed and the
moved selector at each activated position. A free
selector passes on the indicated inputs. A filter
can supply an earlier hit. On the required branch
of an x selector its right argument can be lowered
to b. This proves the lower bound for its value
on inside assignments. For the induction we only
need x in {L,D,H} and u in {I,D,H}.

After eliminating a block the new lower bound is
the same word with **all** tests of this block
deleted. To prove it assume the shorter word hits
on fixed older slots. Stop it at its first older H
or at the endpoint. Every earlier older test has
transmitted. In the longer word collect the current
slots before this stop, keeping only first reads.
They give a prefix π of the list in step 2.

Every required link projection of dπ is available.
If a global selector was used this follows from
membership in T(Sᵢ). If it was a paying slot x,
that x was explicitly tested at this same position
before the u which needs the link. It belongs to
a strictly outer block. Putting a root selector
first cannot move this u in front of it, since
only binary slots move. The x test therefore
transmitted. A literal projection is immediate.

The actual links thus dominate dπ. The actual
c dominates Bπ(p) inside. To see this it suffices
to check the tests of the path callback that pass
its proper prefixes and then give H at the next
slot, and the test passing the whole path. Put
D elsewhere. By the longer word's lower bound
they all hit, since the older prefix transmits
and the indicated stop or endpoint hits. These
tests use only the stated slot values. Any positive
test of Bπ(p) extends one of them, so monotonicity
also covers unused arguments set to R. Now (2)
as checked on the edge proves the hit after the
block application. This is a lower-bound argument.
It does not assert that a supplied Y literally
deletes letters on arbitrary callbacks.

Induction eliminates every block and proves the
inside hits. The two constructions give the
claimed minimum when T is not free. As in
[the preceding graph](mask_graph.md#6-making-a-witness-from-a-path),
print and normalize a witness on any positive case,
including the separate decision at a free T.
If its ground-head height is h and B ≥ 1 bounds
tests per input move across all children, use
`(2 + |T|) B^h` as a computable sufficient return
bound. On a negative instance use zero.

## 8. Two links at the same step

Here are six rows with a choice at Y needing two
distinct earlier calls. Number the inside inputs
0,1,2,3. Take two [Z parameters](mask_graph.md#1-inputs)
with masks {1,2} and {0,3}, called Zₐ,Zᵦ. Take just
one other continuing parameter

```text
Y : (P → S → S → o) → P → P → o .
```

Write K and K₂ for unary and binary constants
and `a_d z = d z b`. The supplies are

| Row | Y c d e |
|---|---|
| A | `c L a_d a_e` |
| B | `c (λl r.d b (e b r)) D D` |
| 0 | `c D (K (d (c L I D) b)) D` |
| 1 | `c D D (K (e (c L D I) b))` |
| 2,3 | `c (K₂ (c L a_d a_e)) D D` |

All pass (1). For example at 0 a hit with c
starting at its first unary requires either
d constantly p or d left and `c L I D` hitting.
In the latter case the second unary can be raised
from D. In the former the first upper unary
already hits. A constant c is immediate, and
the other first slots miss. At 1 interchange
the unaries. At 2,3 a hit requires the inner
call by inspection of the outer one. Replacing
the last b in row 0's application of d by p
also works. It can now succeed with d = R,
which gives H for the first upper unary. The
comparison using b in Y⁺ would be false.

Use one final F as in [the distance example](distance.md#1-parameter-family)
with four unary arguments. A passes through
all four and X left under g. B takes X right.
The words are

```text
t = 0     1 0           t = 1     2 0
t = 2     0 3 1         t = 3     0 4 2 .
```

F on L and four identities gives P₀. Position
0 alone needs a terminal choice. An inside set
is free exactly when it misses one of
`{0,1}, {1,2}, {0,3}`. If it misses one, apply
the corresponding head to a callback taking
the x slot on the two holes, using R at both
links of Y. Conversely with B⁰ and a set meeting
all three use the [total agreement relation](mask_graph.md#4-the-first-readings-in-an-arbitrary-solution).
Each outer callback has D on x somewhere and
D on each unary at B⁰. The final parameter is
constant b on B⁰. No separator can work there.

The acceptable slot lists for Y follow by substituting
the path callbacks of (2). Write X,U,V for its slots.

```text
0     prefixes of U X
1     prefixes of V X
2,3   prefixes of X U V or X V U .
```

Neither Z can supply the initial choice because
one of 2,3 reads 0 first and requires its Z unary
before that choice. So the first graph edge uses Y
with X first at 0. It must put U at 1 and V at 2.
Position 1 cannot have V and 2 cannot have U.
Both links must be R on B⁰. Each now needs L on
A⁰ and on a set meeting all three masks. For the
first link this includes inputs 0,2. For the second
it includes 1,3.

One further block cannot finish. Zₐ cannot pay
the second demand. Its x would be needed at 2,
first on input 1, but its unary cannot be put
there since input 3 also sees 2. Zᵦ likewise cannot
pay the first. A Y paying both has to include X
at 1 and 2. By the first two words it again needs
U at 1 and V at 2, giving non-free demands again.
Three calls suffice. In long notation up to η use

```text
Zₐ (λxₐ uₐ.
  Zᵦ (λxᵦ uᵦ.
    Y (λx u v.F x u v uₐ uᵦ) xₐ xᵦ)) .
```

The example needs three calls for arbitrary witnesses,
both with b and with the indicated p in row 0.
There is no assumption that other terms use separate
links or this particular nesting.

## 9. Checks and limit

Run `python3 -B slot_graph.py` in this directory.
The [program](slot_graph.py) generates all 150
reduced callback trees for the three slots and
checks 12,000 tuples over five supplies including
a deliberately wrong right projection. On the
four passing supplies it checks 2,016 instances
of (2). The variant using p gives 96 failures
of the comparison with b. The wrong projection
gives 210 failures even with the upper comparison.
For the example there are 1,300 allowed placements
before requiring a payment. The distinct sets of
pending demands reached for the first time after
one, two and three calls number 16, 56 and 81.
The empty set first appears at three. Another
372 typed rows check the displayed answer and
changes to its links or terminal arguments with
long normalization, finite observation and
separate head reduction.

The checks use the stated global separators for
the example. They do not implement the general
projection test. The proof requires the displayed
form on A,B and the comparison with A on each t.
In particular a t can select an arm opposite to A
in a general problem. A direct inside call with
x at R against x at L on A already violates (1).
Nor does the argument handle an arbitrary earlier
use of c in the arguments to c on A or B.
