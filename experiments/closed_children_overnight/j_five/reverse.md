# Exponential growth in the original simultaneous returns

**Ordinary proof for review at J.** For n ≥ 1 there are n+2
initial requests at order five for which the [single-source
rules](tokens.md#2-a-smaller-kind-of-move) have these exact costs.

| Peak over the whole derivation | Minimum |
|---|---|
| Local returns | **2ⁿ+2n−1** |
| All rows | **2ⁿ+2n** |

There are n+1 before requests and one inside. The inside request
alone forces **2ⁿ−1 local returns** at a single cut still containing
a before request. The larger minimum for the whole derivation
counts children even when they have only inside tests. Every
order-four parameter has a single callback taking two unary
variables. The number of parameters and the arity of an
order-three parameter grow. [An upper bound](factor.md)
for this class grows at most as a linear factor times the
same exponential.

This is a bound on distinct rows in a particular proof system.
We count after identifying identical rows, retaining all
inherited entries as in [the search](rows.md#4-the-search-for-a-witness).
We allow neither deletion of a row because it is easier
than another nor forgetting unequal entries after their
last use. The substitution attaining it is short. The result does not
bound the cost of deciding matching from below. It explains
why it matters whether a local return can create another
return on its way to the source. Compare the
[quadratic family with just one before request](incidence.md).

## 1. The requests

As in [the input reduction](rows.md#1-terms-and-levels) use
one atom o of order one, arrows of order
`max(1+domain order, range order)`, αβη equality, long forms
and simultaneous capture-free substitution. Put

```text
S = o → o                  C = S → S → o           Y = C → o
E = S^(2n) → o             X : Yⁿ → E → o          J = λg.g I
I = λx.x                   Z = K b                 K a = λx.a .
```

The orders of S,C,Y,E,X,J are 2,3,4,3,5,4. Here b is a
ground spare. Before ask for `g I` at `g : S → o`, and inside
ask for the ground pin p. The witness has no direct access to
g or p. The [J product](../../../research/fixed_target/child.md#many-tests-one-equation)
puts the inside request under `g (λp. ...)`, conjoins the
requests and removes the spare. This gives one pure equation
with a repeated unknown. Count rows for the stated list,
prior to packing or changing presentations. As in the input
reduction one may first collapse additional atoms and replace
extraneous symbols by functions constantly returning b.

Write the parameters of X as y₁,...,yₙ,e. Use names
A₁,B₁,...,Aₙ,Bₙ for the unary arguments of e. A list of
these names denotes composition, **outside first**. Write
Rᵢ for the list

```text
Bₙ Aₙ  Bₙ₋₁ Aₙ₋₁  ...  Bᵢ₊₁ Aᵢ₊₁
```

with Rₙ empty. Write P for `A₁ B₁ ... Aₙ Bₙ`. For the
higher parameters use three operations.

```text
D c = c I I
L c = c (λx.c Z (K x)) I
G c = g (λx.c (K x) Z)
```

| Request | Supply at yⱼ | Supply at e |
|---|---|---|
| q before | D | `g (λx.P x)` |
| aᵢ before, 1 ≤ i ≤ n | G at i, L at i+1 if present, D elsewhere | `Rᵢ (Aᵢ (Bᵢ b))` |
| s inside | L | `R₀ p` |

Recall [the two tests for L](incidence.md#1-the-family).
For an arbitrary inside c, with H = K p,

```text
L c hits    iff    c I I hits and c Z H hits.             (1)
```

Thus L can be improved inside to either of these tests.
This is a statement about all denotable callbacks, so it also
applies to selected written occurrences under binders.
A block means one written call to yⱼ with its two fresh
unary parameters u,v. Refer to j as its index.

Here is a solution. Nest one block of every index in increasing
order down to the first e. Use those u,v in their own pairs.

```text
λy₁ ... yₙ e.
  y₁ (λu₁ v₁. ... yₙ (λuₙ vₙ. e u₁ v₁ ... uₙ vₙ) ...)
```

Unary parameters at e stand for their η-expansions. On q all
are identities. On s expand (1). Any pair read as Z,H returns
p at B before reaching A. If no pair changes, the endpoint
is p. On aᵢ the outer G introduces g. In its argument the
pair i has H,Z with respect to the fresh pin. When i<n the
next L either passes both slots as identity or supplies Z,H
and gives p early. Otherwise Aᵢ gives p. Thus each G produces
the required result.

## 2. Why every solution has these blocks

We prove three properties before considering any proof rules.

**The paths are literal.** For each aᵢ substitute `λf.f p`
for g in the successful equation. This gives p. Now replace
each L by D using (1). Call the resulting inside test tᵢ.
Every yᵢ applies its callback to H,Z and the other indices
supply I,I. The order of e is still Rᵢ followed by Aᵢ,Bᵢ,
ending at b. No separate tᵢ requests need be included.

In a long solution the path from the root to the first e
has only blocks. Indeed consider the first other head.
The spare cannot work on q. If the head is a first slot u
of some block, on s choose Z,H for that block and I,I at
all others. This must pass by (1), yet gives b. For a second
slot v of index i use tᵢ, on which it gives b. Thus the
first other head must be e.

On q every argument at e must transmit its fresh input.
A composition of these unary functions must give back x.
Once a function supplies b or a rigid g head, none of the
others can recover x. On q all blocks pass identities
and any further e gives a g head. Hence each unary argument
at the first e is a single path to its own binder. It can
go through more blocks and applications of unary slots,
and contains no further e. In particular the whole body is
now described. Each of the 2n paths gives a word of slot
occurrences, with the identity of every binder retained.
When all blocks pass assigned identities or constants one
can read these words literally.

**The required occurrences are shared across two paths.**
For each i the first slot of index i read by tᵢ must exist,
and must be a u. Otherwise the result is b. In R₀, by
contrast, whenever a given block is read, the first slot
of **that block** must be v. Indeed in (1) on s select
Z,H at just that block and I,I at all others. This works
also for a block inside a unary argument at e.

Consequently **Rᵢ contains no occurrence of a slot of
index i**. A first one there would be first in both orders.
Likewise the first occurrence on tᵢ cannot be in Bᵢ since
Bᵢ immediately follows Rᵢ on s. It is a u in Aᵢ. Its own
v must occur in Bᵢ, since no earlier letter of Aᵢ has
index i. This binder must therefore be on the common
prefix before e. In particular we have a prefix block
of every index. Also, slots from strictly smaller indices
cannot occur in pair i, by the same R argument.

**There is exactly one prefix block at each index.** If
two prefix blocks have index i, on aᵢ they introduce two g
heads. All intervening prefix blocks call their callback at
the root, irrespective of the chosen slots. There is no
slot use between the two G applications. The second g head
therefore prevents the first from returning `g I`.
This proves uniqueness. The two occurrences identified above
belong to that unique prefix block.

## 3. Why the order is forced

Suppose index i+1 precedes i in the prefix. Use aᵢ. At its
prefix L the callback c starts with a g head after passing
the other intervening D blocks. This holds for **any** two
arguments, since G occurs before using any slot. So in

```text
c (λx.c Z (K x)) I
```

the first slot of block i+1 is a function always returning
a g head. The second is I. Inside the outer result g, the
first slot is therefore a constant miss. Block i uses H,Z
relative to the required inside pin.

Look at the argument of this outer g. On its inside test,
replace all additional blocks in the paths at e by D.
Nested G bodies are misses there, and for L use (1).
This only improves the test. All pairs of index greater
than i must still be traversed in descending order before
Aᵢ. None of them contains a slot of i. The path Aᵢ₊₁
contains the first slot of the prefix block i+1, giving
a miss. No earlier slot can supply a hit. Thus even the
improved test fails. This contradiction forces i before
i+1 for every i. The prefix is exactly the one displayed
in section 1.

This step uses the actual before tests. Replacing G by
a pin test throughout would lose the distinction between
the outer g and the additional g returned by the restart.

## 4. Every choice leaves a distinct row

Use [the exact single-source moves](tokens.md). Each
request has only one possible global source, yᵢ on aᵢ
and e on q,s. The erased tuples remain different. On aᵢ
the ith parameter becomes constantly b. On every other
tuple it accepts a constant p callback inside. The q and
s erasures differ at e, as seen by setting all arguments
constantly p. Distinguish the original source rows from
**local returns**, which have all globals erased and
exactly one local hit.

Follow the prefix blocks to e. A dark block has to preserve
the old source by a continuation on its only argument.
A local return therefore survives to e. A fresh test
erases the old source and marks one new slot with H.

Consider first the descendants of s. At the start of
block i, each such row we follow either still has e as
source or has one hit in a slot of an earlier block. At
this L, **both** of the following are compulsory.

1. The continuation must give I,I. It has only I or Z at
   each slot. To see that a Z fails, improve every block
   below it to D in the inside calculation. Any older
   local hit is at a strictly smaller index. Before
   finishing pair i in R₀ such a slot is never read.
   But both slots of this block are read by then. Thus
   the Z gives b before any possible hit.
2. A fresh test must give Z,H. In the implication required
   of a move, try the denotable callback `λu v.u p`.
   It passes the continuation and every possible single-hit
   test except Z,H, while L fails on it.

Both facts apply to an earlier local return just as they
do to the original row. For every subset S of {1,...,n}
take the fresh test exactly at its members. At e the
resulting assignment is

| Index j | Pair at j |
|---|---|
| outside S | I,I |
| in S but not its greatest member | Z,Z |
| greatest member of nonempty S | Z,H |

These assignments retain **the entire subset** after any
number of erasures. In particular duplicate removal cannot
identify different choices. The empty subset still has its
original source. This proves the 2ⁿ rows from s, of which
2ⁿ−1 are local.

On aᵢ the original request reaches its G through D calls.
A move there must send a fresh test. Otherwise the callback
`λu v.g I` would pass the empty set or any continuation,
but G on that callback gives a second g and fails. Follow
one such local return. If i<n, at i+1 the same two
compulsory tests apply. Indeed the e of aᵢ also reads
all pairs of index greater than i in descending order
before it can read any slot of i. All later blocks are
dark and can be improved to D inside, including erased
copies of G. This gives at least two local rows, still
distinguished by I,I versus a first Z at i+1. For i=n
there is at least one local row.

The original q also reaches e. Thus at e there are at least

```text
local    (2ⁿ−1) + 2(n−1) + 1       = 2ⁿ+2n−2
all      local + 2                 = 2ⁿ+2n .
```

## 5. The last increase

Look at the child Bₙ of e, including its fresh ground
binder. The e on s and on every aᵢ with i<n puts Bₙ
first. Any sufficient move on these rows must test it.
Otherwise change that argument to constant b, preserving
all other tested arguments. The implication fails.
Likewise on q the composition must transmit the input,
so Bₙ must be tested.

For q and the empty subset on s a continuation here is
impossible. On these rows no older slot contains a hit.
The child contains no further e, and a continuation
would supply just b to the ground binder. There is no
source. A fresh return from each is mandatory. For each
of the already local rows just counted on s and on the
first n−1 requests aᵢ, any test is still local. On these
rows even another erasure keeps the subset visible in
the first slots, or keeps the distinction at i+1 for aᵢ.
The child therefore has at least

```text
1 + 2ⁿ + 2(n−1) = 2ⁿ+2n−1
```

local returns. This last count is for the original rules
continued into the inside-only child. If such children
are solved by a different algorithm, the lower bound at
e in section 4 is unaffected.

## 6. No more are needed

Use the solution in section 1 and the following moves.

* At D continue with I,I.
* At G use just the fresh test H,Z. For any before callback
  passing that test, the body beneath g must return its
  bound variable. In the inside shift that is the only
  available source of p. This proves sufficiency. On
  erasure the actual callback still passes. Its next L
  if present gives the two readings in section 1.
* At every L use exactly the continuation I,I and the
  fresh test Z,H. All these rows are inside. Equation (1)
  proves sufficiency. The fresh test works even with the
  old source erased. The new second slot gives the hit
  before the first, in a pair preceding the erased source.

This realizes just the rows counted at e. At G the
original source has stopped. On aᵢ one local row has H
on its first slot at i and identities at larger indices.
If i<n the other row has H on the second slot at i+1
and identities at larger indices.

For q and the original s ask each argument in their list
to pass a fresh test on p. In the first case this forces
identity before, and in the second case it ensures that
the composition passes p. All actual arguments pass with
their old source erased. On any local row, in the order
of its e, take the first argument with a constant hit.
It exists by the above descriptions, and all earlier
arguments are identity. Ask the earlier ones to pass a
fresh test on p and this one to continue on b. The
former transmit p or hit already. The latter hits already.
These implications hold for arbitrary denotable unary
arguments. The old mark is not used by the earlier ones.

Each e child receives at most one row per parent. At
Bₙ the aₙ return stops earlier at Aₙ. At every other
child the subset {n} of s stops already at Bₙ. Thus no
child exceeds 2ⁿ+2n−1 rows. Only a single unary application
to its ground input remains in each child, so there is no
further increase. This proves both upper bounds.

For n=2 the four descendants of s at e have pairs

```text
I I | I I      Z H | I I      I I | Z H      Z Z | Z H .
```

The last two have the same mark. Their different earlier
misses keep them apart in the original rules. Including
the other sources gives eight rows at e, six local.
At B₂ there are seven local returns.

## 7. A stronger rule changes the cost

A rule that drops a row implied by a harder one can discard
almost all of the s rows in this example. For each greatest
member j, keep the subset {1,...,j}. The other rows with that
greatest member differ only by replacing some earlier Z,Z
by I,I. The kept row is below them pointwise. By monotonicity
it suffices. The original row without a mark stays. Thus at
prefix length d one can use **d+1** representatives for the
s part. In passing to d+1 keep every existing continuation
and just the fresh test from the hardest row with last mark
at d, or the original when d=0. All the other fresh tests
follow by the same comparison. This suffices for constructing
the given witness in an augmented search. [The upper bound
note](factor.md) explains a more general compression.

From the repository root run

```sh
python3 -B experiments/closed_children_overnight/j_five/reverse.py
```

[The checks](reverse.py) use Python 3.9.6 with no packages.
They compare normalization and a separate evaluator on 835
rows of 189 typed terms, including all permutations of up
to four blocks, duplications, private slots in a port, wrongly routed slots and
additional references. For the displayed solution with
permuted blocks the failures are exactly the aᵢ for which
i+1 precedes i. Thirteen products are checked by normalization.
At n=1 through 10 the program builds the simultaneous lists,
checks each terminal path and the distinct subset records,
and also tests the domination just described. At n=10 the
peaks are 1,043 local and 1,044 total rows from 12 requests.

The minimum for arbitrary terms is an ordinary proof awaiting
review. These checks do not constitute a Lean verification
or a general decision procedure.
