# When a return can only stop the original path

**Ordinary theorem for review at J.** The
[direct calls and restarts](cache.md#4-direct-calls-and-restarts)
admit a computable sufficient bound on simultaneous local returns
with **any number of requests for the same restart index**.
The other higher globals can still include all those passing
the [earlier selector test](cache.md#1-the-finite-test).
Section 3 gives a more general finite criterion.

Here is the extra argument. At a return from a before request,
a local might be missed, might answer immediately, or might
send the calculation down another branch. In the absence of
that last possibility the return only follows a prefix of the
original path. In particular it cannot first use a variable
that was missed on the successful before request. This lets
us remove some apparent demands on a saved selector. Two
levels and an origin for each return are both important.

We use [the finite preparation](rows.md), [sparse moves](sparse.md),
[the inside test](cuts.md), [unary reduction](colours.md)
and [the calculation with boundedly many retained blocks](promote.md).
The last two results use the [interval proof](common.md).
This is a mathematical argument on a draft branch. There is
no Lean or independent verification here.

## 1. A prefix lemma

Use one atom o of order one, arrow order the maximum of
one plus domain order and range order, αβη equality and
simultaneous substitution avoiding capture. Write
`I = λx.x`, `S = o → o`, `g : S → o` and `J = λg.g I`.
J has order four. The leading parameters of an unknown of
order at most five are called globals. Its ground body
can use them, the spare b and its bound locals. It cannot
use g or p directly. A local here has type `oˢ → o`, including
s = 0. We use the [open and pure conventions](rows.md#1-terms-and-levels).

A before request a has a tuple of globals over b,g and asks
for `g I`. Write dₐ for the tuple obtained by erasing g to
`λu.b`. Before entries on the locals are projections or
misses (constant b). An inside row at dₐ asks for the pin p.
Its locals can also hit (constant p). Say these two lists
of local assignments **agree on projections** when no
coordinate has two different projections. Either list can
have a miss where the other projects. We do not compare two
different before requests in this definition.

**Lemma.** Let M work on both rows and suppose they agree on
projections. In the inside assignment set **any or all** of
the entries missed before to misses. M still returns p.

**Proof.** First supply the before globals, leaving all locals
free, and take the long normal form. Above the first g the
result is a tree whose nodes are local applications. Leaves
are b, g applications or ground locals. A nullary local is
queried exactly as a head. Erasing g replaces each whole g
application by b. This is the tree at dₐ. In particular erasing
does not expose the body under g as another route to p.

The before assignment takes projections until a g, since
a miss would fail. The inside assignment must follow these
same branches up to an earlier constant hit. A constant
miss would have failed, and continuing to the erased g
would have given b. At the answering hit itself the before
value must also have projected. Thus no entry missed before
was needed. Substituting these constants and projections in
the normal form is legitimate even if a local has many
written uses or a callback was copied. This proves the lemma.

The same proof works with abbreviations for fixed terms over
the globals and old variables. Expand them before normalizing.
In particular, an operation that uses a saved selector need
not be treated as an independent assignment. The hypotheses
must concern the actual free variables of this expansion.

**Boundary.** Let `L,R` be binary left and right, D the binary
miss and H the unary hit. Take

```text
M = u (g I) (f (h b) b).
```

On `(u,f,h) = (L,D,I)` the answer is `g I`. On `(R,L,H)`
inside it is p, and removing the projection of f loses
the hit. Here the two projections at u disagree. These
entries even arise at a single return. Give a global the
dark supply

```text
y c = c L D (λz.c R L (λw.z)).
```

With `c = λu f h.u (g h) (f (h b) b)`, the inner call
transmits z and the whole result is `g I`. The tests
`(L,D,I)` before and `(R,L,H)` inside suffice. The latter
forces the argument `λz.c R L (λw.z)` to transmit z,
since c has no p. Replacing L by D at f in the second
test fails on this c. This callback has order three, y
order four and abstracting y in a ground answer gives
order five. In fact every sufficient sparse move met by this c
requires the displayed before test and the untrimmed
inside test. The continuing before choices with no
constant hits must use L at u and I at h. To exclude
any projecting f there use instead

```text
c₁ = λu f h.u (g (λx.f x x)) (f (h b) b).
```

It passes every shifted test of c and all these projecting
before choices but fails at y. It also rules out a
move with only shifted tests. For the forced inside test take

```text
c₂ = λu f h.u (g h) (f b b).
```

It passes the before choice and all shifted positives
of c except `(R,L,H)`. The inner call always returns b,
so y gives `g (λz.b)`. Thus the disagreement cannot
be removed just by picking a different sparse move for
this application. A different solution might avoid it.


## 2. Applying the lemma at a repeated call

Here are the data used from [the saved selector argument](cache.md).
Start with q before and r inside requests for one unknown.
Use the original inside tuples and all dₐ as a finite pool T.
Retain input labels if needed. Let Q be the nonempty set of
before requests on the current path. At a higher head y choose
sufficient sparse moves met by the actual arguments on each
of Q. If all of Q continue together to child i, record

```text
R = (Q, y, i, (δₐ : a in Q), (U(t) : t in T)).
```

Here δₐ is the vector of new slot entries for the before test.
U(t) contains every new inside vector sent to i by the chosen
shifted tests from Q at t. It also contains those sent by a
chosen sufficient inside move for every successful inside tuple
of arguments at y on t. In descending with these moves keep all
older entries. In particular retain inside hits on subsequent
inside tests. All sets U here describe the vectors **before**
the modification below.

One can store the child block on a first occurrence of R. We
are concerned with a later occurrence on the same path. The
saved block is still an actual collection of variables. On
each inside test in child i the fresh block has some β in U(t).
The old block has one of two origins.

1. The row was already inside on arrival at the saved step or
   first went inside there. The old entry is α in U(t).
2. The row went inside later, at a step strictly after the
   saved one and possibly at this very repeat. Its origin is
   a before request a in Q with t = dₐ. The old entry is δₐ.
   The before test for a is still present in child i.

Use the unmodified U bound in the first case. In the second,
if the row agrees on projections with a at the child, we may
use in place of β the vector

```text
trim(δₐ, β)ⱼ = miss    if δₐ misses at j
              βⱼ       otherwise.
```

This follows from section 1 on the successful child body.
It is important that the same **body** meets the two tests.
We are not inferring a positive fact about all slot functions
just from a table comparison. Requiring a hit on this modified
row suffices for the original test by monotonicity inside.
This use of a stronger demand is local to the construction.
The inside moves themselves keep their original sufficiency.

At a repeated step we implement all new slots by unary
variables and fixed terms over the globals and the saved
block as in [the replacement](cache.md#repeated-occurrence).
For a projecting slot F the implementation of one written use
has the form

```text
u (P (v₁ N₁) ... (vₘ Nₘ))
vⱼ = λz.F A ... A z A ... A
u  = λz.G(z).
```

Here A solves the modified inside requests alone. It exists
by the lemma and the original child solution and can be found
by the [inside method](cuts.md#2-a-finite-obstruction). P is
the saved selector and G the guard. If the inside entry at F
has been removed there is no demand on this expression on
that row. A slot missed everywhere before just uses a unary
constant at A applied to b. In the recursive body **only new
unaries remain**, apart from uses of P with its fixed
implementation. No trimmed entry has become a new saved
block. This is why the first case of the origin analysis
continues to use the old U, even after arbitrarily many
such replacements.


## 3. A finite criterion and its count

As in [the previous test](cache.md#1-the-finite-test), use
all nonempty Q, all higher globals and every independent
choice of successful denotable tuples of arguments on Q.
Require moves as there. A strict decrease in every child
is allowed without a test. In the common child case form
the records of section 2. If the
[global selector and guard](colours.md#selector-and-guard)
work, no storage is needed for that record. For each other
record R choose a subset B(R) of Q. Also compute

```text
D(R) = { a in Q | some β in U(dₐ) has a projection
                    different from a projection at the
                    same coordinate of δₐ }.
```

Require `B(R) ∩ D(R) = ∅`. For each such R impose exactly
[the test with a saved selector](cache.md#choosing-a-selector-and-a-guard),
using the following inside pairs of old and fresh vectors.

| Origin | Old | Fresh |
|---|---|---|
| Any t | every α in U(t) | every β in U(t) |
| a in Q outside B(R), t = dₐ | δₐ | every β in U(t) |
| a in B(R), t = dₐ | δₐ | `trim(δₐ, β)` for every β in U(t) |

In particular the last line does **not** change the first
line even where the old vector has the same entries. The
first line must still work without a prefix argument. At
before inputs the two blocks both receive δₐ as before.

On just the records requiring storage with the same Q, draw
an arrow from R to S when `D(R) ∩ B(S)` is nonempty. Require
this graph to have no directed cycle. Try choices together.
There are finitely many records, menus, choices of B and
finite graphs. The selector and guard questions are finite
positive tests. They use the project's [projection-target
decision](../../../research/observations.md#projection-targets-at-every-order)
based on Padovani's cellularization. This gives an effective
test on the supplied data.

**Count.** On a path, keep at most one current saved block
per record. A step decreasing the before set forgets the
current list of saved blocks for this purpose. All variables
already in the term remain in scope. On meeting a record R
needing storage, if no current block exists for it, keep
its actual slots and forget the status of each S with an
arrow from R to S. If a current block exists, use section 2.
No forgetting is needed at such a repeat.

To prove this sufficient consider an origin a in B(S) after
the current block of S was saved. At the birth step the old
entries are exactly those of a on shifting. Going from then
to the child at the repeat, each new coordinate of positive
arity has one of three explanations.

* The step introduces only unary parameters for further use.
  Two such entries cannot project differently.
* A whole block R is retained. On the common continuing
  path any new inside vector there is in the corresponding
  U. If it had a projection conflict with a, R would
  have forgotten S. There was no such step.
* We are testing the fresh vector at S itself. The disjointness
  requirement excludes a conflict.

This includes birth at the repeat or at a step retaining a
block. A head with no new binders cannot introduce a conflict.
A before decrease cannot have occurred. Earlier entries keep
the same values. Any fixed expressions in the new syntax are
expanded for the prefix comparison, as explained in section 1.
Thus every use of the last line in the table is justified.
Rows born no later than the saved block need no comparison
with a before path. Rows can retain their origin labels
throughout, even if some tests coincide.

For each finite acyclic graph compute in topological order

```text
n(S) = 1 + ∑ n(R)       over arrows R → S.
```

A first storage of S costs one. Every further storage needs
an intervening forgetting caused by a storage of a predecessor.
A fixed Q occurs in only one interval on a path. Hence n(S)
bounds the number of actual storages of S on any path. With
the sum over all stored record types, including all Q, use

```text
d = q + ∑ n(S).
```

The q accounts for the higher steps of strict decrease.
With no remaining before tests use the inside decision.
For q = 0 one may use that decision at the root.

**Decision and return bound.** Use the
[bounded promotion lemma](promote.md) with this d. The
vocabulary is finite by [the same count](cache.md#3-the-count-and-the-decision-argument)
including all previously retained blocks, even forgotten ones.
Indeed an auxiliary A needs only the inside input and the
entries in at most d+1 blocks apart from the unary words.
A first storage descends on the original child with no
trimming. A repeat descends on a successful transformed
child using only first-order expressions and new unaries.
Thus the induction on original higher heads and then ordinary
syntax size still applies. Other children without before
tests use their bounded inside expressions. In the converse
direction the calculation returns actual solutions, with
no origin annotations or assumptions on how they evaluate.

Use zero on a negative decision. Otherwise find an actual
long solution after expansion and any pure filling required.
At ground head depth h and maximum M ≥ 1 of tests per child
from a row in the [original menus](tokens.md), use
`(q+r) M^h`. This is a total computation since the decision
came first. It gives an existence bound on simultaneous
rows for the original rules, not a count on every witness.
For nested inputs use the [finite alternatives](rows.md#3-removing-nesting-from-the-input)
and require coverage of each alternative needed for a negative
conclusion.


## 4. Arbitrary repetitions of the same restart

Use all the [direct, restart and miss supplies](cache.md#4-direct-calls-and-restarts),
dropping the restriction on the number of requests. For a
restart index j they have the tests

```text
Pⱼ = (Πⱼ, hⱼ = I),    Eⱼ = (D, hⱼ = H),    O = (D, all missed).
```

D now denotes the miss of the arity of the main slot F.
Unlisted controls miss. Inside a restart sends both Pⱼ and Eⱼ.
Before it sends O if the argument succeeds there, otherwise
Pⱼ before and Eⱼ on shifting. The
[calculation at one call](cache.md#the-moves) needs no
uniqueness assumption. Direct j uses `(Πⱼ, all missed)`.
A miss supply uses a missed F and each control either I
or missed.

Take B(S) = Q on these records. D(S) is empty. For at any
one origin the only possible projection of F is fixed, and
no unary slot can disagree on a projection. At a repeat
use the [same selector and guard](cache.md#the-saved-selector).
The only additional case to check is an old O from a second
before request of a restart kind, while another before request
of the same kind uses Pⱼ. On the older O that origin also
uses O in the current before test, since the records coincide.
Thus the third line in section 3 trims **every** entry of
the fresh block to a miss. No comparison at F is needed.
On the first line of the table the restart always gave Pⱼ
or Eⱼ at the saved step. So O cannot enter by that line.

For arbitrary further globals passing the original saved
selector test take B empty. They can cause forgetting of
the restart records, never conversely. If b₀ of these
ordinary records and c₀ restart-family records need storage,
one bound is

```text
q + b₀ + (1+b₀)c₀ .
```

There is no assumption on how many calls occur between the
storages. In particular arbitrary further globals taking
several callbacks with unary and ground slots cost no
storage. All parameters through order three are unrestricted.
This extends the earlier family in the presence of other
operations. For just fixed conjunctive dark tests compare
the independent [automata argument](segments.md).

### A return born between two uses

Take `P = o → o → o`, `C = P → S → o`, `Y = C → o`,
`Z = (S → o) → o` and `E = P → S → S → P → S → o`.
The orders of Y,Z,E are 4,4,3. Use

```text
M = λy:Y z:Z e:E.y (λF h.z (λk.y (λf v.e F h k f v))).
```

Use three before requests, all asking for `g I`. Let Z₀
denote the unary miss. Write `K t = λw.t` with fresh w.

| Row | y c | z d | e F h k f v |
|---|---|---|---|
| 1 | `c L Z₀` | `d I` | `g (λx.F (f x b) b)` |
| 2 | `c D (K (c R I))` | `d I` | `h (v (g (λx.F b (f b x))))` |
| 3 | `c D (K (c R I))` | `d (K (d I))` | `k (g I)` |

M has order five. At 1 both left choices return x. At 2
the controls restart both calls, leaving both right choices.
At 3 both y calls ignore their slots. The outer k restarts
the z call with k = I, giving `g I`.

At each y take the direct choice, P₂ and O respectively.
For row 3 the shifted test at z sets k to H between them.
On this inside row the first block is O. The second y uses
both P₂ and E₂. At P₂ the unmodified guard
`f w (h w)` misses, since the old h misses. The successful
child `e F h k f v` nevertheless hits on this row with
**both** f and v missed. It returns the answer at k before
inspecting either. The prefix proof explains this even if
the child has arbitrary syntax.

For an explicit implementation set `A = e D h k D v` and
in the last argument block replace f by

```text
λs t.let w = F (f s A) (f A t) in f w (h w).
```

A works on the shifted rows of 2 by h or v and those of
3 by k. The term uses F as a saved selector. The new
uses of f can each pass through unary functions. This
checks the construction on one term. No minimality of M
is required.


## 5. Checks and remaining gap

Run [aligned.py](aligned.py) with `python3 -B`. It closes
the possible triples of before, inside and trimmed results
for trees on the indicated small lists of arities. It
includes both possible before truths at g and a miss there
inside. This overestimate gives no loss in 828 cases of
agreement, including 205 with a nontrivial edit and a
joint hit. Of 348 conflicting cases 124 allow a loss.
The forced example and its two alternative callbacks
give 201 typed tests, including all 18 allowed before
vectors and 48 shifted vectors for each callback.
The repeated example checks six before rows, twelve
inside rows and two packed equations. On 1,024 additional
pairs of restart entries and ground argument lists
there are 128 failed comparisons before trimming, none
needed after trimming in those cases.

For 75 directed graphs with arrows in a fixed increasing
order on one to four vertices, the program explores 4,944
reachable combinations of active records and counts. The
bound is attained in this abstract storage process on
each of the 75 graphs. These controls do not implement
the interval decision procedure.

Two issues remain beyond this criterion. A conflict in
a retained block can break a path comparison needed again
in a cycle. Also the **first** line of the test in section 3
requires a guard even for two different inside assignments
of completely unrelated origin. Neither the prefix lemma
nor the finite count guarantees such a guard. [Combining
two readings](merge.md) addresses some such cases. The decision
for unrestricted order five at J remains open here.
