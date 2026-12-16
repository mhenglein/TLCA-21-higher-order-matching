# Different erasures and a finite test at the new slots

**Ordinary theorem for review.** At `J = λg.g (λx.x)` an
order-five prepared list has a computable sufficient bound
on simultaneous local returns under the [agreement test](triple.md#1-inputs-and-test).
There is no other restriction on the number of requests,
the inside inputs or the number of callbacks of a parameter.
We give a more permissive finite test in section 2. It can
also handle different projections and a miss at the same slot.
Neither test is asserted to be necessary.

In particular **arbitrarily many callbacks taking arbitrarily
many unary and ground slots** are allowed, with no restriction
on the supplies. This follows because a unary slot has only
one projection. Compare the project's [Relay proof](../../../research/relay.md)
for one callback with several unary slots and [the extension
to several callbacks of one slot](../../../research/stretch-operations.md).
Those results allow more general targets. Here the target is
fixed to J. We use the [two-level search](rows.md), its
[sparse moves](sparse.md), the [inside decision](cuts.md)
based on Padovani's cellularization, and the [passing and
stopping calculation](common.md). This is a mathematical
draft. No Lean or independent review is claimed.

### Why two words help

The earlier [common erasure argument](common.md) follows
one written source for all before requests. With different
erasures, the sources can separate. Even above the first
separation their required tests can be different. Instead
tag one source **per input** and keep each still required
g in the description of the answer. A word of calls can
occur on either side of it. A child with no remaining
source on a given input still has a word there. It can
serve both sides of another child's g, as in [this
example](paired.md#5-a-join-which-uses-a-dark-word-twice).

The new proof has two parts. First get a syntax whose
recursive calls take only unary parameters. Then solve
the word problem for that syntax without requiring
agreement of the erased inputs. The finite test concerns
only the first part.

## 1. Data

Use one atom o of order one and arrow order
`max(1+domain order, range order)`, αβη conversion,
long forms and simultaneous capture-free substitution.
Let `S = o → o`, `I = λx.x` and `g : S → o`. The target
J has order four. Work with one unknown of order at
most five, with all leading parameters of orders at
most four called globals. Other binders in its ground
body have types `oʳ → o` with r ≥ 0. Call them locals.
The answer uses the globals and the spare b, with no
direct use of g or p. For open witnesses and for pure
ones use [the closing conventions](rows.md#1-terms-and-levels).

There are q before requests a with global tuples over
b,g and target `g I`, and r₀ inside requests t over
b,p with target p. Call each initial request a colour.
Write dₐ and t° for the dark inputs, obtained by erasing
g to `λv.b` and p to b respectively. Use the two-level
order preserving hits under application and including
the shift to inside on before comparisons. At a local
the possible entries are projections and constants,
with constant b a miss. Inside, constant p is a hit.
Both levels use only denotable arguments.

Follow the [finite menus](sparse.md#2-the-finite-menu).
At a higher head y the formal arguments have types

```text
Cᵢ = Bᵢ₁ → ... → Bᵢₘ → o,     Bᵢⱼ = oˢ → o
```

with the arities allowed to vary. A before request
continues in at most one argument on one tuple δ of
projections and misses. It can also give inside tests
on its dₐ in any arguments. Inside requests give
inside tests with their original globals. Keep the
actual older entries inside. Thus inside inputs come
from a finite pool consisting of the t and dₐ.
Old local entries may differ on many rows of the
same input. First-order heads have no new local
binders.

## 2. Reducing a fresh slot to unary inputs

We specify a finite sufficient test. The following
quantifiers are over finite tables, using the
[denotable values](rows.md#2-computing-the-finite-data)
and [queries with ground holes](cuts.md#1-a-fixed-finite-family-of-global-tests).
Queries of any fixed finite arity can be treated
in the same way as binary ones. On a dark input
a promise of one hole forces that projection.
On an inside input a promised projection can be
improved to a hit. Keep implementations of all
used queries.

For each higher global y, each subset of the initial
before requests and each independent choice of
successful values of y's arguments on those requests,
require the following.

* Choose simultaneous sufficient sparse moves met
  by the given values. Include their shifted tests.
* For every inside input in the pool and every
  successful tuple of inside argument values at
  y, choose sufficient inside moves met by that
  tuple. These choices can depend on the first
  choices. Collect their tests in each child
  together with the shifted tests of the first
  clause. This is a finite overestimate R* of the
  necessary inside tests in that child, retaining
  only the global input and the new slot entries.
  Old row data need not be guessed.
* At each child with a continuing before group
  Q check the following test for every fresh
  slot f of ground arity s. Slots with **no**
  projection among the continuing δ need no
  test. For the others require the selector
  and unary guard below.

### Selector and guard

Take a fixed first-order operation P on s ground
holes, implemented just by the globals, the spare
and the holes. On dₐ where `δₐ(f)` projects to j
require P to select j. Elsewhere before make no
requirement. On each inside input count P as
usable if it returns p or a hole. One can guess
a usable set and promise the required outcomes
only there.

Use a ground auxiliary h, b before and p on R*.
A guard G(z) is a ground expression over globals,
the fresh slots of the child, h, b and one ground
hole z. Require the following positive tests.

| Test | Requirement |
|---|---|
| dₐ with entries δₐ where f projects | `G(p) = p` with h = b |
| Row of R* with f not a miss and P usable | `G(p) = p` with h = p |
| Row of R* with f not a miss and P not usable | `G(b) = p` with h = p |

No condition is imposed at an inside miss of f.
The first test forces `G(z) = z` there with z
free, since all other supplies are dark. The
last forces a constant hit. The [inside-only
construction](cuts.md#2-a-finite-obstruction)
decides these tests and gives a fixed expression.
No extra symbol is needed in an answer. Include
all possible finite choices of the fixed operations
and guards needed for the test, choosing just
one realizing expression for any required set
of promises.

The original agreement test suffices. If every
projection at f selects j, take the literal
projection j for P and identity for G. All
inside inputs are then usable. This includes
every list with just one before request.
A negative outcome of the finite test has no
negative implication for matching.

### The replacement

At a particular child of a successful step with
its actual inside rows R, choose a common answer
A to R alone. The successful child shows existence.
If R is empty take b. The following will implement
h. Give the recursive child **unary** parameters
for the following expressions.

```text
h₀             = λz.A
u_f            = λz.G(z)              with h implemented by A
v_f,j          = λz.f A ... A z A ... A         (z at j)
```

For each tested slot supply the last two kinds,
for all j from 1 to s. Replace a written use of f
on transformed arguments Nⱼ by

```text
u_f (P (v_f,1 N₁) ... (v_f,s Nₛ)) .
```

For a slot with no before projection replace its
whole use by `h₀ b`. Give h₀ a miss before and a
hit on the actual inside rows.

At a before projection j, the guard and v_f,j
transmit z and P selects j. For the other unary
slots one can use misses where no positive promise
is needed. At a before miss the old operation was
least, including on shifting. The implemented
operations dominate these choices. Indeed on dₐ
with the prescribed old and fresh entries A gives
b, and a ground expression reducing to its fresh
hole there still gives that hole on restoring g.

On an actual inside row A hits. At a projection
of f to k the k-th v transmits its input, while
every other v returns p. A hit at f makes all v's
hit. Thus any usable P preserves or improves the
old result if the guard passes or hits. At an
unusable P the guard itself hits. An inside miss
of f has nothing to preserve. The replacements
therefore work for arbitrary supplied arguments
to f, including uses below other binders. This
is an application of the substitution order,
not a choice of one dynamic call to preserve.

The promised new unary entries in the recursive
child can be taken as follows. At a projecting
before row take I for u_f and the selected v,
misses for the rest. At a missed before slot
take all misses. At a nonmissing inside slot
take the v entries just calculated, and for
u_f take a hit if P was unusable, otherwise I.
At a missing inside slot take misses. These
entries suffice by the comparison above. The
implementations can only improve them. Keep
the old unary variables unchanged. The query
P can be treated as a fixed first-order head
in the recursive child. Its actual implementation
will be inserted without capture at the end.


## 3. A finite list of operations for the syntax

Here and below a new operation is just a finite
term with designated holes. The holes are recursive
ground bodies abstracted over a bounded number
of unary parameters. Different holes can have
different arities. An operation can also have a
bounded number of places for arbitrary words in
older unary variables. Use a separate fresh unary
name w per such place, even for an empty word.

The expression A in section 2 can be chosen
with **bounded shape**, apart from those words.
Indeed the fresh slots, the older unary variables
and the binary queries are the columns of the
[inside construction](cuts.md#2-a-finite-obstruction).
A column can discharge rows or split them into
smaller groups. Ignore the older unary assignments
when counting different rows. Any column other
than an older unary acts identically on all rows
with the same remaining data. At each of its
children the number of different remaining rows
strictly decreases. An older unary has just one
child and never increases the count. Thus at
most

```text
(number of inside inputs in the pool) × ∏ over fresh slots (arity + 2)
```

heads other than the older unary variables are
needed on a path, apart from a final b. Above
each node including a leaf put a place for an
older word. Queries are counted before expanding
their fixed expressions. This is the [argument
tree bound](source.md#2-bound-the-argument-trees-independently-of-k)
with the inside pool in place of a single d and
the starting t's.

For a head y use one such argument A with the
formal fresh slots in scope for every child
with no continuing before request. In a child
with continuing requests leave a recursive hole
C applied to the implementations in section 2,
under the actual fresh binders. Use the same
bounded choice for its inside auxiliary A.
Copying this expression needs only boundedly
many places. Include the lower-order global
and fixed first-order heads, with their ground
children as recursive holes, the spare b, and
an arbitrary older word before the root of a
body. All arities, query lists and operation
shapes are bounded effectively. An operation
is written using ordinary lambda terms, so
one may try all these shapes without checking
the particular forward proof that suggested
them.

Every solution has a representation in this
syntax. At a higher head of a successful body
choose the moves from section 2 on the actual
argument values. Every inside row there can
use its listed choice of moves. In each
continuing child the transformation of the
old body succeeds on the new unary entries.
Recurse there. Substituting the implementations
and using sufficiency of the moves proves the
parent hits. All noncontinuing children can
use their bounded inside solutions. At an
older unary head use its passing argument
when needed. Such heads stay as older words.
A fixed first-order selector introduced by
the transformation is a single head with
ground arguments. This recursion terminates.
Along each recursive descent at an original
higher head the number of original higher
heads on a path decreases. The transformations
in the child use only first-order heads,
unary variables and the old subterms. Between
such descents the remaining ordinary syntax
decreases. Expanded query implementations
and auxiliary terms require no recursion.
This proves existence with no bound on the
number of operations assumed.

Conversely every construction from these
terms can be printed. We will test the
outcomes of the operations on the initial
colours, so allowing more finite shapes than
a forward proof needs is safe. In particular
we need no correspondence between a guessed
operation and a prescribed collection of
old local returns.

## 4. One source per colour

Take a successful closed-up representation
from section 3. At each initial colour assign
the g's or p's in the supplied globals to
the written operation that uses them. Include
the implementation of any fixed query or
auxiliary of that operation. Do this **before**
substituting into recursive bodies. Contracting
a binder can copy a tagged supply but never
changes its owner. Keep the owner of the one
surviving g or p in the ground normal form
and erase the symbol at every other operation
on that colour. This is substitution in the
tagged conversion. It preserves the result.
Restoring the supplies can only help. Compare
[the site argument](segments.md#2-mark-one-syntactic-site-per-request).
The choices can be different on every colour.

At a subtree leave the older unary names free.
Call a colour **active** if its owner is in
this subtree. On every inactive colour all
supplies are dark. The normal form is a word
ending at b. On an active inside colour it is
a word ending at p. On an active before colour
it is a pair

```text
W (g (λx.U x)) .
```

Here is a justification of the active cases,
including re-entry. Cut out this written
subtree as an abstraction on the older
unaries. The surrounding term has no surviving
source of this colour outside the abstraction.
A word ending at b in the abstraction could
be used in its place literally, leaving no
source even through copying. For g the only
other possible failure, after the outer word,
is a g head with a body which after unary
letters ends at b or at another g. No closed
before assignment of the older unaries can
return the fresh x there. Each is identity
or constant, with the constants unable to
produce x. This g subterm is also always a
miss on shifting inside. As an abstraction
over the unary parameters it can be replaced
by b in the two-level order. Again no source
is left, a contradiction. These arguments
use the comparison under **all** assignments,
not the assumption that the enclosing context
invokes the abstraction once.

Use the [two-word convention](paired.md#1-what-is-being-read).
We can give each written use of an older unary
in a word its own fresh name for the subproblem,
restoring a shared variable when reaching its
binder. This can split one name into several
without changing the closed term. Multiple
copies of one use made by normalization still
have the same name. When a word of fresh
letters is to stand for a single w this is
just the common splitting operation.

Hence each node assigns each active colour
to the node itself or to exactly one child.
A colour absent from a child still usually
needs its **dark word** at that child. Dropping
such inputs from every recursive call would
be incorrect.


## 5. Eliminating a child with no source

We need the following more exact form of the
dark calculation. For a nonempty set D of
colours take a body on the corresponding dark
global inputs, with finitely many free unary
names. Its values are reduced words ending
at b. We may also have k distinguished unary
names for the arguments of a recursive hole.
Call the rest older. There is a term using
only b, older words, the distinguished names
and boundedly many binary ground queries
which gives exactly these words **at declared
query values**, forgetting repetitions.

A binary query can declare left or right
when its implementation really selects the
corresponding hole on the given dark input.
It can always declare miss there, a lower
bound. These finite tables are effective
by the [ground query decision](cuts.md#1-a-fixed-finite-family-of-global-tests).
On a before colour with the real globals
a dark projection persists including on
shifting. A declared miss can improve. On an
inside colour restoration also preserves all
the positive comparisons.

Here is the construction. As long as all
remaining words have the same first letter,
put it in front and cross it out everywhere
on this branch. Keep the set of crossed
letters. If all are empty use b. Otherwise,
if the heads are not all the same, choose
one nonempty first letter a. In the original
body put identities for crossed letters,
constant at the left hole for a and constant
at the right hole for every other letter.
This is a binary query. It selects left
where a is first, right on the other nonempty
words and misses on empty words. Continue
on the two nonempty groups separately,
omitting an empty group when necessary.
Each child has strictly fewer colours,
also when there was just one kind of head
and some empty words. The query does not
consume the selected first letter.

There are at most `|D|−1` queries and at
most k distinguished unary heads along any
path. Replace each intervening chain of
older names by one place for an older word.
This gives a finite list of bounded shapes.
Within one colour the older names retain
their exact reduced order. The arguments
of the hole are among the distinguished
names, so the equality also holds on
abstracting over them. Queries at different
nodes need not identify a common table.

In the existence direction this construction
can be applied directly to a dark child of
the syntax of section 3. It uses the
**actual** dark global supplies in that
child, so the witnessing queries above are
genuine expressions over globals. One may
first choose the active path or branching
in the tagged syntax, then shorten only
the children not otherwise needed. In the
search, lower bounds are sufficient in the
other direction by monotonicity. In particular
no decision about exact b outputs of
arbitrary global queries was used.

### Sharing across the shortened branches

When a letter is needed on two branches,
one can give the two places different names.
Only one branch is read at a given colour.
Restoring the original filling therefore
recovers both words. More generally keep
a map of the fresh names to the old ones.
No equality of their syntactic positions
is required by an earlier operation. At
an earlier binder give them the same index
where needed. Across all aliases keep at
most one first placement of any index per
track as in [the scan](paired.md#2-a-single-continuing-child).
Further copies need not be consumed. This
uses that a single name always gets the same
assignment on all its own readers.

## 6. The finite calculation

A subproblem specifies a set D of colours
whose behaviour needs to be described and
a subset A of active colours. The kind of
each colour, before or inside, is given.
A colour in D outside A has the dark form.
We compute a finite union of diagrams of
[the words and pairs](paired.md). There
are at most `2q+r₀` tracks. The track set
is fixed for this subproblem. The empty
set needs no tracks.

For soundness, any finite disjoint demand
from one output diagram is jointly supplied
by a term with those free unary names, at
least as good as the displayed values at
all the required colours. Compare on every
assignment, including the inside shift.
Use actual globals on restoration. For
coverage we need the tagged syntax of
section 4, restricted to the indicated
colours, with any older words to be filled
subsequently. We may choose representatives
up to first readings and harmless extra
inner repetitions and use separate names
with common later fillings as in section 5.
We derive coverage from this concrete syntax,
not from arbitrary weakened outputs of the
calculation.

Use induction on `(|A|, |D|)` in lexicographic
order for the following cases.

### No source

When A is empty use section 5 at k = 0.
Each older word place gives one line, tied
on all its readers, with a single offer of
**exact** copies, with no extra readings.
The different places occur in their actual
orders on each track. This is a finite
diagram. An arbitrary word is supplied by
adjacent copies. A finite family of aliases
can also be combined by minima when needed.

### A total separating query

If a ground binary query on the dark tuples
selects a hole on every colour of D and
selects both holes somewhere, use it. Solve
the two strictly smaller groups with their
respective active subsets. Use disjoint
entries for the two replies. To implement
a joint request put these replies in the
two holes. On a dark input the required
selection is exact, and on restoration it
still suffices. For coverage use the same
syntax restricted to each group. Names
shared between the groups can have the
same eventual filling. One can also close
under minima on the two disjoint sets of
tracks. Thus there is no obligation to
try a nonsplitting calculation in this
case. We test the **dark tuples of all D**,
including the dark versions of inside
inputs.

### Seeds when no such split is possible

Take a root operation of section 3. Assign
each member of A to the root itself or one
recursive child. Use the actual supply at
the owning root on that colour and the
dark supply there on every other colour.
If at least one active colour is assigned
to the root, or the active colours go to
two or more children, every child's active
set is strictly smaller. Keep D at those
children and use their inductive answers.
Equivalently use section 5 directly on
children with no active colours. Apply
[the bounded join](paired.md#3-a-bounded-step-with-several-children).
All steps of that construction are finite.
This includes the case with no recursive
child. A fresh word place at the root can
again have any number of adjacent copies.

In the remaining case all active colours
go to **one** child. Shorten the other
children by section 5. We have a finite list
of operations E, each with only this one
hole C. An older word place at any of these
bounded parts gives one of its fresh names w.
The operations are dark on all colours.
Check the empty probe at each outer track.

If it stops on a nonempty set L, no member
of L can be active. Otherwise reject this
production. Recurse on `(A,D ∖ L)`. On L the
result is the empty probe's word with endpoint
b regardless of that child. There is no
need to constrain the term of the child
on those colours. For the lower-bound
direction one may use the constantly b
child there, which is least. Use the other
tracks and the recovered words in one
bounded step. This gives further seeds.

### Closing the seeds

What remains is exactly a one-child dark
operation with every empty probe passing.
Its word must be the same on every outer
track. Otherwise choose two different
reduced words. If a letter occurs on
only one, put that letter constant at
one hole, the others identity and the
probe endpoint at a second hole. For a
change of order, set the two reversed
letters to constants at opposite holes
and all others to I, again ending at a
hole. All inputs now select a hole. The
two indicated inputs select differently.
These operations have implementations
over the globals and the holes. A declared
miss cannot be on a passing route to a
hole. Restoring all implementations on
the dark tuples therefore gives a total
separating query, contrary to this case.

Apply [the ordinary interval lemma for
pairs](paired.md#4-in-an-ordinary-interval)
to each seed. The admissibility conditions
on active tracks are checked at each
application. Tracks with no source can
stop repeatedly. Marks, stops, arbitrary
orders of first emissions and re-entry
are handled by [the common interval
calculation](common.md) and its [prefix
lemma](offers.md). Use a common front
reserve on outer tracks only.

This terminates. The seeds make only
strictly smaller recursive calls, and the
interval calculation has its own finite
bound. A finite concrete tagged tree has
a first seed on going down the one-child
path. All intervening calls are ordinary
operations. If the tree is restricted to
fewer colours during that descent one uses
the corresponding smaller subproblem at
the seed. A finite number of leading
unary heads is just a word at the front.
This proves the induction.


### Precise invariant for the older names

For clarity the coverage just used can be
phrased with substitutions. At a subproblem
take any fixed tagged syntax with a finite
set V of free older unary parameters. Ask
for some displayed family and **one map**
from its names to words over V which gives
the required values on every assignment
to V, at each required colour. Equality
here is in the two-level tests. The map
is for the coverage proof, not stored in
the diagram. In the dark base case section
5 gives these words. At a total split take
the union of the two maps on distinct names.

In a child abstracted over slots v, the
map has words over V and v. Split each
name according to its word. Give a slot
index to the occurrences of v, leaving
fresh copies for the other letters. Thin
to first uses per track. This has the
same value under **all** denotable values
of the slots. Hence it can be done before
substituting the child into an operation
which may call it several times. Each new
operation place w also has its older
word as the value of the map. This gives
the required map at the parent. In
particular with all remaining names I
the tests at an active colour must pass,
since assigning I throughout V worked
in the tagged syntax.

For a run of ordinary steps choose this
one finite sequence of splits and scans
from the seed upwards. Stand-ins with
equal eventual fillings are still distinct
in its intermediate words. **No optional
identifications** are needed along that
sequence. The hypotheses of the concrete
coverage in [the trace proof](common.md#2-decompose-a-concrete-interval)
are therefore met. At a final bound or a
new subproblem only the resulting display
and its common word map are needed. This
also explains why a bounded join taking
independent diagrams for different children
loses no required sharing.

In the other direction a map from this
existence argument is unnecessary. The
chosen diagram witnesses give actual
terms on their own displayed names.
The bounded substitutions, common splits,
permitted minima and first-order queries
have implementations. All cuts of dark
words and all declared misses give lower
bounds. The testing order passes these
comparisons into the enclosing operations.
At a colour needing g this includes the
shift of the open comparison. A guarded
operation which uses one of its child
bodies several times uses that same
implemented body throughout.

## 7. Return bound

Start with every colour active. A successful
terminal diagram needs no further information
about the lengths of its words. Set the
remaining names to I. The active forms then
give all the required hits. Soundness in
section 6 proves success on the real inputs.
Conversely a solution gave the tagged
representation and so one successful branch.
For no requests use the spare, with the
usual separate pure inhabitation check.

On failure return zero. On success use the
proofs to print a witness or use fair
enumeration after the finite decision.
Expand all fixed implementations, restore
the globals, normalize and in the pure
case replace the spare with a pure ground
inhabitant before measuring. With D₀ the
long ground head depth and M ≥ 1 bounding
the number of tests per row per child in
[the original menus](tokens.md#2-a-smaller-kind-of-move),
a sufficient number of simultaneous local
returns is

```text
(q+r₀) M^D₀ .
```

The printed term has a derivation by
completeness of those menus. Each descent
multiplies the row count by at most M.
With repeated nested occurrences apply the
[finite preparation](rows.md#3-removing-nesting-from-the-input)
and keep successful choices per unknown.
To claim a negative answer every required
alternative must be covered. All-unary
and ground slots satisfy the test on all
alternatives.

## 8. A guarded slot and the checks

Write `B = o → o → o`, `C = B → S → o → o`,
`Y = C → o`. Their orders are 2,3,4.
Use left and right projections L,R,
and K for a constant of the arity in use.
Here is one order-five term.

```text
λy q e l r z. y (λf v h. e (v (q (f l h) (f h r))) z)
```

In the following table `y c = c f v h` at
the given entries. A dot is the miss, the
constant at b of the indicated arity.

| Request | f | v | h | q | e | l | r | z |
|---|---|---|---|---|---|---|---|---|
| Before 1 | L | I | b | L | L | g I | b | b |
| Before 2 | R | I | b | R | L | b | g I | b |
| Before 3 | . | I | b | . | R | b | b | g I |
| Inside 1 | L | K p | p | . | L | p | b | b |
| Inside 2 | R | I | p | L | L | b | p | b |

All three before requests can enter this
same callback. On the third, f is a miss.
For the f comparison use q as selector
and v as guard. On the first inside input
q misses and v gives the hit. On the second
q goes left despite f going right, and the
auxiliary h supplies the hit. Replacing v
by I on the first inside row makes that
row fail. This illustrates local guard
data, without claiming these particular
equations require this construction.

Run [colours.py](colours.py) with `python3 -B`.
It checks 4,736 families of 15,168 words,
including every triple of reduced words
on three names, and longer samples with
seed 211225. It checks 25,526 query entries
including 2,484 misses. The guard calculation
checks 4,914 inside comparisons and 15 before
projections through arity five. There are 191
failures with a missing query and no guard.
The typed example checks the two indicated
source positions, ten closed rows by two
evaluators and two packed equations at J,
one intentionally failing. The [two-word
checks](paired.py) include re-entry and
multiple children.

These are local checks. There is no program
here computing the entire diagram closure.
For different projections with no usable
selector and guard the unary reduction still
needs an argument. A failure of the finite
test cannot be used as a counterexample to
a computable bound. [Three successful requests](silent.md)
force a slot with no possible selector in the
sparse moves at the exhibited head.
