# Three requests when the erased inputs have no separating query

**Draft result for mathematical review.** At `J = λg.g (λx.x)`,
a prepared list of at most three requests has a computable
sufficient bound on simultaneous local returns if no pair of
its dark inputs can be separated by a ground query. There is
**no agreement assumption on the projections**. In particular
the local selectors may force different branches on different
before requests.

The first split in a tree accounts for the restriction to three.
If a binary choice is genuinely needed on two requests and
missing on the third, it can be reserved for use under g on
the two. Otherwise it can be removed by [restarting](retry.md).
Consequently the first split we have to record in the common
tree is available on **all** the before requests. It divides
them into smaller groups, so at most two such splits are needed.
Long sequences of unary tests still have to be compared.

These statements concern one atom at order five. The proof
uses [preparation](rows.md), [sparse moves](sparse.md),
[global queries](cuts.md), [packing](uniform.md), the
[unary substitution](one.md) and the [comparison of
templates](orders.md). No Lean or independent verification
is claimed.

## 1. Tests and terms

Use αβη equality, long forms and simultaneous capture-free
substitution. Order is one on o, the maximum of one plus
domain order and codomain order on an arrow. Set
`S = o → o`, `I = λx:o.x` and `g : S → o`. J has order four.
A before test supplies the leading parameters (globals) over b,g
and asks the ground body for g I. An inside test supplies them
over b,p and asks for p. A witness may use its parameters
arbitrarily often and the spare b, never g or p directly.
Use [the closing and pure inhabitation tests](rows.md#1-terms-and-levels)
for the two conventions on witnesses. Repeated and nested
occurrences are allowed before finite preparation. Count tests
in one prepared list for one unknown, not written occurrences.

Replace p by g I on initial inside inputs to obtain before
requests. This preserves success by substitution in the old
ground normal form, b or p. Erase g to `λh.b` to get each
dark input d. A separating query is a ground term in the globals,
b and two fresh ground holes returning the first hole on one
d and the second on the other. This test is effective by the
[inside calculation](cuts.md#1-a-fixed-finite-family-of-global-tests)
using the repository's projection result based on Padovani's
cellularization. We can first use any query separating a set
of requests into nonempty groups with no miss, and apply the
claim separately when the hypothesis holds in each group.
This is an additional sufficient test.

Use [the single parameter encoding](uniform.md#2-a-common-type-for-all-the-parameters)
with binary slots. It preserves the tests. Work with this
parameter and the finite [library of successive one-slot
replacements](retry.md#5-what-remains-on-an-arbitrary-list)
as distinct globals, always supplied by their implementations.
All have order at most four. Their callbacks have only binary,
unary and ground slots. No new separating query can appear,
since these definitions expand over the original globals and
b. A dark input in the new language includes the corresponding
dark supplies of the library. An order-five answer can be
expanded and normalized back into the original language.

At a cut there are before rows Q and inside rows, called
returns here, on the dark inputs of the original requests.
An inside input refers only to the tuple of globals. Many rows
can use one such input with different old locals. Locals have
arity zero, one or two. Their before values are miss D or
projections. Inside allow also H, the constant p. Two-level
comparison includes substitution on shifting inside. In
particular H is greatest **inside**, and D least at both
levels. An inside row may have several hits. Number the
original requests separately even when their inputs coincide.

We recall the effective search operations.

* Use the [inside decision](cuts.md#2-a-finite-obstruction)
  on the returns alone. Reject a failure. If there are no
  before rows its answer suffices. Retain a witnessing term A
  for the returns, using b if there are none.
* A local with no miss can discharge the hits and split by
  projection. Take this step if it gives strictly smaller
  lists, using b on empty arms. A unanimous projection may
  be removed by substitution. Each reduction is complete
  by reusing the witness on the smaller lists or by that
  substitution. There are finitely many steps without
  introducing new locals.
* An ordinary global step chooses a head and a finite
  sufficient [move](sparse.md#2-the-finite-menu) per row.
  Before, a test continues to at most one argument at
  one quiet tuple of projections and misses. Other tests
  are inside at the erased input with old locals shifted.
  Inside all tests stay inside with old entries unchanged.
  Collect the tests for each argument body as usual.
  These rules apply to the added globals too.

The common-tree construction below also applies at a
particular cut with no separation between its represented
inside inputs. For a non-dark inside input a promised hole
can also be an unconditional p there, as in [the inside test](cuts.md).
Such inputs are not needed in the statement above.

## 2. A condition used only to prove completeness

Call an old binary variable **partial** if it has both
projections on Q and a miss on Q. This needs three before
rows. For a successful body, fix a before row and supply its
actual values, leaving the locals free at first. In the ground
normal form follow the prescribed projections to the surviving
g. Require that this path, **before reaching g**, use no
partial variable. Equivalently replace every g by `λh.p`
in the supplies and every partial variable by D. The result
must give p. Call this the extra test. This equivalence follows
from the first-order tree above g. No miss or change under g
can affect that tree.

The initial list has no locals and passes the extra test on
every solution. The algorithm will only require ordinary
success. We use special witnesses satisfying the extra test
to prove that its pruning cannot discard every solution.
When some before rows disappear a partial variable can
cease to be partial. It cannot become partial on restricting Q.

### A price unaffected by local expressions

Measure a long term using the natural numbers at o and monotone
functions at arrows. Give a local its maximum-of-arguments
operation, with empty maximum zero. Price an abstraction on
locals by evaluating it on these defaults. Charge a global y
pointwise

```text
1 + maximum of the prices of its arguments on defaults
  + sum of the prices of all one-slot replacements of this call .
```

For the sum use the replacement expressions on the same
argument values. They use smaller symbols in the finite
construction of the library, so the prices are well-defined.
Use zero for b. All operations are monotone. The semantics
respects βη. Each global call costs strictly more than each
child and than any of its one-slot replacements at the root.
Replacing old locals by **any** first-order terms on new
locals, b and their ground arguments cannot increase price.
Such a term has value at most the maximum of those arguments
when the new locals are at defaults. This includes copying
ground arguments. Queries and reconstruction terms containing
globals will only be needed in the reverse implication.

### Choosing the child tests

At an unsplit nonempty list after unanimous removal a minimum
price witness satisfying the extra test has a global head.
A local head could not miss on any row. Use the following
choices when processing this head.

On one before request mark the origin of the surviving g.
Retain the g's in that part only, either the supply of the
head or the argument containing the mark. This follows by
giving the head supply and the argument values distinct
tags before normalization. If the head supplies the mark,
take just inside tests of the dark arguments. Otherwise
use a met sufficient move of the dark head with its quiet
test δ in the marked argument. It exists by [sparsity](sparse.md).
All these moves also work on restoring the supplies.
Use ordinary inside moves on other rows.

Two facts hold in a child retaining all three before rows.

1. The continuation still passes the extra test with the
   **old** partial variables erased.
2. A fresh partial slot is first used under g on both
   before rows where it projects.

For 1 first work with the old partial variables free, with
all other old locals assigned. In the parent long form a head
among these variables is impossible since the extra test
would fail. The head is already the surviving tagged g.
Replace the g's of the marked argument by `λh.g I` and
erase every other g as in the move. Both with the old partial
variables as prescribed and with them set to D, the head g
therefore supplies a hit. The original move is met on the
prescribed version after this change, since the quiet test
still hits and shifts are unchanged.

Normalize the marked argument before making either assignment
to the old partial variables, leaving the fresh slots free
as well. The version with D is a pruning of the prescribed
version, replacing whole subtrees by b. Indeed each of these
old variables is ground-valued on ground inputs. Assigning
a projection selects one child, assigning D or an already
prescribed miss gives b. Tag the g I endpoints of the
prescribed version separately. The survivor of the pruned
version must be the same endpoint. To see this, keep that
endpoint alone in the pruned version. It still hits by
substitution in its tagged conversion. Restore the deleted
subtrees **with their g's erased**. This is an improvement
from b. So the prescribed version with just this endpoint
still hits, which is possible only for its surviving tag.

By [uniqueness of the selected g](retry.md#2-the-projection-is-intrinsic-to-the-call),
the quiet hit in the prescribed argument reaches this same
endpoint. Since it survives pruning, that path did not go
through any deleted subtree. Thus δ still reaches the g
with old partials missed, proving 1. The same argument
works with any specified set of older variables that must
be avoided before g.

For 2 suppose a fresh slot is demanded first under g with
at most one particular direction among the rows continuing
into that argument. Apply the [one-slot replacement](retry.md#3-restarting-on-a-mismatch)
at the root with that choice, or either if none is demanded.
On all before continuations this keeps the quiet successes
and all shifts. Rows marked at the head need only the shifts.
The replacement preserves every inside value, in particular
on the assignment for the extra test where old partials
are missed and g has been replaced by `λh.p`. All inside
rows are preserved too. Restoring erased supplies preserves
the marked hits. This contradicts minimal price. Hence
each remaining binary slot needs two conflicting first
uses under g among the before rows continuing into its
argument. At a partial slot there are just two projecting
rows. This proves 2. The conclusion about fresh slots holds
also with only two before rows.

Together the two facts give the extra test in each child.
With fewer than three before rows there are no partial
variables. Local reductions also keep the extra test by
restriction or by substituting a unanimous projection.

## 3. One tree for the inside inputs

We next shorten a cut with an arbitrary successful witness
M satisfying the extra test. We need a solution of no larger
price at a simpler list, called a template. The witness is
used only to prove that at least one guessed template works.

Introduce h with value D before and H inside, implemented
by A. Turn every old variable with at most one prescribed
direction on Q into a unary test or h. When there is one
direction j replace each application by its unary test
on child j. The test is I at the prescribing rows and D
elsewhere before. Inside use its old constant, I at j and
H at any other projection. The implementation uses the
old variable with the argument at j and A in the other
positions. A variable with no prescription becomes h.
This is the [unary substitution](one.md#3-replace-old-locals-by-unary-tests).
Keep all variables with conflicting prescriptions binary.
It preserves the extra test, ordinary before success and
inside success. It cannot raise the price.

For each represented inside input supply just the globals.
Normalize with the old names, including h, free. Bodies are
first-order trees. Prune a repeated variable along a path
by following its already selected branch. A constant at
the first visit would have ended the reading. In particular
there are only finitely many such trees to try for a fixed
list of locals. Treat h or p as a successful endpoint,
and b as a failed endpoint.

**Compatibility.** The trees agree on heads down each
common path until some tree ends in b. Otherwise set the
previously read variables to the indicated projections.
At different next heads give constants at different fresh
holes to the corresponding variables, including h. This
separates the inputs. A p head suffices for either
promise. Two successful endpoints need no distinction.
A difference between a successful endpoint and a further
query likewise separates. Hence the trees are prunings
of one tree, stopping at b at possibly different places.

**The first binary node is total on Q.** This is automatic
with at most two before rows. With three before rows each
represented input is the dark input of a still present row.
If the common tree has a binary node, take its first one F.
It is reached in at least one represented tree after just
unary heads. The corresponding before path must reach it.
Restoring g can only change a b endpoint to a g call, and
a miss at any earlier unary head would fail before.
By the extra test F is not partial. Thus it projects on all
three rows and, by construction, selects both branches.
The same reasoning covers one represented tree and
coinciding dark inputs. With no represented trees we need
no paths.

## 4. Recording at most two splits

The following construction uses a single substitution at
**every** written use of a name. It is important that
different readings made by an enclosing call cannot request
different substitutions.

At a region of the tree keep the subset B of before rows
routed there. Initially it is Q. For every variable not
already dealt with on this path consider its prescriptions
on B. If there are no directions replace it in this region
by h. If there is just one, use the unary substitution on
that direction. In reading the tree for the region, h is a
successful endpoint and the unary substitution continues
down its indicated child. In particular an inside reading
using a different old direction is now stopped by a hit.
This process may reduce the tree further.

Keep one line of unary names up to the first variable F
with conflicting directions **on B**, or the end. Retain
each name on that line as one new unary parameter with
the indicated vector on B and misses on the other before
rows. Within this region use this substitution for the
whole variable, even at later occurrences. If nothing
conflicts on the path before its end, there is no split.

At F use a new binary variable P with the two directions
of F on B, choosing either literal direction on Q outside B.
At the first split F is total on Q as just proved. At any
later split B has at most two members and F must project
on both. Thus P is always total on Q. Recurse on the two
branches with their nonempty strictly smaller subsets of B.
There are at most `|Q|−1` splits. Each region has just one
line before its split or endpoint, at most five lines in
all. Each represented input reads a prefix of the indicated
tree, with a separate possible truncation at b on each
branch.

Here is the precise substitution for a variable v. Construct
it on formal ground arguments.

* If v was kept on the current line or at its split, use its
  chosen unary substitution or P. The unary substitution
  selects just the prescribed child. A variable with no
  prescription can return h.
* At a split route the implementation of **every other**
  variable through P on the two recursively constructed
  implementations. The same ground arguments can be
  passed down both branches. Routing only occurs below
  this split on any first reading of such a variable in
  the pruned tree. At a repeated reading the previous
  value already determines the branch.
* In a region ending without reaching v use a fixed
  representative of the required before behaviour only.
  With no prescription use h and with one use the
  literal projection. With two directions use a binary
  parameter with the prescribed projections on B, misses
  also permitted where unprescribed. On a proper region
  with a conflict, B has two members, so give this
  parameter a total vector on Q. At the root keep the
  precise old vector. All these unused binary parameters
  may take D on all inside rows. Use just one per region
  and before vector.

The case of no represented inputs uses only the last rule.
Keeping a representative for unused **conflicting** choices
is needed. They can still be essential below g.

For reconstruction, a split parameter P is implemented by
the old F, on the route to that split. Off the route choose
the assigned literal projections by branching at the
ancestor split. There is at most one such ancestor for
three before rows. Its two branches may each have several
before rows, but the outside direction can and will be
chosen constant there. On an inside row actually reaching
the split all preceding split variables have projected
along its route. Thus this implementation gives the old F
there. It may have any values elsewhere inside. Use the
same construction for unused binary representatives,
choosing one old name for each required vector. For a
unary name use the old variable on the given argument at
the prescribed direction and A at all other directions.
Ground h uses A. These are simultaneous terms in the old
context, with all formal arguments bound freshly.

**Check on a before row.** Routing follows its own subset.
Every prescribed direction is respected, and a miss may
improve. A new partial variable can occur only as an unused
root representative with the same partial vector as the
old variable. Erasing it in the extra test still suffices
since the corresponding old variables were erased there.
In particular making a split variable total outside its
region does not require an old projection at a before
miss. No use of a global occurs in the forward substitution
on M, so its price has not increased.

**Check on an inside row.** Follow the represented tree
through its successive first readings on the old assignment.
A chosen unary name is either passed in its prescribed
direction, hits, or is missed. It can also hit in place of
taking a different old direction. A split variable has its
old behaviour on this route. Because the old answer worked,
a miss before a hit or a successful endpoint is impossible.
A newly reached h can only end the path sooner. Conversely,
on an assignment giving just the displayed readings, the
changed body follows them. At a routed application all
earlier split choices are already prescribed. At a repeat
they and the name's own previous choice are unchanged.
This can be proved on the normalized old trees before
pruning by substituting the indicated functions on the
old locals. The substitution takes effect also in copies
of one written use. The same proof works at each separate
truncation of the common tree.

## 5. The template search

Make one test at each reached node of each represented
tree. Prescribe the earlier projections on its path and
give that node H. At a successful endpoint also make a
test prescribing all projections up to the endpoint.
Unspecified values are D, except that h always has H
inside. A b endpoint adds no test. A represented input
with no tests cannot cover a nonempty list. A line
parameter occurs only once in the tree, although its
name may occur in many tests and in the syntax in many
places.

The altered witness meets every template test and the
extra test. On each old inside row the implementations
dominate one of the new tests on its input. Before, they
dominate all the required entries. Consequently every
ordinary solution of this template reconstructs an
ordinary solution, with no reliance on the extra test
in the reverse direction.

All choices are finite at a cut. One can guess the lines,
the split and endpoint data, and the indicated parameters.
Line lengths are bounded by the number of old variables.
Directly try the implementations described above and
check domination. Equivalently for a fixed template,
guess promises of D, H or projection inside on each old
row, requiring domination, and promises of the before
directions on the corresponding dark assignments. Check
their simultaneous implementability **per parameter**
by [inside synthesis](cuts.md), with fresh ground holes.
A hit means hit on all holes b. A direction requires
p on putting p just at its index. On the dark inputs with
quiet old variables this forces the actual projection.
Restoring g therefore still gives the projection.
Implementations are simultaneous, never recursive.
This finite test also allows harmless extra templates.

Compare templates at equal finite data, including Q,
the represented inputs, all split and unused parameters
and their before vectors, which branches each input reads,
and all endpoint kinds. Compare each corresponding line
by ordered subsequence. Label a letter by its before
vector and the inputs reading it. All alphabets are
finite. Earlier must embed in later. This is a well-quasi-order
by [the finite tree argument](orders.md#4-comparing-two-templates-and-stopping)
or the word case and finite products.

A later witness then gives an earlier witness of no
greater price. Keep the fixed parameters, rename matched
letters and put I at every unmatched letter. This can
only improve a before miss and respects the extra test.
For each earlier inside test use the corresponding later
test at the matched name, split or endpoint. All extra
preceding letters now pass, and all matched predecessors
are present in order. This proves the comparison for
arbitrary later witnesses satisfying the extra test.


**Search.** Start with the given list. At the start and
after a global step, guess a covering template unless
only inside rows remain. Prune when an earlier template
on the branch embeds in the current one. At the template
take local splits and remove unanimous projections while
possible. Use the inside decision when Q becomes empty.
If a nonempty list remains after these reductions choose
one ordinary global step and start again on every child.
Unconstrained arguments can use b. Every local reduction
decreases the number of rows or, with that number fixed,
the number of locals. Global steps are therefore needed
between successive templates. The finitely branching
exploration is finite by the comparison just proved.

For completeness use any extra-test witness at the
start. At a template use a least-price one. Local
reductions can reuse or shorten it, and one may minimize
again before a global step. Section 2 supplies the
moves with strictly cheaper witnesses satisfying the
extra test. Sections 3–4 then supply covering templates
without increasing price. Thus along this descent the
minimum prices at templates **strictly decrease**.
An embedding would give an earlier extra-test witness of
smaller price than its minimum. This excludes pruning
on the indicated descent. Soundness uses ordinary
reconstruction and ordinary sufficient moves throughout.

**Extracting the bound.** On failure use zero. On success
print a witness, expand all implementations including
the packing, normalize and apply the pure convention
if required. If its ground-head height is h and K ≥ 1
bounds the total number of tests at any original move
for one row, `n Kʰ` suffices on the original n requests
by the [single-source argument](tokens.md). This counts
all rows, hence the simultaneous local returns. Take the
finite maximum over the lists to which the proof applies
in [preparation](rows.md#3-removing-nesting-from-the-input).
If some required list is outside the hypotheses this
argument gives no general decision for that instance.


## 6. Example and controls

The [three tests excluding common unary replacement](anchor.md#6-three-requests)
satisfy this criterion. Use L,R for left and right, Z for unary
miss, D for binary miss and K for a unary constant. At each
request the body `y c` receives a different supply for each of
its two parameters.

| y applied to u | c applied to f,h |
|---|---|
| `u L Z` | `g (λx.f x b)` |
| `u D I` | `g h` |
| `u L (K (u R I))` | `h (g (λx.f b x))` |

All three give g I. The erased third tuple dominates each
other erased tuple **inside**. For c this follows since
the other two erase to the constant at b. For y the first
comparison follows from Z being least. For the second, an
inside callback hitting at D,I is either constant at p or
starts with h and reaches p by iterating h. A binary slot
on that path would meet D. Thus it still hits at R,I,
and at L with h constant at that hit. This proves the
comparison. A separating query would have to select both
holes on the third dark tuple by monotonicity. A dark term
on two free ground holes can only give b or one hole.

From the repository root using Python 3.9.6 run

```sh
python3 -B experiments/closed_children_overnight/j_five/forks.py
```

The [program](forks.py) checks the example including the upper
bound on all 24 inside callback values. On the [joint
catalogue](catalogue.md) it computes 230 pairs of ordinary
and pruned head tests and checks 16,500 met continuations
for inheritance. It also checks a nested split with a
partial choice in a proper region. One old unary letter is
used on all three branches. Of 1,536 assignments across
two endpoints, 744 old hits survive, 56 misses become hits
and 736 stay misses. It checks the template tests and their
coverage, 384 typed inside evaluations and 384 tests of
inserting extra passes. The checks do not implement the
unbounded search or prove termination.
