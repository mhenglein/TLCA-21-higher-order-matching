# Order-five search with conjunctive inside tests

**Draft ordinary decision theorem.** Consider simultaneous ground
requests at `J = λg. g (λx. x)` as in the [order-five reduction](rows.md).
One can decide them under the finite test of section 1. This
does **not** bound the number of local returns in advance. A call
can double the size of the list sent to the same child at every
step. [The earlier one-row condition](occurrences.md#4-a-decidable-class-of-repeated-calls)
can fail already on that example.

The route is to mark one head for each original request, sort
the intervening calls into runs using a local exchange law and
test the resulting finite number of words by automata. A local
variable bound many calls earlier can be used at any time in the
original solution. The proof must account for the order of those
queries, shared subterms of the reduction, and copies made by β.
The condition is on the **supplied data**, not on proposed
solutions. Section 7 isolates what it leaves open.

## 1. The condition

Use one atom o of order one, long forms modulo αβη and the
[before and inside levels](rows.md#1-terms-and-levels).
The goal at ground type is `g I` before, p inside. A spare
b never hits. A global is a leading parameter of the unknown
whose solution we seek. Its order is at most four. A local
is bound below the leading lambdas of the solution. Its order
is at most two. Let t range over the n original requests for
this unknown, possibly at different levels. For each t, choose
representatives of its global values and **erase** g to `λf.b`
or p to b. At the inside level we may eliminate g first. Call
the resulting supplies dark.

Consider a global a at t with dark supply

```text
y = λc₁ ... cₘ. E
```

in long normal form. E starts with b or with some cᵢ.
In the former case the supply is constantly b and requires no
condition. Call the latter case productive. Applying a productive
supply to arguments all constantly returning the same z yields z.

For each productive supply require a **fixed conjunction**.
There must be a finite list Q of pairs (i,d) with d a full
tuple of inside inputs for cᵢ such that for **all** denotable
inside arguments M₁,...,Mₘ,

```text
y M₁ ... Mₘ hits   iff   Mᵢ d hits for every (i,d) in Q.
```

Every entry of d is a projection or a constant b or p, including
the ground cases. Allow any number of p entries. The same list
must work for all these arguments without consulting their
values. Test this effectively with the [finite value lists](rows.md#2-computing-the-finite-data).
For example take all tests passed by every successful tuple
and check the reverse implication on every tuple. Only the
erased **inside** applications require this form. We impose
no such condition before or on the unerased source.

The claim is for each list satisfying the condition, with
arbitrary repetitions of the unknown and arbitrary duplication
of its own parameters. For a general nested input one may use
the [finite disjunction of lists](rows.md#3-removing-nesting-from-the-input).
To rule out the input one needs to exclude every disjunct.
A failed condition on a surviving list gives no negative answer.
For explicit simultaneous tests with fixed supplies use those
supplies directly. The [product at J](../../../research/fixed_target/child.md#many-tests-one-equation)
packages these tests with a common substitution.

## 2. Mark one syntactic site per request

Use a spare for the search. For a closed pure answer also
require pure inhabitation of the unknown type. This suffices.
After abstracting the leading parameters, all remaining uses
of a spare in a long body are ground. Replace them by any
fixed pure ground inhabitant in the leading context, with
renaming to avoid capture. This only improves the hits.
[The input conventions](rows.md#1-terms-and-levels) deal with
additional names, atoms and arbitrary well-typed substitutions.
If n = 0 this inhabitation check, or the spare, settles the list.

For n > 0, give each request t exactly one mark at a **written
application** of a global in the candidate ground body. Include
applications of arity zero. Several marks may have the same
site. On evaluating for t use the original supply of that head
at its marked site and dark supplies at every other global site.
On an erased evaluation use the dark supplies everywhere.

This decorated test is equivalent to the original. In a
successful original evaluation tag every free g or p in the
supplies by the syntactic site at which the supply is inserted.
For a before request the result in long form is a tagged g on
identity. For an inside request the result is a tagged p.
Forgetting tags preserves long normal forms. Mark its site
and erase every other site in the conversion. Even if the
marked site was copied, the hit is preserved. In the reverse
direction restore all other supplies, which can only improve
a hit. Marks are choices for checking one common term and
are not new operations of the solution.

Call a node active if the subtree rooted there contains a mark.
Nodes are ground heads. Edges to argument bodies cross their
leading lambdas. An active path for t is the path from the
root to its mark. In the search, an **original** row follows
this path at its own level, keeping its old locals, all
projections or misses. An **auxiliary** row always works
inside with all globals dark. Its local entries are ordinary
inside values and **may include several hits**. These extra
hits make it possible to use the conjunction literally.

Here are the rules on an active node.

* At a local, a miss is forbidden. A hit discharges the row.
  A projection selects the corresponding child. Every original
  row must go to the child containing its mark.
* At an unmarked global for t, use one of the finite
  [single-source moves](tokens.md#2-a-smaller-kind-of-move)
  for the original row t on the dark supply. Its one
  continuation must enter the child containing the mark of t.
  It appends only projections or misses. Its fresh returns
  become auxiliary rows. At the mark itself use a sufficient
  move on the original supply with only fresh returns, ending
  the original row. For a first-order global use its projection
  or hit directly, with a miss forbidden. A ground global
  can only succeed by a hit.
* For an auxiliary row of color t at a global use the dark
  supply at t, even at a mark. A constantly b supply rejects
  this row. Otherwise send the tests Q of section 1, keeping
  **all** its older local entries unchanged and appending d
  in child i. For first-order globals one may simply use the
  projection rule.

These rules are exact for the decorated term. At an original
row the source lives only at the mark. Apply the
[tagging proof for one move](tokens.md#3-why-these-moves-suffice)
to the actual arguments after the site-specific substitutions.
At the mark itself none of the arguments has any source.
Away from it only the child containing that mark can give
a continuation. The return tests erase the arguments, which
means using dark supplies throughout. The proof only needs
the arguments to be denotable at the indicated level, so the
different assignments to even two sites of the same global
are allowed. Conversely a satisfied test on an erased child
suffices by monotonicity. For auxiliary rows the equivalence
in section 1 applies directly, with the local entries
substituted. At a local the claim follows by application
of a projection or constant. As usual pool *all* demands
at each child. An inactive child needs only an inside
solution and can use the [cut test](cuts.md#2-a-finite-obstruction).
The term for it sees the same parameters as any other term
at its position.

## 3. Sort a path between exceptional nodes

Retain as events the following active nodes.

1. A marked site.
2. A head with two or more active children.
3. On each root-to-mark path, for each t among **all** n
   colors, the first globally unmarked global head whose
   dark supply at t is constantly b, if any.

Count a node satisfying multiple conditions just once.
Every leaf of the active tree is marked, so there are at most
n leaves and n−1 branching nodes. The number of events is at
most `n² + 2n − 1`. Each intervening run, including the
initial run, consists of heads with exactly one active child.
Each run ends just before one event and may be empty.

**Exchange law.** Suppose a local x in a run has its single
active child at j, with head a global a in the same run.
Write the other arguments of x as U, with the j slot left
open. Transform

```text
x U[ a (λf₁.M₁) ... (λfₘ.Mₘ) ]
   to
a (λf₁. x U[M₁]) ... (λfₘ. x U[Mₘ]).
```

Here fᵢ denotes the entire block of bound locals, possibly
empty. The brackets denote one argument position of x.
All other U arguments have ground type and are copied
unchanged. Rename the fᵢ fresh. No mark is copied, since
these other arguments are inactive. All expressions have
the original types.

Fix a color t. If a is productive there, compare for any
assignment of denotable values to the older locals at the
current or later level. If x projects to j the results
coincide. If x projects elsewhere or is constant, all new
arguments of a are constantly the old answer. Productivity
then gives that answer. The low-type value description
and [substitution property](rows.md#1-terms-and-levels)
justify this comparison under the enclosing binders.
If a is unproductive at t, a previous event on this path
already returns b independently of this whole subtree at
t. Indeed the first such globally unmarked head was retained.
The event stays in place. Thus the decorated evaluation for
t at the root is preserved also in this case. The argument
covers erased evaluations too.

Repeated adjacent exchanges terminate, by the number of
local-before-global inversions on the active runs. The
marks and events are preserved, and no new active path
is created. It follows that each run can consist of a
**word of global calls followed by a chain of local queries**.
The copied terms in the inactive children are unrestricted.
The exchange is about existence of a term. It need not
preserve a previous choice of moves.

## 4. A chain of local queries needs only a set of positions

Fix such a chain, its entering list and the nonempty group
of original rows whose paths cross it. All those rows must
take the same projection at each queried local. A local
with this property has a uniquely specified continuing
branch. We can omit duplicate queries. After the first,
every remaining row has that projection there.

Guess a set K of distinct local columns to query, with
their continuing branches as above. For J contained in K
let R(J) be the entering list restricted to rows with the
specified projections at **all** columns of J. A query i
outside J but in K is enabled at J if

* no row in R(J) misses at i, and
* for each other projection at i, the sublist of R(J)
  taking it has an inside solution.

Only auxiliary rows occur in these latter lists. The
variables have not changed. In particular enabledness
persists on enlarging J while leaving i out, since every
tested sublist can only shrink.

**Exact order test.** There is an executable order of K
if and only if for each proper subset J of K some i in
K outside J is enabled at J. In one direction take the
first query of an executable order not belonging to J.
Every earlier query is in J, so persistence applies.
In the other direction extend any executed prefix until
all of K is used. This takes finitely many steps. The
sides can be filled by the stipulated inside solutions,
and exactly R(K) reaches the event. This includes K empty.

## 5. A finite automaton for the whole question

Guess one of finitely many ordered trees of events with
the marks distributed once each. Each has one incoming
run, the root event included. Every non-root event lies
under one specified active child of its preceding event.
The mark sets fix the active original rows on all these
edges. Guess the head of each event, all relevant child
indices, and the moves of the original rows there.
At a local event specify its arity and mark **one**
earlier local column for it. Projection and hit rules
apply as usual. We may allow extra events up to the
bound, since actual syntax with these data still suffices.

Encode the finitely many incoming runs as words in a
fixed traversal with delimiters and event letters.
A global call letter records the head, its active child
and one move for each original row present. The possible
letters are finite. Each letter gives the block of locals
on passing to each child. For each run add tracks on its
ancestor blocks and its own blocks to describe the set K
of section 4 and the indicated projections. A local event's
chosen column also has one track marking its position and
coordinate. All these tracks are finite in number. Require
each reference to use a column actually in scope and
of the indicated arity. For an event with different
children the applicable block is the one for the child
taken on that path. These checks are regular since the
tree of runs and their order are fixed.

Here are details of the verification on such strings.
They also specify how to avoid storing even the list at
one cut.

1. For a specified event, end of run, or position and
   child on a run, follow its root path, ignoring unrelated
   parts of the string. The latter can be padded with
   empty column blocks. Recognize **one** row there.
   Start in some original row. At an original move choose
   a test in the specified child. Write its entries in
   the corresponding block. A fresh return switches to
   auxiliary status at that color. From then on follow
   one of the prescribed tests Q and append that block.
   No older entry ever changes. At a query chain passed
   on the way, require the projections on its K, and at
   an earlier local event require the specified branch.
   These are comparisons on marked entries of the row
   track. The row's finite control is just its index and
   status, with the choices needed to follow a fixed
   path. The earlier comparisons may be made where the
   entries are written because the whole path to this cut
   is specified. This recognizes precisely the list at the
   cut by a synchronized automaton.
2. Check that every original path has its stated moves
   and local projections, and that no reached row has
   a forbidden move. An offending row at a marked position
   is witnessed by one such history. At a local event a
   hit needs no child. For each inactive child, use
   [regularity of inside cuts](cuts.md#3-the-rows-need-no-second-order-encoding).
   It suffices to exclude a marked position and child
   where this test fails. Original paths never go into
   inactive children. A failure due to a reached
   unproductive global must be checked even at arity zero.
3. For each K check section 4. A track selects J and
   a mark chooses i. Filter the entering row relation
   by agreement with J. Test for a miss at i and use
   the same inside decision for each off-branch filtered
   by a projection at i. Thus enabledness is regular.
   Universal quantification over J and existential
   quantification of i are complement and projection
   operations. Require the designated original rows
   to agree with K independently of this check.

All operations are effective on finite automata as described
in [the cut proof](cuts.md#3-the-rows-need-no-second-order-encoding).
In particular the automaton for a bad cut is first built
with the indicated path endpoint marked. The mark is then
projected away. This never guesses an arbitrary set of rows.
Check emptiness by graph reachability in the resulting finite
machine, for each finite choice of the event tree.

**Soundness.** An accepted finite string prints the indicated
global calls, event heads and some order for each K given by
section 4. Attach the inside solutions in all remaining
positions, with a spare allowed. Section 2 proves every
decorated hit from the leaves up. Restore the erased supplies,
remove marks and, if needed, replace the spare as in section 2.

**Completeness.** Mark a successful term and sort it by
section 3. Use the exact moves of section 2 on this sorted
term. The actual local chains, omitting repetitions, pass
section 4. Every prescribed auxiliary test is met, including
those in inactive children. This supplies a word accepted
by one of the automata. Thus failure of all the finite
checks rules out a solution under section 1.

## 6. A call outside the previous criterion

Use the types and notation

```text
P = o → o → o             S = o → o              order 2
C = P → S → o                                     order 3
Y = C → o                                         order 4
X : Y → ((o → o) → o) → o                         order 5
L,R = the two projections of P
D = λx y.b      I = λx.x      K z = λx.z.
```

Give a global of type Y this dark supply.

```text
A c = c D (K (c L I)).
```

Inside, A c hits exactly if **both** `c L I` and `c D (K p)`
hit. If the first fails, the whole application has the value
of `c D (K b)`, which is below `c L I`. If the first succeeds
the second test is the application itself. More generally this
argument works for any two calls where failure of the inner
call reduces the outer one to a call below the inner one.

No single inside test suffices. Since `λf v.v p` succeeds, a
necessary test must give v either K p or I. The former would
also accept `λf v.v b`, which fails A. At v = I, success of
`λf v.v (f p b)` requires giving f either K of K p or L.
Either would accept `λf v.f p b`, which also fails A.
After k repeated auxiliary moves along the only child, the
two tests prescribe all `2^k` sequences of the two blocks.
The entries D and L compare in the opposite direction to
K p and I, so the block strings are pairwise incomparable
under pointwise inside dominance.

Before, try `c f v = v (f (g I) b)`. This makes A hit, but
the only continuation on projections or misses that c meets
is at L,I. The term `λf v.f (g I) b` meets that continuation
and fails A. Thus an additional return is necessary in the
[previous move criterion](occurrences.md#4-a-decidable-class-of-repeated-calls).
There is only one child so it must be protected. Even when
A is a dark supply for an original before row, the present
condition accepts A. This example concerns the **scope of
the test** and the size of the generated lists. It makes
no lower-bound claim about smallest solutions.

## 7. The precise remaining restriction

Here is a dark supply of the same type which fails section 1.

```text
B c = c L (λz. c R (K z)).
c₁ f v = f p b           c₂ f v = f (v p) (v b)
c₃ f v = f (v p) b
```

Inside, B accepts c₁ and c₂ and rejects c₃. Every individual
test passed by both c₁ and c₂ is passed by c₃. Either the
binary input is constantly p or it is L with the unary
input I or K p. Thus no fixed conjunction is exact. This is
a failure of a hypothesis, not an undecidability argument.

The exchange law and the bound on events never used the
conjunction. It enters when the automaton must recognize
**one history** without guessing conflicting choices for
other histories. More generally we can decide existence of
proofs using a given finite bound on the number of states
carried by an auxiliary row. At a global letter prescribe
for each color and state a sufficient list of ordinary
positive inside tests and a next state for each test.
Such lists can be computed by the same finite implication
check as in [the search](sparse.md#2-the-finite-menu), now
keeping all earlier local entries. At a fresh return from
an original row specify an initial state. A forbidden
prescription is allowed only for an unreachable pair.
Use the same prescription at that letter for all histories
with the same pair. Keep the state through local heads.
Only the finite alphabet and the state in step 1 of section 5
change. Duplicate rows with different states can be kept.

Any finite successful term in sorted form allows some
finite bound. Use, for instance, different states for
all auxiliary histories of its finite derivation, taking
all actual positive tests at each step. Hence a computable
sufficient state bound would give a decision for general
order five at J. No such bound is proved here. The example
B refutes only the fixed-conjunction criterion. It does
not refute every method with a finite number of states.

## 8. Checks

From the root use

```sh
python3 -B experiments/closed_children_overnight/j_five/cuts.py
python3 -B experiments/closed_children_overnight/j_five/segments.py
```

[The second script](segments.py) evaluates A and B on all
24 inside and 45 before classes of C from [the table check](rows.py).
For A exactly four inside arguments succeed and satisfy all
common tests. No one test suffices. For B twelve succeed and
eighteen meet every common test. The script checks the before
failure of the single-continuation test for A too. It compares
both sides of 144 exchanges at A, B and a constant failure.
The two productive heads give no disagreement. The constant
failure gives 24, showing why we retained exceptional events.
The typed examples use a long normalizer and a three-value
evaluator.

For three binary columns, an original row always taking the
first projection and subsets of eight auxiliary rows the script
tests every K against direct ordering. It uses the recursive
split check on one side and partial assignments on the other.
The two methods agree on all 2,048 cases, of which 1,136 are
executable. Python 3.9.6, no packages. These are bounded
controls. No implementation of the full automata or Lean
verification is claimed.
