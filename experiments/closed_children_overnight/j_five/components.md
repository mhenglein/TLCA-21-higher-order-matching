# Different requirements at the same arm

**Draft sufficient bound on simultaneous local returns.**
At J with at most two different before erasures, the
[simultaneous comparison](simultaneous.md) can keep
several different sets of earlier requirements at one
arm. It can use an earlier branching choice on U and
need nothing at all on V, although both reach the same
arm. More generally section 2 gives a finite test.
The only comparisons that must pass the inheritance
test are those on cycles of a second graph.

Here is one consequence on a prepared list. There may
be arbitrarily many inside inputs. At each remaining
application impose these conditions on named paths
(defined below).

* Except at one distinguished input U, every nonempty
  named prefix gives a hit with bottom siblings and p
  at its end, b elsewhere.
* At U, along any one named path, the nonempty prefixes
  with p at the end and b elsewhere give hits on
  **exactly the same siblings**. Compare on all
  denotable siblings at U. The path need only be named
  on some siblings.

Then there is a computable sufficient bound. The same
U is used for the whole list. There is no condition on
how many times the arguments are used, no agreement
of path orders across inputs and no bound on how many
older choices are needed at U. The example in section 5
has a requirement at U missing at V.

This is ordinary mathematics for [issue 9](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/9)
using the linked arguments. The [checks](components.py)
are local. No independent review or Lean verification.
A bound for all order-five lists at J remains open here.

## 1. Data

Use one atom o with order one, arrow order
`max(1 + domain order, range order)`, αβη equality,
simultaneous substitution avoiding capture and long
normal forms. Write `S = o → o`, `I = λz:o.z`,
`g : S → o`. The target `J = λg.g I` has order four.
At unknown order through five use
[finite preparation](rows.md#3-removing-nesting-from-the-input),
including nesting and repetition, and the
[open and pure conventions](uniform.md#1-scope-and-the-spare).

A prepared list asks for one ground term over its
parameters (globals) and spare b. It cannot use g or
the inside pin p directly. Supply the globals over
b,g on each of q before inputs with goal g I and over
b,p on each of r inside inputs with goal p. Erase g
to `λv.b` and p to b. Group before inputs by identical
erased long tuples up to α. Use [restart](retry.md)
on fewer than two classes. On two classes A,B use
[the union argument](union_probe.md) if no ground
query over the globals, b and two holes can select
opposite holes on the two erasures. Call initial inside
indices t,t′ **compatible** if no such query separates
their erasures. This is a decidable pair test using
[query synthesis](cuts.md#1-a-fixed-finite-family-of-global-tests)
based on the projection result using Padovani's
cellularization. We do not assume transitivity.

Follow exactly [the preliminary alternatives](simultaneous.md#1-setting-and-reductions)
and take [the same records](simultaneous.md#2-the-finite-test)
R with their choices of filters. Require a successful
alternative for each before case, checking the edited
heads in that alternative too. To recall the data,

* At a remaining head `Y_s(c)` the active callback c
  binds slots of type `oᵏ → o`. The other arguments s
  are its siblings. Each branching slot (k ≥ 2) is
  in c and has two opposed quiet projections first
  used under g. Their arms are named by A,B. The
  words W of first readings up to g use only unary
  slots transmitting on both quiet tuples.
* At each t take a path ρₜ of distinct positive-arity
  slots with specified arms, or absence. Write `Bπ(z)`
  for the callback following π to z with b on the
  other arms. A path is **named** on s if
  `Y_s(Bπ(z)) = z` for a fresh ground z. Require a
  present path named on some denotable siblings there.
  At compatible indices require prefixes of one list.
* Give each transmitting unary a vertex and each
  quiet arm of a branching slot its own vertex.
  Use identity filters, or the finite choices in
  that record construction. Shorten each path just
  before the first letter with no vertex or failing
  its filter at that index. Let Sᵥ contain the t
  retaining v. Write πₜᵥ for the prefix through v,
  inclusive. Draw edges for successive vertices of
  each shortened path and of **both W words**.
  Write Anc(v) for all predecessors by paths of
  zero or more edges.
* On actual ordinary rows (descendants of a t), use
  the longest named reading at each t after the
  preliminary term. Use the [tag calculation](simultaneous.md#3-facts-needed-at-a-vertex).
  A tag through v is an older written branching
  variable used on that named probe of the siblings.
  It must project in its recorded direction on every
  such reading. Its use persists to longer prefixes.
  When two compatible indices reach v, the prefix
  there, tags and directions agree. This uses the
  invariant that older projections agree wherever
  both project at compatible indices.

Only the first three items are used to specify R.
Neither actual rows nor tags are enumerated in that
finite test.

## 2. Two finite relations

At v split Sᵥ into the connected components G of the
undirected compatibility graph **on Sᵥ**. A coordinate
is `a = (R,v,G)`. There is none for empty Sᵥ.
Write v(a), G(a) for its vertex and set of indices,
and π(t,a) for πₜᵥ when t belongs to G. Actual tags and
directions are common on G by following the edges.

**Inheritance.** Within R put a link a ⇝ c when
G(a) and G(c) share a t with the following property
for all denotable siblings s at that t.

```text
Y_s(Bπ(t,c)(p)) = p   implies   Y_s(Bπ(t,a)(p)) = p .                (1)
```

Use the reflexive transitive closure, written a ⪯ c.
Declare a empty of requirements if for some t in G(a)

```text
Y_bottom(Bπ(t,a)(p)) = p                                           (2)
```

with all siblings constantly b. Also declare a empty
if a ⪯ c and c passes (2). These are finite tests on
[inside tables](rows.md#2-computing-the-finite-data).
For (1) one can test the two actual callbacks on
representatives of each denotable tuple. In particular
an earlier prefix gives a link to a later prefix on
the same path by monotonicity.

**Dependencies of a comparison.** Now use all records
together. For c put

```text
A(c) = { a in the same R | v(a) in Anc(v(c)) } .
```

For each a in A(c) that is not declared empty, draw
the following arrows. Keep their witness a.

* Draw `c → f` for **every** coordinate f at a
  branching arm, in any record, with G(a) ⊆ G(f).
* Mark this arrow if a ⪯ c fails.

Keep a mark even if a different witness gives the
same arrow without a mark. The graph permits many
more dependencies than will occur in an actual
history.

**Finite criterion.** Require a choice of the
preliminary alternatives and filters such that **no
directed cycle contains a marked arrow**. Equivalently
every marked arrow goes between different strongly
connected components. A strongly connected component
is a maximal set of vertices mutually reachable in
the graph. The graph of these components has no
directed cycle between different components. All
choices may be made by finite search.

For the consequence stated at the beginning, any a
contributing an arrow must contain U. The target f
then contains U too. Thus on a cycle the source c
also contains U. In that record the prefixes for
a,c are nonempty prefixes of the one path at U.
The second hypothesis gives (1) at U, so no arrow
on this cycle is marked.

## 3. Why the comparison works

Use a numbered event (j,c) at each coordinate c of
step j. A branching label has the same two disjoint
supports and expression P as in the
[earlier rule](simultaneous.md#data-from-earlier-steps).
P selects by class on the dark quiet assignments.
Instead of one event on a whole nonempty arm, keep
one per component of its support. On ordinary rows
of t in that component, the facts of the certificate
of its event suffice for P to select that arm.
A written variable given this label projects only
on the indicated supports and then satisfies the
corresponding certificate. The support of a label
stays fixed even as rows disappear.

At a step j take for each coordinate a the parents
Q(j,a) given by its tags. For a tag x take the event
of x's label in the required direction **covering
G(a)**. There is just one such component. In fact
every t in G(a) names this prefix using x, hence is
in that support of x's label. The paths witnessing
connectedness of G(a) remain in the larger support,
with unchanged compatibility edges.

These are the two properties of the parents needed
for the proof.

1. Q(j,a) is empty on coordinates declared empty.
2. If a ⪯ c then Q(j,a) ⊆ Q(j,c).

For the second property it suffices to check a
single link at a common t. Use **one** actual
ordinary row with the longest named reading at t.
It names both prefixes. If x is used at a and
missing from the tags at c, replace its value
in the siblings by D (constant b). At a this
changes the result on the probe with p to b.
At c the result remains p. Indeed with x tagged
by a fresh unary the open probe reduces to a
word of tags ending at its name. Setting this
tag to constant b cuts the word if present,
and leaves it unchanged otherwise. Substituting
p for the endpoint commutes with the reduction.
The changed tuple of siblings is denotable, in
contradiction with (1). Thus x is used at c
in the same direction. The event is identical
since both components in question use the
component of x's support containing t. This
proves property 2 by transitivity. For (2),
the same change would have to preserve p by
comparison with bottom. Hence no tag is used.
Apply property 2 to finish property 1.

Let D(j,a) be the union of the certificates of Q(j,a).
For steps i,j with the same R define

```text
i ≤[v] j  iff  i is earlier and retained, and
             D(i,a) ⊆ D(j,a) at every a with v(a) in Anc(v) in R.

K(j,c) = D(j,c) ∪ {(j,c)} ∪ {(i,c) | i ≤[v(c)] j} .                   (3)
```

The comparison is **at a vertex**. Use it even
if that vertex has no coordinate, for example
on a shift. It tests all components at all
predecessors and at that vertex itself. Each K
is a certificate. If an event belongs to it then
the whole certificate of that event is included.
For an inherited event use induction on the older
parents. For a replayed event use the inclusion
at c itself and transitivity of all the inclusions
in the comparison. All events in K(j,c) have
supports containing G(c).

**Use of the facts.** Keep the
[same keys and joint calls](simultaneous.md#where-the-facts-come-from).
The key names labels and directions at all unshortened
prefixes, per t. From t and the label one knows which
event to test. Save a block Fⱼ at the first placement
of a key. The fact of (j,c) is the recorded projection
of Fⱼ at v(c). Different events may use the same
physical fact. On an ordinary row at t in G(c),
D(j,c) guarantees that Fⱼ pays the path through v(c).
Here and below a set of facts is used by requiring
them all. Indeed every tag through that vertex on
this index is paid. Each earlier prefix on this
path has its tags included. The joint placement
test therefore gives passage to the vertex or a
hit on the way. This argument also covers reusing
the same key on a later, shorter reading.

Use exactly the [fresh comparisons](simultaneous.md#5-replaying-the-checks)
with (3) giving the list of old blocks whose
diagonals to replay at each vertex v. In particular
the **same** list runs on every component there.
For an ordinary row surviving to v take its own
coordinate c. D(j,c) holds since its tags projected.
For every replay i, D(i,c) holds too. Thus Fᵢ pays
the path through v on this row. If it stopped
earlier on the path its diagonal already won,
since `i ≤[v] j` implies `i ≤[u] j` at every u in
Anc(v). At v it now hits or projects as required.
Consequently every promised written projection
establishes all of K(j,c). Quiet passage, stops
from fresh disagreements, and shifts work exactly
as in that comparison. In particular along either
W the earlier positions replay any block tested
later on the word. This uses the W edges even at
vertices with empty ordinary support.

At one branching slot look up the pair of supports
as before. An older label with these supports can
be used if **each** of its events belongs to K
of the corresponding new coordinate. Matching
components is canonical since the two support
sets and the compatibility graph determine them.
Transitivity of the certificates supplies every
required fact. Otherwise make a label from the
current Fⱼ slot, using its events on all components.
No label is needed on two empty arms. Look up
only in earlier retained steps. Retain the step
and all its events if some new label is made.
Keep joint placements by key even when the
step makes no new label.

## 4. Termination

Order events by membership in the later certificate,
including equality. We prove that every infinite
sequence of events in any one history has a good
pair, an earlier member of the sequence below a
later member. This is the well-quasi-order property.

Use induction on the strongly connected components
of the **second** graph, starting at sinks. Consider
events with coordinate in one component C, assuming
the result for components reached strictly below C.
For an owner (j,c) in C collect **all** the parents
in Q(j,a) for a in A(c). Each parent has a coordinate
f at the target of the arrow witnessed by a.
There are two possibilities.

* If f is outside C these parents range over a
  well-quasi-order by induction and finite union.
* If f is in C the arrow has no mark. Thus a ⪯ c,
  so the parent belongs to Q(j,c). It is below the
  owner and has a strictly smaller event number.

Suppose there were a bad sequence in C. Use the
[minimal bad sequence argument](simultaneous.md#6-the-bound)
of Nash-Williams. Choose each next event of least
number allowing a bad continuation in C. All
internal parents collected from these owners are
well-quasi-ordered. Otherwise in a bad sequence
of them pass to increasing owner positions. Each
owner has only finitely many parents. Replace the
tail starting at the first of those owners by the
bad parent sequence. No preceding event is below
a new one since then it would be below its owner.
This gives a smaller choice at the first changed
position, a contradiction. Including the external
parents preserves the well-quasi-order by the
first case.

Now pass to a subsequence with increasing step
numbers and the same coordinate c. Use the finite
product of the finite-set orders on these parents,
indexed by A(c). A set precedes another when each
of its members is below some member of the other.
[Both closure facts](simultaneous.md#6-the-bound)
hold for well-quasi-orders. A good pair i,j in
this product gives D(i,a) ⊆ D(j,a) throughout A(c),
so (3) puts (i,c) below (j,c). This contradiction
finishes the induction.

If there were infinitely many retained steps,
pick one new label from each and pass to fixed
supports. Each has the same finite list of
components, of length at most r. A good pair in
the product of the event orders would have let
the earlier label replace the later one. Thus
the history is finite.

**Algorithm for a bound.** Generate the tree in
[the simultaneous calculation](simultaneous.md#6-the-bound)
with the following changes. Use coordinates in
place of vertices for events. Allow arbitrary
sets of earlier retained branching events as
parents, with containing support and properties
1 and 2 above. Apply (3) at all vertices. Use
the component lookup when retaining one or more
new labels of this step, at most one per branching
slot. The proof used just these restrictions. The
tree is finitely branching without an infinite
path. Enumeration returns its maximum depth H.

With N bounding the number of records and m the
slots per callback, both at least one, take
`L = mH` and `d = 2 + N · 2^(2r(m+1)L)` as
before. The count of keys has not increased.
The choices of component follow from the label
and index. Use [bounded promotion](promote.md#6-termination-and-scope)
with d full blocks. The comparison expressions
use boundedly many full slots, plus the unary
proxies as before. On acceptance print a witness
or search for one after this positive decision.
Expand it, fill the spare as necessary and take
its long form of ground-head height h. With M ≥ 1
a bound on children per row in the original
[single-source system](tokens.md), use `(q + r) M^h`
on acceptance and zero otherwise. Take maxima
over the finite preparation choices and sums
for lists held simultaneously. This bounds some
successful derivation whenever the input has one.

## 5. One requirement on a shared arm

Put `P = o → o → o`, `C = P → S → S → o`. Use
L,R for the two binary projections in this example.
Write D for the constant miss at b at the required
arity, H for constant p, and `K z = λ_.z`. Take

```text
y : C → P → o
e : P → S → S → P → S → S → o
b : o .
```

These have orders four, three and one. Use the following
supplies, with the spare unchanged.

| Request | y c d | e x s t h u v |
|---|---|---|
| A | `c L (λz.d z b) I` | `g (λz.u (v (s (t (h (x z b) b)))))` |
| B | `c R I I` | `g (λz.u (v (s (t (h b (x b z))))))` |
| U | `c D (K (d (c L I D) b)) D` | `s (u (h (x p b) b))` |
| V | `c D D (K (c L D I))` | `v (h (t (x p b)) b)` |
| T | `c R D D` | `h p (x p p)` |

Consider the order-five term obtained by abstraction
over the three parameters in

```text
y (λx s t. y (λh u v. e x s t h u v) x) L .
```

At A,B the selected quiet tuples in both calls are
(L,I,I) and (R,I,I), with empty W. Call the slots f,u,v
at either application, by position. The longest named
paths in both calls are

```text
U      u  (f,left)
V      v  (f,left)
T         (f,right) .
```

For instance on U first s cuts the first application
when x is D. In the continuation x is L and s is I.
The next application can now use x in its sibling.
Inside it u cuts on the first test and h selects left
on the next. Moving s inside that u in the supply of
e would fail. It would ask for x on the first test
before the restart at s. The order of these uses matters.

**All records.** At U the only possible nonempty named
paths are the two nonempty prefixes displayed, with
d at L. Both callbacks ending at p hit precisely when
`d p b = p`. This includes d at H. At V the displayed
nonempty prefixes hit even with d missed. At T only
the right arm can be named, with no dependence on d.
These assertions follow by the first miss at any
other choice, using d in {D,H,L,R}. A constant H
can give a hit without returning a fresh name.
The only branching slot at any head is f at y.
Editing it away removes all branching, and the
sibling binds only ground variables. Thus the
two hypotheses at the start apply to all remaining
cases, with identity filters.

**At the second shared arm.** U and V can be
separated on their erasures. Give s and v in e
distinct constant holes. At the left vertex U
uses the older tag x in the probe, V does not.
With bottom sibling the U probe fails. This fails
check 1 of the [earlier test](simultaneous.md#2-the-finite-test)
at this record. The two quiet erasures themselves
can be separated by y with callback `λf u v.f l r`
at holes l,r.

Even the optional filters cannot remove U or V
from this left arm. Use the [common upper argument](simultaneous.md#7-opposite-orders)
on the flat order with b below z and p. Each of U,V
separately has an upper bound with the dark A.
Use y from A, e from the inside input and E at p.
The erased e of A is bottom. For y the inequalities
on fixed denotable arguments are

```text
c D (K (d (c L I D) b)) D   ≤   c L (λz.d z b) I
c D D (K (c L D I))         ≤   c L (λz.d z b) I .
```

For the first, at d = L put w = `c L I I`.
Then `c L I D` is b or w. Replacing slots of the
call giving w by misses or constants at w gives
b or w. Follow the ground tree of c to the first
replacement or to its leaf. At d = R or a constant,
the new unary in the first line agrees with the
one on the right. For the second line the inner
answer is b or the answer on the right, and the
same tree argument applies. This works with all
denotable arguments over b,p,z. Use monotonicity
on the right for ordered arguments. A filter
returning z at dark A and p at one of U,V would
give two distinct maximal answers below one
answer.

The new rule just separates the two costs. At
the first step both are empty. At the second the
U coordinates at u and the left arm require the
first U left event. V has no requirement. Use
the full comparison of [the worked replay](simultaneous.md#7-opposite-orders)
with initial sibling L, and with `X r r` on the
right as well as `X l l` on the left. All the
replays from the first step are allowed. Omitting
the v replay while keeping the left replay loses
V. Replacing the saved sibling X in the second
outer call by D loses A and U. These tests concern
the specified construction. The list itself also
has the short answer `e L I I L I I`.

## 6. A limit of the proof

The **abstract** history tree without the cycle
test can have an infinite branch even when all
certificates have size at most two.

Use the same pair of supports ({U,V},∅) throughout,
with two singleton components at the only nonempty
vertex. Use a first record Z once with no parents.
Then alternate distinct records A,B. At each A
take as sole parent at U the previous event at U,
with no parent at V. At each B reverse U,V. Use
only the reflexive inheritance links. Declare just
the unused components empty in A,B and both empty
in Z.

There is no replay. At each positive step j the
required parent certificate on the active index
is the singleton from step j−1. That index was
inactive there. Inductively all earlier uses of
the same record needed a different singleton.
The other new certificate is just its own event.
This proves the induction, and also shows that no
older label can serve both indices. Every step
retains a new label. There are marked arrows in
both directions across the two indices. This
failure concerns the comparison rule. It does
not force an infinite sequence of physical choices
in a matching problem. Compare the distinction
between fresh and simultaneous uses in
[the alternating example](alternating.md).

**Checks.** Run `python3 -B components.py` here.
It checks 35 typed rows and 648 typed path probes
using long normalization, finite observation and
a separate head evaluator. With singleton components
the small graph has 18 path records, 45 coordinates,
180 arrows and 72 marked arrows, none internal to
a strongly connected component. The check even
includes both unary orders as W edges. The
alternating two-record graph has four internal
marked arrows. The script also checks the first
24 steps of the abstract history. The termination
and nontermination arguments above are independent
of these finite runs.
