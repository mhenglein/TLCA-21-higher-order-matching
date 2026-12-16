# Remove some orders before placing points

**Ordinary result for review at J.** The
[marked-position argument](marks.md) can leave several
words that still need their full order. The [position
calculation](dense.md) can handle many such words,
provided certain conditions on simultaneous emissions
hold. Here is a way of combining the methods.

For any input forced to transmit throughout, we can
test whether **no marks at all** are needed. If so, we
need not give the names on this input positions in
the calculation. Instead each name gets a label recording
whether the input reads it. Labels are finite even when
the number of names is unbounded. The remaining inputs
can use conflicting orders and put a new name in
different old positions. On the removed inputs the
emissions can conflict with the order required by the
others even at the **same event**.

In particular [section 5](#5-an-order-five-family)
allows any number of two opposite order-sensitive
supplies, together with a reversed output list on
other inputs. The argument gives a decision and a
computable bound for this case. It does not require
a bound on the number of inside inputs. It does
require one common erasure before.

## 1. Search and assumptions

Use the [two levels](rows.md#1-terms-and-levels) and
[the exact insertion rules](marks.md#1-exact-search)
at `J = λg.g (λx.x)`. There is one atom o of order
one, arrow order `max(1+domain order,range order)`,
αβη equality in long form and capture-free simultaneous
substitution. The target has order four, unknowns order
at most five. Fix one prepared list with q ≥ 1 before
requests wanting `g I`. The common erased inputs d
substitute `λu.b` for g and normalize. The r inputs t
in T want p inside. Use the spare b and the ground
h, b at d and p inside, after checking the inside list
and using its answer to implement h. The body cannot
write g or p. The finite library Γ includes I and a
representative for every feasible positive prescription
of unary maps on T with identity at d. Its entries are
I and the constants H,Z giving p,b respectively.
Composition is permitted.

Use one finite start from the [source enumeration](source.md).
In brief, each input has one track, a word of common
unary gap names and an endpoint b or p. Read only
the first occurrence of a name on a track. A step
inserts words of k indices into the gaps, leaving
old pieces before, between and after these indices.
It scans separately on each track with its finite
table of probes, first at the empty word, then at
each first occurrence of an index. Copy old pieces.
Emit the fresh names w at probes, keeping first
readings. On a stop replace the endpoint and drop
the remaining suffix. Otherwise keep the endpoint.
The same placement is made on all occurrences.
Use separate adjacent copies for single placements
and allow a fresh common front name. This uses just
splitting and concatenation of unary words. At most
rk placements are needed. There are at most r live
steps. All other steps use the dark tables with p
in the operation erased to b. At the end use one
common filling per name by Γ and demand p everywhere.

Partition T into P and A. Test the following hypotheses
on the whole operation list after any justified reductions.

1. P is [protected](protect.md#3-inputs-forced-to-transmit)
   for this start. In every successful run its inputs
   have endpoint p from the start, have no stops and
   see only I in the final filling. Use any proved
   certificate, for example absence of an H in Γ
   for each such input. Reject a start with b on P.
2. On P require just part 1 of the
   [test on permutations](marks.md#2-what-a-single-input-has-to-remember).
   For each dark operation a full index set either
   has no passing order or every order passes with the
   same set of emitted names. Include the empty set.
3. On A use the [dark test for positions](dense.md#2-test-and-some-exceptional-steps)
   **ignoring P**. After a passing empty probe there
   are no first emissions at a stop, and the lists of
   first emissions at any one index can be ordered
   consistently across the A tracks reading it there.
   There is no restriction on emissions at different
   occurrences of that index.
4. Use either of the following provisions for empty
   probes.
   * No γ gives H on any track of P.
   * On every dark operation that can pass on P,
     all the A tracks with passing empty probe have
     the same reduced initial word, and each name in
     this word occurs in every P initial word. This
     provision is useful if protection has been proved
     by other means. Here an operation can pass on
     P if all its empty probes pass there.

Hypotheses 2 and 3 have **different purposes**.
On P only passing scans are relevant. Their order of
emitting several names at one index can be arbitrary.
On A a track can distinguish different index orders
even by its decision to stop. The two tests are finite.

## 2. A label instead of a position

Give a name the label M ⊆ P consisting of its readers
in P. Erase its positions on P. Retain even a name
with no A occurrences if M is nonempty. A split
duplicates the label. Erase a whole name by I as usual.
A common front copy has label P.

On inserting indices, on each s in P compute the set

```text
Fₛ = {i | some placement of i has label containing s} .
```

Require this set to pass on s. Keep all labels on
old pieces. Give a fresh w the label of all s on
which this set of indices emits w. This also gives
the correct rule on live steps. Indeed, with the
fresh variables and the endpoint z still free,
erasing p in a normalized probe simply replaces a
possible p endpoint by b. It neither changes a passing
answer nor turns a stop into a pass. Thus the tests
on the dark tables give exactly the pass information
for live steps too.

A terminal filling must give I on each member of its
label. When deciding this condition keep the actual
entries of the chosen operations. We test existential
success using the library of the exact search. By
protection, its successful runs already use only I
on these memberships. There is no claim that the
positive decision for the library itself can test the
absence of a hit.

These rules are exact on runs with the protected
behavior. Necessity follows by projecting the real
orders. Conversely start with *any* realizing orders.
The same placements have the correct sets on P. By
hypothesis 2 they all pass with exactly the indicated
sets of fresh names, whatever the orders. So the
new labels are correct, the endpoints stay p and the
same argument applies at the next step. No reassignment
of positions on P is needed. At termination the
membership check suffices. This argument works if
other names are present but unused, by giving them
empty placements and identity fillings.

### Reducing the initial outputs

Work between two live steps, also before the first
and after the last. As in the
[preparation of the empty probes](dense.md#prepare-the-empty-probes),
consider the tracks of A backwards from the end of
such a sequence. When some have stopping empty
probe, make the step special and omit those tracks
earlier. Reintroduce them with that fixed output
at this step. P is always retained.

Under the second provision of hypothesis 4, the
remaining steps have common initial words on the
currently retained A tracks. Under the first provision
there is a further possible exceptional step. To
justify it we use the following observation.

**Agreement at d.** If Γ cannot give H on s, every
passing dark probe on s has exactly the reduced w
word it has on d. At d the probe with all w given I
returns z by transmission, so its open result is a
word ending at z. This is also true of a passing s
probe. If the words differ, select a name occurring
on just one side or two names in reversed order.
In the former case give the name a constant hole,
and the endpoint another hole. In the latter case
give the two names the two constant holes. Set the
remaining names to I and choose either hole for
an unused endpoint. The two words select different
holes. For the hole selected at d use the argument
of the required unary expression. For the other use
h. Restoring actual inputs gives an implementation
identity at d with H on s, impossible. This proof
uses the [two-hole observation](transmission.md#2-a-context-which-transmits-an-arbitrary-answer)
and works on free w's without any ordering assumption.

Thus every P input sees exactly the d word at a
passing empty probe. If any remaining A input has
a different initial word from d, the same two-hole
choice gives a unary expression selecting its argument
at d and hitting on that input. All current A tracks
pass the empty probe, so the expression gives I or
H there. It gives I on P, also after restoration
since H is impossible there. Use its representative
in Γ just after this step at the front. Treat the
step as special, forgetting all hit tracks earlier
and introducing them here with endpoint p. No
constraint on future use of the other fresh names
is lost on the tracks seeing I. The projected
bindings on P retain every necessary membership.
The change only improves the old results on required
tracks, uniformly in the gap fillings.

Each special step removes at least one of the
retained A tracks in the backwards account. There
are at most |A| of them in the dark sequence. On
intervals between these steps there is a fixed
set U ⊆ A and all its tracks pass the initial
probe with one common word. We next compute the
whole interval, keeping the P labels.

## 3. Interior of a dark interval

Use [the diagrams and cuts](dense.md#3-finite-diagrams-of-positions)
on U. For clarity, each track has an ordered list
of distinct lines. A point has at most one coordinate
per track, given by a line there and a rational number
strictly between zero and one. Record the weak orders
of the numbers within each line, including ties in one
point. Require different points to have disjoint numbers
on a common line. Positions on a track are ordered by
line and then by number.

Attach one label M to each point type. A point with no
coordinate in U is allowed **precisely for a nonempty
label**. A diagram records a finite set of available
labelled types. It represents all finite disjoint
choices. In particular any number of copies of an
available type without coordinates can be used. At
an actual start use one line per name in the indicated
order on its U tracks, with tied coordinates when
present and its actual label. With no U coordinates a
single gap already gives as many adjacent copies as
required. The same statement holds for a name left
without coordinates by cutting or forgetting. Keep
endpoints on U and the fixed p on P.

At entry include a fresh common front line with
its tied type of label P. When U is empty use just
the corresponding name on P if P is nonempty.
Allow one cut per U track or none, changing a cut
endpoint to b. Split all lines at cut numbers and
project the point types as in the
[cut construction](dense.md#4-choose-one-cut-per-track).
**Keep every label unchanged**, including on points
losing all coordinates.

With these lines fixed iterate the following finite
rule.

1. Choose at most rk points of available labelled
   types and one index per point. Test simultaneous
   positions by the weak orders and disjointness
   condition. Positions on the different tracks are
   read in their indicated orders.
2. Use the test of section 2 on P. On U use the full
   scan, requiring **no stop** on the chosen placements.
   The common initial word on U has label P at every
   letter by the preparation, so can already be
   supplied by copies of the front gap. Count those
   names as seen on U.
3. For any other emitted w take the coordinates of
   its first emissions on U, using the corresponding
   triggering point on each track. Attach the label
   computed on P. Add the resulting type unless it
   has no coordinate and empty label. This includes
   names emitted only on P, even initially. If U is
   empty treat **all** emissions by this rule.

The justifications of saturation and cutting require
care because the selected points can also carry
unseen occurrences on P.

### Realization

Induct on rounds to realize any finite disjoint
set of requested points together. For each new
point take a separate witnessing activation. Require
just that point of the activation. Use the [freedom
of placement](dense.md#3-finite-diagrams-of-positions)
to match its prescribed numbers and give all
other selected coordinates disjoint numbers in
their required orders. All label-only selections
can similarly have their own copies. Use the
induction hypothesis for the resulting union of
old selections and retained old points.

Perform the activations in sequence. Each uses
only its own selected copies. On U no scan stops.
On P every scan passes by the set test, including
on the orders actually obtained from the earlier
activations. Thus every other reserved point
survives with its label. The one new point has
the required U positions and label by construction.
Unneeded outputs may be given I. There is no need
to use the same physical activation twice when it
emits two desired names. For an initial name on U
one can just take a common front copy of label P.
This proves simultaneous availability, including
when several selected points have exactly the same
label but no coordinates.

### Completeness with earlier cuts

Take a finite run in the interval with possibly many
stops on U. Use the [nested intervals](dense.md#6-why-no-run-is-lost-by-cutting-early)
on U only. Split a chosen name's interval into
intervals for the old pieces and reservations for
the individual indices. At the same reserved
position, order simultaneous first emissions by the
consistency condition on U. A new occurrence inherits
a subinterval of its triggering reservation. There
is no first emission at a stop on U. Old pieces
already have their own subintervals. Common initial
outputs can subdivide the common front interval and
have the correct label P.

As in the cited proof choose one cut beyond all
final positions of each U track that stops, but
before every stopping reservation there. With
all later outputs confined to retained intervals
such a cut exists, including after repeated stops.
A new name drops a coordinate when its chosen
number is past the cut on that track. It never
drops **any** P membership. More explicitly,
in lifting a point through the cut construction
the required coordinates at its event fix the
corresponding numbers of the selected placements.
Choose the rest disjointly, avoiding cut numbers.
The visible indices on each U track still give a
prefix of the original events and do not stop.
They generate w exactly at its retained first
events.

In this projection **keep** a selected placement
with no U position left if it has any P reader.
For each s in P the set Fₛ of selected indices is
therefore unchanged. The labels of the new w's
are exactly the original labels. No removed piece
on U ever changes a P order in this argument.
If reducing the number of placements, keep the
first use of each index on each U track and a
witness for each member of Fₛ for each s in P.
There are at most rk of these in total. Thus the
saturation proof by tracing each surviving point
back one step also applies to points seen solely
on P. It supplies all the final types with their
actual labels. This proves completeness.

## 4. Boundaries and decision

Use [the finite individual-step construction](dense.md#7-bounded-individual-steps-between-intervals)
at live and special steps. Full orders are available
on U. Split the lines at the selected numbers. Keep
the labels on old pieces even at stops on U. Supply
a fresh line for each new name with U occurrences,
with its actual label. Include each nonempty P-only
label that occurs. The check on P is the same for
every choice of disjoint old positions. Thus the
usual proof by lifting the surviving old points
away from the selected points and inserting the
new lines still applies. Include tracks added by
a special step with the specified initial result
independent of the omitted words. Forgetting A
tracks just removes coordinates and preserves
labels. P is never forgotten.

Allow at most r live steps and at most |A| special
steps between them, also before the first and after
the last. Saturate each ordinary interval by section
3. The number of points in a finite selection is
unbounded in the *meaning* of a diagram. The set of
possible types on fixed lines is finite, since the
extra label has at most `2^|P|` choices. Each cut or
individual operation increases the number of lines
by a bounded amount computable from the current
lines and the input. Thus the algorithm terminates.

At the end choose at most |A| disjoint points with
the indicated labels, first constants on the A
tracks where needed. Guess Γ fillings satisfying
the label test and check the A tracks in position
order. Other names may be given I. For correctness
the first nonidentity on a successful track is H,
and on P there is none. A positive calculation
lifts to a run and a common syntax by the realization
argument. No witness needs to contain explicit
coordinates or position labels. A successful original
witness gives an accepting calculation by preparation
and completeness above.

As in [the marked-position decision](marks.md#5-a-terminating-algorithm)
use zero on failure. On success reconstruct a finite
answer with all operations expanded, implement h,
restore actual supplies and normalize. Its ground
head depth D gives the sufficient return bound
`(q+r) M^D` in the original rules, with M ≥ 1
bounding the number of tests sent by one row to one
child. Use the [closing and pure inhabitation test](source.md#bound-in-the-original-rules)
and the [finite preparation for nesting](rows.md#3-removing-nesting-from-the-input)
as there. This is an algorithm on the specified
inputs, not a statement about a guessed depth.

## 5. An order-five family

Use `C = S → S → o` and `y : S → S → C → o`.
Write f,h′ for the first two arguments, `F = f ∘ h′`
and `G = h′ ∘ f`. Use these supplies, writing Z
for the unary constant at b.

```text
D f h′ c = c I F
L f h′ c = c I Z
B f h′ c = c (λx.c I G) Z
R f h′ c = c Z (λx.c F I) .
```

Use D at d. On P choose D or L. On A choose B
or R. Permit arbitrarily many such y with independent
choices on the same partition. Allow also globals
constantly b at d with arbitrary inside supplies, and
unary globals I at d with I or Z on P and unrestricted
on A. These globals have order at most four. The
unknown abstracting over at least one y has order five.

No γ gives H on P. On any P input improve L to D
and the extra unary Z's to I. Erasing p from the
improved globals yields a tuple dominating d, since
the remaining globals are least at d. A unary term
identity at d must still give I at this erasure,
since with the pin erased a constant cannot dominate
I. It gives I also before the erasure, as a constant
would erase to a constant. Thus the original term
could not give H there. This is the
[upper-input argument](protect.md#4-a-decision-with-many-inputs-and-opposite-readings).

Use the [reduced operations](marks.md#7-a-family-of-order-five-inputs)
`y w₁ w₂ C′` with the two free unary gaps. Indeed
each side argument is identity or Z at d. Any Z loses
one slot from the continuing callback, leaving at most
one index removable by the two-probe argument, and
two identities admit the unary-word replacements.
This reduction is independent of the inside conditions
used after it. A table with these free gaps reads

| Indices | D | L | B | R |
|---|---|---|---|---|
| empty | z | z | z | z |
| 1 | z | z | z | b |
| 2 | F z | b | b | z |
| 12 | F z | b | G z | b |
| 21 | F z | b | b | F z |

The F,G in the table now use w₁,w₂. D,L satisfy
the set test on P. Both B and R fail that test,
but satisfy the position test together on A.
Their only noninitial emissions are at **different**
indices, and at each index the order remains fixed.
D and B can emit the same two names in **opposite
orders at the same occurrence of 2**. Hence using
the position test of [the earlier argument](dense.md#2-test-and-some-exceptional-steps)
on all tracks would not work. We make no assertion
about every possible alternative test.

### A preceding call is essential

Take an extra `e : C` and two unary globals a,d′.
Use these five requests. Composition in the table
is outside first.

| Request | y | e u v | a | d′ |
|---|---|---|---|---|
| before | D | `g (λx.u (v x))` | I | I |
| t | B | `u (v b)` | Z | H |
| s | R | `v (u b)` | H | Z |
| l | L | `u p` | Z | Z |
| j | D | `v p` | I | I |

Use P = {l,j}. An answer is

```text
λy e a d′. y a d′ e .
```

On t the restart gives `d′ (a b)` and on s it
gives `a (d′ b)`. On l the second slot is unused.
On j both unary operations pass. In the scan put
1 and 2 in the two source gaps respectively. Both
new names have label {j}, so neither misses on
a protected input reading it. Changing just the j
entry of a to Z makes **this expression** fail.

No [source-first solution](joint.md#1-exact-question)
exists, even using arbitrary first-order
implementations. For the proof use the
[inside relation excluding three hits](joint.md#3-a-relation-excluding-every-first-order-split)
on d,t,s and separately on d,t,l and d,s,l. Here d
is the erased before assignment, not the parameter d′.
At each triple the e entry on d is constantly b. Each
a or d′ triple has a Z. The auxiliary h and spare
satisfy the relation.

For d,t,s give the related callbacks the arguments
from their supplies D,B,R. The first triple has Z
on s and the second Z on t. For d,s,l with D,R,L
use the same argument with Z on s and Z on l.
For d,t,l with D,B,L use first arguments all I
and second arguments `(F,H,Z)` with F evaluated
at d. To see the t application still hits, if
its word uses 2 then `c I H` hits. If it never
uses 2 then success on B requires endpoint p,
again giving the hit. This proves preservation
on all denotable callback arguments, independently
of how many times they are used.

Only e can supply g. A first-order prefix passing
before cannot rescue any of t,s,l while working
on them all, by the triple relations. The two
arguments U,V to e must both be I on d to return
the fresh variable at the before request. On l,
U must be I since it cannot be H and must pass.
By the last two triples U cannot give H on t or
s. For `U (V b)` and `V (U b)` both to hit, V
must therefore give H on both. The d,t,s triple
prevents this. This proof already works without j.
Adding j makes both new names have a nonempty
protected label and gives the actual reversed
emission at the shared second event.

## 6. Checks and limit

Run [labels.py](labels.py) from this directory with
`python3 -B labels.py`. It compares all 20 open probes
and scans, reads the four inside results with f,h′
still free, and checks 15 typed rows by two normalizers.
Three packed equations test the witness, the bare
source with identities and the change at j. Another
check tests the three applications of the relation
on all 20² pairs of related unary triples and 359
related callback triples, 430,800 cases. A small
placement check uses D and L orders, with visible
prefixes on B and R. Of 59,675 projected scans,
51,245 pass. Dropping placements solely seen on P
alters 6,111 predictions before varying the actual
P orders. These counts check the examples and the
local projection. They do not test saturation to
arbitrary depth.

The decision here needs a certificate of protection
and a set test on the inputs removed from the position
calculation. A protected input that can pass on 21
but must stop on 12 still needs order information.
The argument also leaves open first emissions on
noninitial stops among the remaining ordered tracks
and incompatible simultaneous emissions there. For
other sufficient cases see [marks](marks.md) and
[gates](gates.md). A computable bound at unrestricted
J remains open in this work.
