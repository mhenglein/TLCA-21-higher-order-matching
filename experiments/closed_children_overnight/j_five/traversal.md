# Deciding recursive graph tests with one common traversal

**Draft ordinary decision theorem for review.** In the
[graph reduction at J](graph.md), let all the tests use the
same ordinary port lists B and G. The selected letters,
signs, skips and defaults can vary freely. The lists may
refer through other lists at any depth allowed by the
model. Keep all the occurrence, nonemptiness and letter
restrictions. The existence of a finite model is decidable.
Via the reduction, so is matching for this family of
order-five equations.

The [flat decision](flat.md) uses no recursive calls but
allows unrelated orders of reading the lists. The present
result allows unbounded recursion depth and uses **one**
order. The terms constructed from the tests are pure with
one atom of order one. By the graph reduction the negative
answer covers unrestricted substitutions as well. This
does not decide all tests at J.

The route is to build the graph backwards in allocation
order. Record the first use of each *gap* in an incoming
list. Inserting an earlier vertex can split these gaps
but does not reorder them. A finite set of flags suffices
for the lists still needing an entry. Use the subsequence
order to obtain a terminating backward decision.

## 1. Ordinary expansion

Recall the [specification](graph.md#1-a-finite-specification).
The vertices have letters from a finite alphabet, an allocation
order and a visit order V. At each vertex i and port a a list
P(i,a) contains only earlier vertices j in allocation order.
An occurrence of j there is an edge from j to i on a.

Start from the ordered list V of vertices. Reading a vertex
i from V is a body event. It reads the lists P(i,b) in the
order B(letter(i)). Reading a vertex j from P(i,a) is a
port-a event at j. It reads P(j,b) in the order G(letter(j),a).
All expansions finish, by strict descent after a body.
In the ordinary expansion record each event **before**
reading the lists it opens. Include a visit to each gap in
each list, before its first entry, between entries, and
after its last. An empty list has just one gap. V also has
gaps. A gap is a location in a single list, even when
that list is read several times.

A test distinguished at d reads off the first event at d
whose instruction is a sign, using the default if none.
This can be done in the ordinary expansion. Replacing a
body or port action at d by a skip or a sign cannot suppress
a later event at d inside that action, since all recursive
references there go to strictly earlier vertices. In
particular it suffices to know the relative order of the
first body and first port events at d, including absence.

For later use retain **only the first visit of each visited
gap** in expansion order. Call this word W. A list not
visited at all is dormant. Each entry of W has one of the
following kinds.

* A gap in V.
* A gap of kind (l,a) in a list at letter l on port a.

The actual list and gap index are for the correctness proof.
The algorithm does not need these identities.

## 2. Insert one earlier vertex

Insert d with a chosen letter as the new earliest allocation.
Put it in one V gap. For each port a either use no visited
gap or choose a visited gap of that port whose receiver
letter permits the new sender. This is the first gap for a.
Choose each gap using its position in W. The choices are
distinct because their kinds differ.

The body of d first occurs at the chosen V gap. The first
event of port a at d occurs at the chosen first gap for a,
or never. Test all conditions at d using the order of
these choices in W. No subsequent insertion can change
this answer. It only adds earlier vertices and cannot
put an old vertex in one of their lists. For the same
reason an old dormant list remains dormant.

Make the following insertions.

* Place d in the V gap.
* On each port with a first gap, insert d at **every**
  permitted gap of that port at or after the chosen gap in
  W. Do not insert d elsewhere on visited lists.
* Insert d in every permitted dormant list that is still
  empty and needs an entry. These insertions do not affect W.

Repeated senders in lists are legal. The later insertions
on a port cannot change the order of the first events of d.
They allow the coverage of required lists to be tracked by
just one flag per kind.

### Updating W

In the order of the selected first events, read the lists
of ports prescribed by B and G at d. Assign each new list
P(d,b) to the **first** event opening it. At one event use
the written order there, ignoring duplicate openings.
Unassigned lists are dormant. At this moment all P(d,b)
are empty.

Scan the old W. Replace each gap receiving an insertion
by two copies of its kind surrounding the single gaps
of the new lists assigned to its event, in the order
just described. For a later insertion on the same port
there is nothing to place between its copies. Retain
every other old gap unchanged.

To see exactness, expand with the new vertex. At each
old occurrence of a split gap, first visit its left
piece, then the event of d, its new lists, and the right
piece. No new list can point back to an old vertex.
The first old occurrence provides the first visit of
both pieces. First visits of different old gaps retain
their order. A later occurrence of the same port event
at d cannot open any list for the first time. This proves
the stated update including when the old expansion
entered a list repeatedly along different paths.

### Why the extra insertions are complete

A given model need not include all these later insertions.
First delete repeated copies of the same sender after its
first occurrence **in one list**. Each such copy starts
exactly the same expansion as the first, so it supplies
no new first event for any vertex. The nonempty and
letter conditions are unchanged.

Now read the model backwards in allocation order. In
each partial model embed the V and visited-list gaps,
in order of first visits, in the algorithm's concrete
partial graph. Use the same vertices and a corresponding
gap in the **same list**, allowing extra gaps. Visited
and dormant lists agree, and every required list already
filled in the model is filled in the constructed graph.
Initially the single V gap is identical.

At an insertion choose the images of the model's V gap
and earliest used gaps on each port. All other visited
gaps where the model inserts d are then split as well,
because their images are permitted and no earlier. There
is at most one such insertion at an individual model gap
by the deletion above. Both pieces embed in the new ones.
An old gap not split in the model but split by the extra
insertions can use the first of its two pieces. The new
lists are opened in exactly the same first-event order,
so the new single gaps embed too. No newly dormant list
was needed in the word. A required dormant list filled
for the first time is covered by the dormant rule if not
already covered. This proves the invariant and preserves
all first-event tests. No identity between two incoming
lists must be recognized in applying the algorithm.

## 3. Finite information besides W

Call a kind (l,a) required when every vertex of letter l
must have a nonempty a-list. For each required kind:

* Flag just the first gap in W belonging to a still empty
  list of that kind, if any. Each empty visited list has
  one gap.
* Keep one bit saying whether **some dormant** list of
  this kind still needs an entry.

When inserting d, a flag disappears if its gap receives
the new sender. Indeed every remaining empty list of that
kind receives it too. If the gap does not receive it,
it stays the first outstanding one among old positions.
An old dormant bit clears if the new letter is permitted
at that kind. For each new required list either set the
dormant bit or take the earlier of its gap and a surviving
flag of its kind, if present. The word update uses only
this information. Also record the subset of letter
occurrence requests met, counting a request for a
nonempty graph as one for the full alphabet.

The initial state has W consisting of the one V gap,
no flags, no outstanding dormant lists and no met requests.
Accept with all requests met, no flags and no outstanding
dormant lists. Any run from the initial state prints a
graph by performing the indicated insertions. The first
event test and flag invariants prove its validity at
acceptance. Conversely section 2 gives a run for any
finite model. Empty models are included.

## 4. A computable stopping bound

Use all finite words of gap kinds with legal flags, at
most one of each required kind. The finite control records
the set of present flags, the outstanding dormant bits and
the met requests. Its flag set must agree with the word.
The proof need not decide which abstract words can arise
from actual graphs.

Order by equal control and subsequence with exact kinds
and flag marks. This is a well-quasi-order by the finite
alphabet case of Higman's lemma, as in the [flat proof](flat.md#3-effective-backward-search-for-an-accepting-run).
A step from a smaller word lifts to a larger word by
choosing the images of its V gap and first gaps. The
tests and new openings use precisely the same order.
The old flags are all matched. An old gap in the smaller
word is split exactly when its matching gap is split.
Thus the result embeds with identical new control. Extra
positions do not change the flag update.

For a generator state t consider all predecessors of
states at or above t. A finite basis for them is found
by trying predecessor words of length at most

```text
length(t) + r + m + 1,
```

where r is the number of required kinds and m the number
of ports. In a step leading above t, keep the old positions
responsible for letters in one embedding of t, at most
one old position per letter. Every new gap is printed
at a selected old position. Also retain the r or fewer
old flags, the chosen V gap and all first gaps. Deleting
the rest preserves the step, flag updates, control and
the embedding. Lifting proves the other inclusion.

Acceptance is generated by the empty word with the
accepting control, allowing abstract words with no V gap.
Start there. Repeatedly take the union with predecessors
using the bound, and delete generators above others.
This stops since choosing a newly added element at
every strict increase would contradict the well-quasi-order.
Induction shows that stage k covers exactly the states
reaching acceptance in at most k steps. Test the actual
initial state. At stabilization the stage number bounds
the size of a smallest model whenever one exists. The
[printing construction](graph.md#6-converse) then bounds
a positive witness for the compiled equation.

## 5. A real obstruction with two different traversals

Even without any required lists the same subsequence argument
does not extend by keeping two words with common gap identities.
There is a fixed choice of two ordinary traversals for which the
reachable paired words have an infinite antichain: no member
embeds in a different one by one injection preserving both
orders of common gaps and their kinds.

Use ports a,b,c, two sender letters for **ends** and **interior**,
and one receiver letter. In the first traversal, only the
receiver body has a list, [a], and only sender port a has a
nonempty G list, [c]. In the second use b in place of a.
Use vacuous tests, for example with all instructions skip
and default success. Allow any sender to send to any receiver
on a and b.

Take 2k senders followed in allocation order by 2k receivers,
k ≥ 2. The first and last senders have the end letter.
Read receivers in their index order in V, placing senders
last. Each receiver gets one sender on a, in index order.
Give it one on b so that sender i occurs at rank π(i) on
the b traversal. No other lists have entries. The c gaps
at the senders appear once each in both words. Their orders
are index and π order. These are actual partial graphs
obtained by inserting earlier vertices with the specified
edges. No nonemptiness flags are needed.

Choose the following permutation on 2k indices.

```text
π(1) = 2             π(2k) = 2k−1
π(2j) = 2j+2         π(2j+1) = 2j−1     for 1 ≤ j < k.
```

Join two of the common c gaps if their orders disagree.
The resulting graph is a path with end indices 1 and 2k.
Indeed 1 inverts only with 3. An even 2j below 2k inverts
with 2j+1 and with 2j+3 if present, using 2k in place of
that last neighbor when j = k−1. There are no further
inversions. For k = 3 the path is 1,3,2,5,4,6.

An embedding must preserve both end letters and map
adjacent path vertices to adjacent ones. A connected
subgraph of a path containing both ends contains every
vertex. Thus k cannot change. Even if one fills **all**
eligible later gaps as in section 2, the same example
works. While inserting a sender choose its two assigned
receivers as the first ones on their respective ports.
Every sender at an earlier receiver is encountered before
those at later receivers for that port, and the extra
copies of this sender have no earlier c gap. No gap of
another sender changes relative order on either traversal.

This concerns this particular order on states. The example
does not imply that a different quotient is impossible
or that graph existence with two traversals is undecidable.

## 6. Checks and next question

Run [traversal.py](traversal.py) with Python 3.9.6.

```sh
python3 -B experiments/closed_children_overnight/j_five/traversal.py
```

The backward solver finds seven models and six negative
fixed points. It re-expands all printed graphs. On two-letter,
two-port positive inputs it also checks the corresponding
marked tests by [typed terms](graph.py) in two evaluators.
The positive three-letter case requires the path
`0 → 1 → 2` with labels 0,1,2, on ports a then b.
Only the body at 2 reads b, and only the b action at 1
reads a. With that nested read removed, the test for 0
becomes impossible.

The code compares 14,882 possible one-step updates along
28 specified short runs with direct expansion of the
concrete lists, including all flags and the order of
events at the new vertex. It also checks the two c orders
and their inversion paths for k = 2 through 7. A cap on
step trials raises an error, never a negative verdict.
These are small tests of an ordinary proof, with no Lean
or independent review claim.

The next question is whether two different first-visit
orders can enforce a computation, or can be compared
using less than an embedding of the actual common gaps.
