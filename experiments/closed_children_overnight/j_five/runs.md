# Reading a finite-state path in both directions

**Ordinary lemma for review.** A word of records can make
new positions on several tracks. A record can give one
line, shared by a set of readers. Some of them see the
successive records in forward order and others in reverse
order. A point using this line may have extra readings
at **other records**. We give a finite description of
the whole set of output diagrams when the path language
is regular and the availability of an individual raw
point is increasing under insertion of records. The
[application](latest.md) proves these hypotheses.

This extends the [component construction for single
lines](centres.md#append-tests-and-finite-diagrams).
There are two different orders here. A path gives an
order of records. Each track gives an order of readings.
The two need not agree.

## 1. Finite descriptions with dense sets of keys

Recall the [ordinary diagrams](dense.md#3-finite-diagrams-of-positions).
Each of finitely many tracks has a list of distinct lines
and an endpoint. One line can occur on several tracks.
A reading in a line has a rational number strictly between
0 and 1. A point has one reading on each track of some
nonempty support. It represents a common name. Its type
records the lines and the weak orders of the numbers
on each line, including all ties. Two distinct points
are disjoint if they do not share any number of any
one line, even on different tracks.

A set of types promises every **finite disjoint family**
of points of those types simultaneously, up to the
permitted prefix weakenings. In particular one can give
a name the filling I to delete it, or give several names
one common filling. The latter takes their minimum on
each track, omitting a track only if no constituent
reads there. These are simultaneous substitutions. We
only use disjoint constituents when taking a minimum.

Allow also the following entries in a track list.

* An entry uses one of finitely many ordered sets of
  **keys**. Use a copy of the rationals strictly between
  0 and 1 with a fixed finite, nonempty palette. Every
  nonempty open subinterval has every colour. For example,
  number the rational intervals and repeatedly put
  a previously unused rational of each colour in the
  next interval. Assign any remaining rationals a colour.
  Only finite comparisons are used.
* One key set can be shared by tracks. Each track has
  at most one entry for it and reads it in increasing
  order. Each colour specifies finitely many different
  line identifiers. At each key of that colour, one
  actual line is present per identifier, shared by the
  indicated tracks. A track sees a prescribed list of
  some of the identifiers without repetitions, possibly
  empty. The order **within** a key can differ by track.
* Each actual line still has its own rational numbers.
  A point type now records, in addition, the colours
  and weak orders of all its keys in each key set.
  A joint comparison does so across a finite set of
  points. Equal keys must have the same colour.
  Distinct points **may** use the same key. They
  must still be disjoint on the actual lines there.

The number of types for one point, or comparisons for
any bounded number, is finite. Test them by two sets of
weak orders, first keys and then numbers. A consistent
extension of any prescribed subcomparison can be
realized while keeping the assigned keys and numbers.
Indeed choose unassigned keys in the open gaps with
their specified colours, and then the numbers on each
line in the same way. Use unused keys in a gap if
desired. At an already prescribed key all its lines
are present, so hidden numbers there need only avoid
a finite set and respect the specified weak orders.
This proof also works when one point is required
multiple times with different numbers.

### Operations on these descriptions

The following consequences will be useful.

1. The finite passing closure P of [the list proof](lists.md#2-the-geometric-part-of-the-proof)
   still works. Take bounded disjoint placements,
   passing on all tracks and retaining just one new
   name at the inherited numbers of its first emissions,
   or take minima. The output type is determined by
   the comparison. Iterate on the finite types. For a
   finite family of requests extend the witnesses of
   the individual inferences as above. Use the same
   required output numbers for the inherited coordinates,
   and avoid the other requests and all extra coordinates
   of preceding witnesses. A tie of inherited numbers
   belongs to one parent. Thus the parents are disjoint.
   Perform the inferences separately, keeping all other
   requests untouched. This proves the simultaneous
   promise by induction on the derivations. The proof
   also covers fixed extra lines which are not selected.
2. To cut at finitely many positions, fix each key used
   at a cut, on every track, making **all** lines at
   such a key ordinary fixed lines. Split each affected
   key set into its open intervals, each a new key set
   of the same kind. Now split and rescale the affected
   fixed lines at the specified numbers as before.
   Restrict old types by all comparisons, deleting
   empty supports. Lift hidden positions by the
   extension argument. In particular this gives the
   [bounded individual operations](dense.md#7-bounded-individual-steps-between-intervals)
   and the [bounded changes of marked sites](lists.md#5-handling-a-change-of-readers).
   Fix all keys touched in a chosen comparison, also
   at unmarked coordinates of its selected points.
   Empty or full prefixes are allowed. A cut just
   after a required occurrence can use a number in
   that same line, leaving a margin. We need no
   test for consecutive keys.
3. On one key set, all keys of a **finite selection**
   can be moved later than all keys of another finite
   selection, while keeping the first selection's
   internal orders, colours and coincidences. Move
   them all into the final open interval. On a fixed
   line we can likewise move a finite selection of
   numbers later. Consequently if a comparison with
   specified individual types is available, a whole
   new use of it can be placed later than any finite
   demands on every shared entry. This depends on
   keeping increasing key order on **all** readers
   of a given key set. There is no claim about a
   key required equal to a previously frozen one.
   The latter already supplies fixed lines.

## 2. Input to the lemma

Fix a base of the kind in section 1. Consider a finite
automaton over a finite alphabet. Each accepting path
emits one record per transition, and its word gives
the following **uncompressed** lists.

* In designated regions put the lines of the records.
  Each has a bounded set of line identifiers determined
  by its letter. An actual record line is identified
  by its position in the word and its identifier.
  On each track which uses the line it occurs exactly
  once. It can be in the forward list of records on
  some tracks and in the reverse list on others.
  Each of the two lists has its own place in the
  track, with no interleaving. The order of lines
  from a single record within one list is given by
  the letter, separately on each track.
* Outside the lists keep the base, with any finitely
  many other fixed lines. Hold endpoints and fixed
  choices constant, splitting into finitely many
  cases as necessary. In particular we allow a
  distinguished pair of fixed lines at the end of
  the forward list, before the start of the reverse
  list. This pair is independent of the number of
  records.

For one raw point choose its support, any coordinates
on the base and fixed lines by type, and its remaining
coordinates by marking their record positions and
giving their identifiers. Include the weak orders of
numbers on each common line. Only a bounded number
of marks is needed. Require a computable **regular**
test of availability on such decorated words, with
this property.

> If the test holds, it still holds after extra letters
> are inserted anywhere without changing the indicated
> letters, their marks or the other type data, whenever
> the resulting path is in the same fixed choices.

For example a positive subsequence test on the marked
word satisfies this property. Testing acceptance of
the **whole path** is separate. The path language itself
need not be closed under insertion. The raw points
available on any accepted path have the simultaneous
promise. Their subsequent passing closure is allowed.

**Conclusion.** We can compute finitely many descriptions
of section 1. Each finite disjoint demand on the raw types
of any one output description is obtained from **one**
accepted path, allowing minima. Every raw family on any
accepted path has its orders represented in one of the
descriptions. Ties on fixed lines and on the base are
preserved. A tie on a record line read in both directions
may become two separate positions, one per direction.
It never becomes a new tie. We can take the passing
closure on the resulting descriptions.

## 3. Construction

Use a finite automaton without empty moves. Keep each
edge distinct, even for equal letters. Split into the
finitely many paths through its graph of strongly
connected components. Record the initial and final
states and the edges between components. A singleton
component without an internal edge just contributes
the empty internal walk.

Make every line on each **between-component** edge
fixed. Keep all ties there. For a component with
internal edges use two new, independent key sets,
one per direction. Its palette consists of the
internal edges, including their end states and
letters. On the forward tracks use increasing key
order for the forward list. On the reverse tracks
also use increasing key order, now with the keys
in **spatial** order, opposite to time. Order the
components themselves accordingly. Distinct directions
of the same component use different keys and different
actual lines, even if the same line identifier originally
occurred in both directions.

Project an uncompressed point into these lists.
At an internal record keep the edge colour, order
and coincidences of its keys **within each direction**.
Keep the identifiers and weak orders on actual lines
there. Forget the comparisons between directions
and separate their numbers. Keep all the fixed and
base coordinates unchanged.

Include every resulting raw type. This is a finite
calculation. For each candidate choose its finitely
many decorated transitions, allowing coincident marks
where the type permits. Require the specified order
of marks in each direction, inverting the reverse
order to read the path. Allow all interleavings and
coincidences between directions consistent with the
uncompressed data. Use finite automata for the chosen
component path, the raw point predicate and these
conditions. Test nonemptiness by reachability in the
product graph. A witness supplies the path and point
before projection. This also works for a point using
only fixed data. Ignore component choices for which
no path exists.

## 4. Why this is simultaneous

From an actual path put its internal edges at distinct
keys in order for each direction, using the same keys
for all the points which refer to an edge occurrence
within a direction. The actual orders on each track
are unchanged. This proves coverage. Operations in P
can be projected too. For any finite derivation, place
all the required keys together. The relative order
of readings on each track is unchanged, so each
minimum or one-output inference projects with those
orders. Disjoint old numbers remain disjoint. Any
tie split between directions is just carried through
to the corresponding projections of inherited readings.

Conversely fix finitely many disjoint desired raw points.
For each choose one witnessing path and uncompressed
point. Use **two copies of that witness**. Within
every component build a walk in two successive parts.

* In the first part embed, as subsequences, the
  internal walks of all first copies. Prescribe
  exactly the desired **forward** keys for their
  forward marks, merging coincident keys at a
  single edge. Give different desired keys different
  occurrences in their prescribed order.
* In the second part do the same for the second
  copies and their **reverse** keys, this time using
  the opposite of the desired spatial order.

These embeddings exist. In either part, sort the
prescribed occurrences. A common key has a single
colour, hence specifies one and the same edge. Each
individual witness specifies its selected edges in
that order. Insert the intervening unprescribed
pieces of each witness in the gaps allowed by its
own prescribed occurrences. For instance put a
piece just before its next prescribed occurrence,
or at the end if there is none. Keep the order
within each piece. This gives a finite list of
edges to visit, with no requirement of adjacency.
Within the component connect successive edges by
walks and use connecting walks from the entrance
and to the exit. This includes witnesses having
no prescribed keys in one part. In a component
without internal edges nothing needs embedding.

Use the fixed crossing edges once for everyone.
We now have **one** accepting path into which
each witness word embeds, with every mark taken
to its own chosen occurrence. A mark in the other
direction of that copy also goes to this embedding,
not to a prescribed key in the other part. This
matters if the original line was tied across the
two directions. The increasing property of the
raw test makes all these lifted point types
available on the common path.

For the first copies prescribe the desired numbers
on forward lines. For the second prescribe the
numbers on reverse lines. On fixed lines, including
the crossing edges and all base coordinates, let
the first copy provide the desired readings. Use
the same fixed lines and base keys for the second
copy and later numbers there. Extend all remaining
weak orders, avoiding coincidences between distinct
points. On an internal line a necessary tie between
directions in one witness fixes a hidden number,
but that number belongs to its visible tie group.
Distinct visible groups of that direction were
disjoint. Only one direction is prescribed in
either part. Unprescribed groups are free in the
open gaps. This proves simultaneous disjointness.

Take the minimum of the two copies of each point.
In a variable forward list the first copy wins,
since all first-part records are earlier than
all second-part records of **that component**.
In a variable reverse list the second wins for
the same reason in the opposite order. The two
copies for a given reading always use the same
component. On the other readings the first copy
wins by construction. Thus we obtain exactly the
desired family in its track orders. This proves
the conclusion. P can now be applied as in section 1.

### Why two key sets matter

A line available once per record on t and s, read
forward on t and backwards on s, can supply
arbitrary permutations after minima. Use the first
half of a long path to give the t order and the
second half, in reverse, to give the s order.
Forcing one common key assignment on both tracks
would lose the independent choices. Simply forgetting
all comparisons within each record would go further
than the proof. The retained edge colour, line
identifiers and internal orders are what let several
points request the very same edge occurrence.

For finitely many separately generated words one
can apply the same argument to each, provided the
generations use only the base and their own words
and the raw promises hold jointly. Choose the paths
independently, then take the indicated minima. Common
base positions have already been chosen disjointly.
This is the form used in [the return argument](latest.md).

## 5. Bounded checks

Run [runs.py](runs.py) with `python3 -B`. It checks all
15,017 ordered pairs of permutations through length
five by reading a word and its reversal with first
occurrences. With seed 211216 it constructs 1,000 joint
walks, each for one to eight witnesses through two
strongly connected components and one fixed crossing.
It checks the resulting walks edge by edge, the full
order and labels of 126,828 embedded transitions, and
the required key equalities and orders after minima.
There are 4,211 repeated keys beyond their first
requests and 12,224 cases of a witness using the same
record in both directions. These checks concern the
walk and order argument. They do not verify the
general theorem or the regularity hypothesis in an
application.
