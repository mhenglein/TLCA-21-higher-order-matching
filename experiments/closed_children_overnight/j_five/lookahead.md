# What the three clock tests actually decide

**Draft ordinary results at J.** For the [three-track
construction](clock.md#2-construction) without its extra
condition, model existence has a short exact test. In
particular, for pairs of nonempty words it asks just
whether **one tile starts with the same letter on both
sides**. A model, if any, needs at most two tile vertices.

I also give one fixed false correspondence instance that
passes the tests with singleton pointers, nondecreasing
clock successors and every prescribed finite window of
agreement. This holds even if certain comparisons of minima
are required at **all** distances. It is an obstruction
to those repairs. The separately stated extra condition
in the [conditional reduction](clock.md#3-with-the-clock-condition-the-reduction-is-exact)
still suffices.

## 1. Exact criterion, including empty words

Use the graph tests of [the clock note](clock.md). The
tracks U and L read each letter twice. The third D
uses the average of their two lengths on each tile and
does not prescribe symbol choices. At a given tile and
offset of each track there is a nonempty set of clock
recipients. Its anchor is their first member in the
clock visit order. A step takes the minimum of **all**
clock successors of the **whole set**. Across a tile
boundary take the first start of any allowed next tile.
Starts at an initial tile agree on all tracks, and ends
at a last tile agree at a terminal. Edges advance in
allocation order. Clock edges advance also in visit order.

**Theorem.** A model exists exactly in the union of
the following cases.

1. There is a tile with both words empty.
2. A tile has two nonempty words with the same first
   letter.
3. Some tile has just the upper word nonempty, starting
   in a letter a, and some tile has a lower word starting
   in a.
4. The previous case with upper and lower interchanged.

For necessity pick an initial tile. If both words are
nonempty the common anchor carries both required first
letters. If just the upper word is nonempty, the lower
track has zero steps. Its end is its start, a nonterminal
carrying a. The tile cannot be last. The end of the
lower track is the first among next starts, and therefore
equals a lower start on at least one next tile. Keep
following such a tile as long as that track has no
steps. The allocation order is finite and strictly
increases. We must reach a lower word with a first
letter, and it must be a. The reverse case is identical.

For sufficiency use one initial last tile in cases 1
and 2. In case 1 the terminal is enough. In cases 3
and 4 use the indicated two tiles in order, with just
one N edge between them. In all remaining cases the
three concatenated tracks have positive length. The
first U and L symbols agree. Choose that symbol at
the start of D as well.

Construct three paths of **intended anchors** from
one common start c to one common terminal z.
Use fresh intermediate positions, disjoint between
paths, with the indicated symbols on U and L and
arbitrary input symbols on D. Choose any total order
preserving the paths. Each end of a non-last tile
is the next start on the same path, including when
a track has zero steps there. The end of every last
track is z. Make the actual clock edges along the
paths after the first step. From c give just one
edge, to the **latest** of the three intended next
positions. For each path needing an earlier next
position add a new copy of c's symbol immediately
after c, before all the old following positions.
Give it the single clock edge to that path's
intended next position. At the first step of that
path use the set containing c and this copy. For
other steps and step-free pointers a singleton
at the intended position suffices. There is no
requirement to share a set, just to share an anchor.
Use singleton duplicates for zero lengths.

Now the first actual successor of the set at each
step is exactly the intended next anchor. This
includes paths of length one. All clock edges are
forward and every nonterminal has a successor.
Allocate tiles first, then clocks in the chosen
order. This satisfies all graph requirements.
If `K` is the sum of the three total track lengths,
the construction in the positive-length case uses
at most `2 + (K−3) + 2 = K+1` clock positions since
at least one intended next position is latest.
The proof and criterion use no bound on substitutions.

By [the graph equivalence](graph.md), the same
criterion decides the **particular equations printed
from these tests** in the given input format. The
equations are pure at one atom of order one. The
unknown has order five and the target is
`J = λg.g (λx.x)` of order four. The criterion is
not for arbitrary equations at J.

## 2. A stronger proposed repair

The following requirements are for testing an idea
mathematically. We do not assume that all can be
compiled to existing graph queries. We give the
proposed repair even these extra checks.

* Use one terminal and a clock function s, strictly
  advancing in V. On nonterminal positions s is
  nondecreasing in V. Every pointer set is a singleton.
* For a tile d, track h, and offset j through the end
  of that track on d, start at the indicated clock
  position. Follow any N path from d to a last tile.
  Make a list of positions by reading the remaining
  steps of the track from j, then all its steps at
  successive tiles, and finally the last terminal.
  Each step uses the pointer **before** that step.
  At any internal tile boundary this list therefore
  uses the next start, not the previous end. In the
  example all lengths are positive.
* Require all such lists to have the length of the
  actual clock run from the given pointer through the
  terminal. At **every** displacement q in this run,
  require the actual clock position after q steps to
  be the minimum of the positions at q over these
  lists. There is no bound on q in this test.
* For all q from zero through a prescribed bound B
  also require the **symbols** to agree at q on
  every list and on the actual clock run. We can
  further require all paths from a fixed d to have
  identical tile-index prefixes of length B, or
  through their end if shorter. The positions can
  still differ if their symbols agree.

The more stringent requirement of equality of
**positions** on every individual path at an
internal tile boundary would rule out the example.
Equality of symbols for arbitrarily large q on
a single fixed model would do so as well. The
order of the quantifiers below matters.

## 3. One fixed false instance for every finite bound

**Theorem.** There is a four-tile instance with no
correspondence solution such that **for every** B ≥ 0
there is a finite graph satisfying all of sections 1
and 2, using the same four input tiles.

Use distinct symbols a,b,c,x,y,z and these tile words.

| Tile | Upper | Lower |
|---|---|---|
| S | c | ca |
| T | ab | ba |
| Q | ax | y |
| R | az | x |

There can be no Q in a solution because y never
occurs in an upper word. There can be no R because
z never occurs in a lower word. T alone cannot start
a solution, since a differs from b. With S the only
other choice, any sequence using S has a shorter
upper word than lower word. This proves impossibility
for all sequences.

Choose n > B. Make one initial S vertex with two
outgoing N paths

```text
S   T ... T   Q
S   T ... T   R
```

using n separate T vertices on each path and
sharing only S. The final two vertices are last.
The spelling of the two paths is

```text
              upper           lower
through Q     c (ab)ⁿ a x     c (ab)ⁿ a y
through R     c (ab)ⁿ a z     c (ab)ⁿ a x .
```

Indeed `a (ba)ⁿ = (ab)ⁿ a`. All three track totals
on both paths are `M = 4n+6`. Take the common
doubled word before the last symbol, namely
`double(c (ab)ⁿ a)`, of length M−2.

Use clocks indexed by a layer r and a choice of
final letter. Put

* `Xᵣ` in every layer `0 ≤ r < M`,
* `Zᵣ` for `2 ≤ r < M`, and
* `Yᵣ` for `4 ≤ r < M`.

Order layers by r and inside each use X before Z
before Y, omitting missing positions. At layer M
put the single terminal. A clock goes to its own
next layer by s, with all three final positions
going to the terminal. This is strictly increasing
on distinct sources except for the final merge.
Until layer M−2 use the indicated common prefix
symbol at each position of that layer. In the
last two nonterminal layers use x,z,y respectively.

Use X positions throughout the initial tile, with
U going from layer 0 to 2, L to 4 and D to 3.
From then on advance by the actual track lengths
on the following choices of clocks.

| Path | U | L | D |
|---|---|---|---|
| Q path after S | X | Y | X |
| R path after S | Z | X | X |

Thus both continuations read their own doubled
words and finish at the terminal. At S the earliest
U start of the next tiles is `X₂`, the earliest L
start is `X₄` and the earliest D start is `X₃`,
just as required. Allocate S and the two paths
in any order respecting N, then all clocks in V
order. This gives a model of the base tests.

After leaving S the actual clock run agrees
pointwise with the unique remaining path at every
offset, through the terminal. At S all the paths
on each track have the same remaining length.
The X choice is the minimum at every displacement,
attained on the Q path for U, the R path for L
and both paths for D. The first possible symbol
disagreement is at layer M−2. Even from the
latest initial end at layer 4 its distance is
`M−6 = 4n > B`. Both tile paths start with S
and the next n tile indices agree. This proves
every stated check.

In particular choosing a computable finite B
from the tile input, including its maximum word
length, cannot repair these tests. The instance
does not change. Only the witness grows.
The construction also satisfies the length and
maximum parts of the weaker condition of
[the clock argument](clock.md#3-with-the-clock-condition-the-reduction-is-exact).
It violates agreement of symbols at equal remaining
length. The comparison of maxima was correct.
Its inference about letters needs further evidence.

## 4. Bounded checks and the remaining question

Run from the repository root.

```sh
python3 -B experiments/closed_children_overnight/j_five/lookahead.py
```

**PASS with Python 3.9.6.** The [test](lookahead.py)
tries two-tile inputs using the four words empty, a, b,
ab. Of the 256 inputs the criterion accepts 190,
including 34 requiring two tile vertices in the
construction. All 4,872 directed minimum comparisons
on the resulting models pass the first-sign evaluator.
For the other 66 the check only compares the criterion
to the constructive choice of tiles. The impossibility
argument is in section 1.

For n = 1,2,3,6,12, the five countermodels pass 1,800
directed comparisons. Across all starting offsets on
all tracks and all vertices, 16,307 displacements were
checked by following the displayed clock edges and
separately reading the N paths. In each model the
nearest symbol disagreement is at distance 4n. The
code reuses the finite graph routines from
[the earlier tests](clocks.py). No Lean, independent
review or full packed-term replay is claimed.

This rules out the specified finite windows even
combined with the all-distance minima. It does not
rule out **other** bounded tests. A way forward
would be a test following the same future choices
on both tracks, able to compare letters after a
branch for an unbounded distance. Merely extending
the number of agreeing steps at that branch is
insufficient.
