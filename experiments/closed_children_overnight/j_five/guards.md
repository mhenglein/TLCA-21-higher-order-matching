# A return test per pair of inputs

**Draft ordinary theorem at order five.** Suppose a mixed cut has
q before requests and n different global inputs inside. There is
a reduction to at most **q n inside requests** under either of
two finite tests.

1. Every inside input passes the [path test](paths.md#1-a-finite-test-on-each-inside-tuple).
   This improves the earlier bound `q n (2n+1)`.
2. Look through g on the **before** inputs. Each resulting input
   must pass the path test. With one before input there is now
   **no condition on any inside input**. With several, use the
   compatibility test in section 2. Identical before globals
   always meet that test. The projections of local variables
   can disagree.

The input count n concerns the globals only. Any number of
rows may use each tuple with different local values. In fact at
a cut one can use `w n`, where w is the maximum number of before
rows pairwise disagreeing on a projection. With no disagreement
take w = 1. The tests give a computable bound on simultaneous
local returns for the [original moves](tokens.md) in section 5.

There are two ideas. The path restriction can come from which
written places the before requests still need. And a later
test can cover an earlier successful stop by **checking all its
ancestors again**. Only maximal paths need to be retained. The
bound refers to a search allowing this replacement step. The
[lower bound on the original moves](sharp.md) still applies.

## 1. Terms and readings

Use [the two levels](rows.md#1-terms-and-levels), pure simply
typed terms on one atom o of order one, arrow order the maximum
of one plus the domain order and the range order, long forms
modulo αβη and capture-free substitution. The target
`J = λg.g (λx.x)` has order four. Unknowns have order at most
five. At a cut the required term M has ground type. It may use
the globals of order at most four, old locals of types `oʳ → o`
(including ground), and a spare b. Use the following requests.

* A before row in Q wants `g I`, where I is identity. Its global
  tuple is supplied over b,g. Its locals are projections or
  misses, constantly b.
* A row in R wants the fresh ground p inside. Its globals are
  over b,p, since g may be erased inside. Each old local is a
  projection, a miss or a hit, constantly p. No uniqueness of
  the hit is needed.

M has no direct access to g or p. Assume it succeeds. By the
[inside decision](cuts.md#2-a-finite-obstruction) we can also
find a single answer A to R alone. Use an auxiliary ground h
with a miss before and a hit inside. Implement it later by A.
Inside, replacing a ground subterm by a hit can only help,
even under binders. This uses the positive order at that level.
Before, no step here compares a projection with a constant hit.

A site is a *written application* of an old local, including
ground uses. Put a fresh unary tag around each such site.
Read tags in the resulting normal form, outside first. For
each fixed inside row this is a word of tags on b or p. For
a successful before row the tagged form is exactly

```text
U (g (λx. V x))
```

with U,V words of tags. Indeed deleting the tags by identity
must give `g I`. At ground type no other heads besides b, g,
the tags and a ground binder are possible. Thus to obtain
the before reading UV one may substitute `λk.k b` for g.
Write `a*` for this change to the global tuple of a before
row a. It is the [look through g](nested.md#6-a-second-decision-theorem-without-nesting)
operation. Use fixed term representatives. This is an analysis
of the **reading**, never a replacement for success at g.

Every strict old-local ancestor of a read site has been read
first, and has projected towards it. A miss, constant hit or
wrong projection there removes the descendant entirely.
Making the ancestor tag constant b also removes it. A descendant
read before the ancestor would survive this last substitution,
which proves the order assertion. Repeated calls can copy a
site. They cannot introduce another occurrence of its name in
the syntax. First readings throughout this proof are by site.

Recall the [path lemma](paths.md#why-this-tests-arbitrary-terms).
For a fixed tuple over b,p passing the test, any one reading
uses sites that are pairwise comparable by ancestry in the
written syntax. The lemma applies to arbitrary assignments
of older locals by projections and constants. Its finite test
tries two incomparable unary tags in a forest of first-order
bodies at each global. It uses closure on the four subsets of
those tags. A path can be read repeatedly.

## 2. Keep the sites the before rows need

For each written site s let P(s) be the before rows actually
reading it in section 1. They must project there. At each
site with P(s) empty replace its whole application by h.
For any retained site use a separate variable of its arity.
Give this variable its prescribed projection on P(s) and a
miss elsewhere before. Replace any child selected by no
member of P(s) by h. Recurse on the other children. Let N be
the resulting term. It has no more ground heads than M.

For a before row, changing unread sites to misses preserves
the answer by the tagged form. To see this even with copies,
set their outer tags to constant b and the rest to identity.
The answer is unchanged. At read sites keep the exact projection.
Changing unselected children then does nothing. Thus N passes
the new before tests. Inside initially use the old entries at
the retained sites. The only change to the calculation is
replacement at some places by p. So N still succeeds on R.

Here is the condition used in the rest of the proof.

> On each original inside row, the sites read in this N form a
> chain of written ancestors.

It holds immediately in case 1. In case 2 suppose first there
is just one before row. Every retained site was read on it.
These sites already lie on one chain by the path lemma for
`a*`. Thus even arbitrary inside inputs can see only one chain.

### Compatibility with several before rows

Require all `a*` to pass the path test. One sufficient additional
condition is that no pair `a*,c*` can select different holes
of one binary ground query over the globals, as in the
[older test](nested.md#6-a-second-decision-theorem-without-nesting).
Only the before inputs need satisfy this. The following weaker
test also suffices.

For each distinct pair a,c of before rows and every **nonpassing**
inside input t, put `t° = t[p := b]`. Ask if one term E over
the globals, b and two unary variables red and blue can return
the pin p in all four rows below. Use `K z = λu.z`.

| Globals | red | blue |
|---|---|---|
| `a*` | K p | K b |
| `c*` | K b | K p |
| `t°` | K p | I |
| `t°` | I | K p |

Require **no** such E. This is an effective inside-only
question. Use the same projection-target decision based on
Padovani's cellularization as in the
[finite query test](cuts.md#1-a-fixed-finite-family-of-global-tests),
now with two further formal unary inputs. There is no new
before search in this check. The first two rows alone would
give a binary separating query by using constants at the two
holes. In particular they are impossible for identical tuples.

**Proof.** If one inside row read incomparable sites s,r, its
tuple t must be nonpassing. Choose before rows a in P(s)
and c in P(r). They are distinct because each before reading is a chain. To build
E, assign N's separate variables as on this inside row, changing
all pin constants to misses, also at h. Leave the global
parameters free. Wrap s in red and r in blue, and use no other
tags.

On t erasing p preserves both readings. Giving either tag
constant p and leaving the other identity yields p. On `a*`
every old site read strictly before the first s was a strict
ancestor of s. Indeed the reading was a chain, and descendants
cannot come first. The inside row projects at all those
ancestors exactly as a does. Hence the first s is still reached,
and blue cannot intervene first.

More explicitly, specialize N at `a*` with h missed. Supply
only the projections at the strict old ancestors of s. Leave
all other site variables **free at their actual types**.
The normal ground head is s. To see it, replace these free
variables by constant functions returning distinct fresh
ground names. This selects the first site outside the
ancestors in the tagged reading, namely s. Only an open
head s could give that name. This also proves that changing
the other entries cannot interfere with the red test.
Wrapping a site amounts to composing its separate variable
with its tag. No open body is substituted for a ground name
under a binder. The same reasoning at `c*` gives the blue
test. This constructs the forbidden E and proves the condition.

## 3. Take only maximal records

Fix one represented inside tuple t. For each row on t, record
the **first** readings in N, with the entries at these sites.
They form a chain by section 2. Record projections until one
of the following ends the path.

* A hit at s. Also record a hit at s for a projection selecting
  a child unsupported by P(s), since that child was replaced by h.
* A terminal. There is no further site before a pin from the
  globals or h. Keep all projections up to this point.

No miss is read on a successful row. Every listed projection
selects a supported slot. Earlier projections are exactly those
leading down the strict old ancestors of the next site. For
fixed t and previously recorded projections the next new site,
or termination, is determined. To prove this, supply h as p and
those projections, leaving the other site variables free. The
open ground head selects the next site or is the final pin, by
the same fresh-name argument as in section 2. Repetition of a
previously fixed site cannot change its entry.

One record extends another if they agree, or if it agrees up
to a final hit and continues by a projection at **that very
site**. A terminal has no proper extension. Retain all maximal
records for t. Every record has a retained extension by finiteness.

For each retained record make **one** t test on N. Supply the
indicated projections, the final hit if present, and a hit at h
in the terminal case. Miss everywhere else. This suffices by
the open-head calculation, including when the hit replaces
an unsupported projection. At an open head s, changing h
from p to b is harmless. Leaving the ground h free first,
only an s head could become s when setting h to p.
With a terminal one may give h
a hit even if the pin is from the globals.

**Counting.** Give a record a before witness as follows.

* For a final hit, choose any member of P at that site.
* For a terminal with a last projection, choose a member of P
  giving that projection there.
* For a terminal with no projections, choose any before row.

These choices exist. The witness projects as recorded at
**every** listed projection, since all earlier ones are strict
ancestors of the last site. Two different maximal records for
t must first differ at **two different projections at the
same site**. Determinacy excludes different next sites and
a terminal against a continuation. A hit against a projection
would be a proper extension. Consequently their before
witnesses disagree on an original local where both project.

Join two members of Q if they give different projections at
the same old local. Let w be the size of a
largest complete subgraph, including a singleton. This finite
number is at most q. There are at most w maximal records per
t and at most w n retained tests. The argument works with
branching, repeated queries and different global reads on t.

## 4. Replay the ancestors

The smaller tests have a solution N. We must go in the other
direction for **every** solution to those tests. A hit in a
short record may have been dropped altogether. This is the
reason to guard each operation with all its ancestors.

For a retained site s of arity r make an implementation with
r fresh ground inputs. Follow the strict old ancestors of s
in syntax order. At each use its **original** variable with the
rest of this expression in the slot leading to s and h in
every other slot. At s itself use the original variable, with
its corresponding ground input in every supported slot and
h in the other slots. Abstract the r inputs.
Finally implement h by A in the old context.

* On a row in P(s) this gives exactly the required projection.
  Every guard uses its continuing slot. On a row outside P(s)
  the promise was only a miss.
* On an old inside row choose any maximal extension of its
  record. Up to its stop the guarded implementations return
  precisely the recorded projections. At a hit, the old variable
  is constant p or selects h at an unsupported slot. Thus the
  implementation gives p. **Every further site on the extension
  has this stop among its guards.** Its implementation also
  gives p. This dominates any further projection or required
  hit. With a terminal, h is available from A.

So the implemented columns dominate the promised ones for
each old row and its associated test. Substitute simultaneously,
using fresh binders, in any answer to the smaller problem.
The [substitution lemma](rows.md#1-terms-and-levels) gives
success at the cut. In particular this is valid for copies
made by β-reduction. This construction does not require that
the new answer visit its variables in the same order as N.

### Why the evidence of a path matters

A site incomparable with an earlier stopping site need not
have that earlier variable available before. It may have a
miss there. Nor must different tuples agree on which other
sites are read before it. A guard for one order can then
destroy another test. The [three-input example](triangle.md)
illustrates a difficulty of this kind. Arbitrary words of
first occurrences do not justify the preceding replay.

## 5. Finite search and the original bound

Keep each before tuple of globals fixed, and include all
erased before tuples with the original inside tuples in the
finite menu of n inputs. Impose case 1 or case 2 on this
menu, including the compatibility test for case 2. Any
subset of surviving rows inherits these conditions. For
case 1 with one before row one may use the earlier
[exception for its erased tuple](paths.md#5-finite-search-and-the-original-returns).

For m initial rows of which q₀ are before, use

```text
B = max(1, q₀ (1 + n))
L = max(m, K B)
```

where K ≥ 1 bounds the tests to any child per row of the
[sparse moves](sparse.md#2-the-finite-menu). Use the finite
table of [the earlier path search](paths.md#5-finite-search-and-the-original-returns)
with this B,L. In detail, solve an all-inside list by the
inside decision. Up to B total rows, try ordinary steps. A
before request has at most one before continuation with the
same global tuple. Local projections and misses can change
on the newly bound variables. The other rows passed by this
request are inside with its erased globals. Inside moves keep
the old supplied entries and globals. Thus no step exceeds L.

On a larger mixed list use the finite replacement certificate
of [the path search](paths.md#4-return-from-the-smaller-list).
Keep Q with its globals. Guess at most w n inside rows on the
same allowed tuples and associate each old inside row to one
of the same tuple. Guess the new before entries on local
variables as projections or misses. Allow old arities and
ground variables. Identify equal columns, at most `(r+2)^L`
for each arity r. Check R alone first. For each new column
test for an implementation by finite closure of first-order
trees over old locals, b, h and its own ground inputs. With
the old row entries supplied, the answers are b, p or one
of those inputs. Check projection equality on required before
coordinates and domination of every associated entry inside.
Section 4 supplies such implementations without knowing them
in advance. Identical new columns can use one implementation.

Use least closure. Each successful insertion has a finite
term by these constructions. For completeness induct first
on ground head count in a common answer and then on number
of rows. Ordinary moves witnessed by the answer decrease
the first count in each required child. Reduction on a large
list does not increase this count and strictly decreases
the second. Expansion by A and the possibly longer guards
is used only for reconstruction. It does not enter the
decrease. This proves termination and both directions.

For [single-source moves](tokens.md) on the original inputs
use zero as the sufficient bound if negative. If positive,
construct an actual long witness by the search. Let D be
its ground head depth and K₀ ≥ 1 a per-child per-row bound
for those original menus. Their completeness proof supplies
a derivation with at most **`m K₀^D` simultaneous rows**,
including the local returns, on that witness. Use the original
source choices obtained by tagging it. This step does not
interpret the smaller test lists as single-source moves.

For a closed pure answer first check pure ground inhabitation
in the leading context. If it holds, replace b in the answer
by a ground inhabitant there before computing D. In the
unrestricted case close extra names to spares and extra atoms
to o as in [the reduction](rows.md#1-terms-and-levels).
For nested inputs use [its finite list of alternatives](rows.md#3-removing-nesting-from-the-input)
first. A failed hypothesis on a list gives no negative verdict.

## 6. Two before rows, three inputs reading across branches

Let `S = o → o` and `P = o → o → o`. Use L,R for the two
projections, Z for K b, and

```text
C = P → S → S → o                    order 3
Y = C → o                            order 4
X : Y → S → P → S → S → o → o        order 5
```

At this cut only y is global. The five old locals are a,j,u,r,d
in that order. Take the body

```text
y (λf v w. f (a (j (u (v (w d))) (v (u (w d)))))
              (r (v d)))
```

Use two before rows with a,u identity, j respectively L,R,
and r,d missed. Their common supply is

```text
y₀ c = g (λx.c L I (K x)).
```

Both give `g I`. Looking through g gives `c L I Z`, which
passes the path test. A single call supplies projections or
a miss, so the forest reading selects at most one chain.

For the inside tuples use these supplies.

```text
t₀ c = c L (λz.c R (K z) I) Z
t₁ c = c L (λz.c R (K z) I) I
t₂ c = c R (λz.c L (K z) I) I
t₃ c = c L I Z
```

The first three read both incomparable tags in
`c f v w = f (red (v b)) (blue (v b))`. The first two read
red then blue, the third blue then red. In particular neither
the inside path condition nor the earlier [argument block
test](orders.md#3-the-block-test) holds. The four tuples are
distinct even on inside hit tests. The fourth is included to
give a stop at a variable instead of h.

As original inside rows use **all** entries on which the
displayed body succeeds. These are finite lists of 106, 108,
108 and 102 rows. Each original local has a miss somewhere.
For example t₂ has a success with only r hitting and all other
locals missed. On t₀ one may hit already at a. On the erased
before tuple y is constantly b. A ground query on y returning
a hole there must already have it at the head. It cannot
split these tuples. This is a worked cut, with no claim
that the entire list must be reached in a minimum solution
of a smaller input.

Pruning gives

```text
y (λf v w. f (a (j (u₀ (v (w h))) (v (u₁ (w h))))) h).
```

On the first before row keep only the u₀ projection, and on
the second only u₁. For the inside tests below use + for a
constant hit and – for a miss.

| Tuple | a | j | u₀ | u₁ | h |
|---|---|---|---|---|---|
| t₀,t₁ each | I | L | I | – | + |
| t₀,t₁ each | I | R | – | – | + |
| t₂ | – | – | – | – | + |
| t₃ | I | L | + | – | – |
| t₃ | I | R | – | + | – |

These are seven tests. At t₀,t₁ the restart at v reads h,
so in the right arm u₁ is never needed. At t₂ the first
choice reads h immediately. At t₃ one of the u's is required.
Use these implementations, with h supplied by a common
inside answer.

```text
a′ z     = a z
j′ x y   = a (j x y)
u₀′ z    = a (j (u z) h)
u₁′ z    = a (j h (u z))
```

For example a t₃ row hitting at a may miss at j and u.
The left-arm test is still covered. Both j′ and u₀′ hit
at their first guard. For these example rows the original
term itself is one inside answer by definition. The decision
uses the independent inside test on an input list and need
not be given a mixed answer.

## 7. Checks and boundary

From the repository root run

```sh
python3 -B experiments/closed_children_overnight/j_five/guards.py
```

With Python 3.9.6 the [program](guards.py) checks all 289
ordered pairs and one triple of before rows on the earlier
[path sample](paths.py). It covers 132,820 original inside
rows. There are 193,990 associations to maximal records,
including 181,964 proper extensions. One row can have several
extensions. It checks every such association, the projection
guards and the pairwise disagreement bound. In 107 choices
of before rows the bound uses fewer than q witnesses per
inside tuple.

On section 6 it checks all 864 original inside entries, all
424 positive reconstructions and their coverage by the seven
tests, both before rows in three forms, the seven tests and
seven negative changes. That makes 1,308 typed checks by
long normalization and finite evaluation. There are also
three open readings, twelve bits distinguishing the supplies
and eleven products by normalization with the [J construction](../../../research/fixed_target/child.md).

These bounded checks do not implement the general table
search. No Lean check or independent review is claimed.
The proof leaves open the case where an inside reading can
combine incomparable sites that the before tests actually
need. In particular both sides can fail the path test.
