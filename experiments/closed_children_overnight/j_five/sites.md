# Counting opposite choices at one written call

**Ordinary theorem for review.** At the fixed
`J = λg.g (λx.x)`, order-five matching has a computable
sufficient bound on simultaneous local returns under the
following condition on the **before** inputs.

1. Look for a pair of requests that can need opposite
   projections of the same fresh slot at one dark global.
2. For each such pair require both erased global tuples to
   pass the [path test](paths.md#1-a-finite-test-on-each-inside-tuple).

Section 1 makes the condition effective. There is no test
on the initial inside inputs. The actual supplies giving g
can read several branches through g. Any number of callbacks
and any slot arities are allowed. The argument counts the
places where a variable is *bound* for unrestricted later
use, even when two requests disagree on many variables.
Only opposite choices at **one written use** need count.
The result uses the [bounded promotion lemma](promote.md).
It is conditional. The counting argument for unrestricted
erased tuples is missing.

There is also an unconditional reduction. If a proper
nonempty subset of the before requests reads some site
and each of those requests reaches it before g, one can
move that whole subset inside. The site can be under
arbitrarily many binders. The reconstruction uses two
smaller searches without extracting an open subterm.

## 1. Data and statement

Use the [finite preparation](rows.md#3-removing-nesting-from-the-input)
for repeated or nested occurrences and the [conventions
on the spare](uniform.md#1-scope-and-the-spare). Order on
the single atom o is one. At arrows take
`max(1+domain order, range order)`. Use long forms, αβη
conversion and simultaneous substitution avoiding capture.
Set `S = o → o`, `I = λx:o.x` and `g : S → o`. J has
order four. Work with a prepared list of q before requests
and r original inside requests on the same body. A before
request a gives each leading parameter a term over b,g
and asks for g I. Its dark tuple dₐ replaces g by `λu.b`.
Inside the supplies use b,p and the goal is p. The body
can access its leading parameters, called globals, and
the ground spare b. It cannot write g or p. A global has
the form

```text
y : C₁ → ... → Cₖ → o
Cᵢ = B₁ → ... → Bₘ → o         Bⱼ = oˢʲ → o .
```

Each callback i has its own list of slot arities sⱼ,
possibly empty. At a cut also allow locals of the B types.
Before they have quiet entries, namely miss D at b or a
projection πₗ. Inside additionally allow the constant hit H
at p. A ground local has no projections. Use the [positive
order](rows.md#1-terms-and-levels) including the shift
inside on before comparisons. D is least. H is greatest
inside. The available inside global tuples are the original
ones and the dₐ. Local entries may vary across tests on
the same tuple.

**Possible directions.** Fix a,y,i,j with sⱼ ≥ 2. Supply
y from dₐ. Take any tuple c of before arguments making
this y hit, with g allowed only in cᵢ. Take any sufficient
[sparse move](sparse.md#2-the-finite-menu) met by c. It has
a single quiet test δ on cᵢ. Indeed if there were no such
test, all occurrences of g could be erased. Record l if

```text
δⱼ = πₗ    and    cᵢ(δ[j := D]) misses before .                 (1)
```

Take the union over these tuples and moves. These are finite
tests on [denotable values](rows.md#2-computing-the-finite-data).
Dark arguments can be enumerated by erasing representatives.
In the long form of cᵢ with its slots free, a quiet success
follows projections first to g and then under its binder
to x. Test (1) records exactly the directions used anywhere
on that path. Compare the [test using a constant hit](retry.md#1-the-finite-test)
which only records first uses under g.

Call an unordered pair of distinct before requests eligible
if at some common y,i,j their sets contain two different
directions, one from each set. Write E for the number of
eligible pairs. The hypothesis above is that every member
of every eligible pair passes the path test **on its dₐ**.
Put

```text
K = max(1, max over y of ∑ over i of ∏ over j in i of (sⱼ+1)).
```

The inner product counts quiet tuples and is one for
an empty block. Use one for K if there are no globals.

**Bound in the search syntax.** Some successful answer, if
one exists, uses at most

```text
q + E K²                                                         (2)
```

promotions on any syntax path. A promotion retains the
fresh block of a call to y at its original arities. Other
operations can expose arbitrarily many unary names over time.
This bound concerns the syntax **before expansion**. Section 6
gives the return bound for the original problem.

## 2. Marking and moving a set of requests inside

Take a successful body M. For each before request separately
give the g's of different written global occurrences different
names. There is exactly one occurrence **of the body** whose
supply contributes the surviving g. This follows by identifying
the names in the long result, which does not remove a head.
Keep that site's actual supply and erase g at every other
global occurrence on this request. This still succeeds by
substitution. We keep this decoration as we descend. On an
inside row all occurrences get the indicated inside tuple.
There are no marks on these rows. At reconstruction we can
restore erased supplies by monotonicity. The decoration is
evidence for existence only. There is no instruction allowing
the final syntax to examine a request.

Wrap fresh unary tags around **written ground subterms**,
including under leading lambdas. As in [the reading
argument](guards.md#1-terms-and-readings), a successful before
result in this experiment has form

```text
W (g (λx.V x))
```

where W,V are words of tags. Indeed replacing all the tags
by I leaves a long form with precisely those tags deleted.
A site is read if its tag occurs in either word, early if
it occurs in W, and late only if it occurs in V alone.
A site read both ways is early. Making the outer tag of
a read site constantly b kills the hit. At sites not read,
doing this simultaneously preserves success and the other
readings. This includes multiple copies with different
dynamic arguments. Use distinct tags for distinct *positions*.

**Moving rule.** Suppose the before set at this cut is Q,
the inside list is R, and precisely the members of a
nonempty proper subset T of Q read a certain site.
If all of T read it early, take two subproblems.

* Solve T before and all of R inside by a body D₀.
* Use a fresh unary u in a body B. Keep Q outside T with
  u missed, and R with u a hit. For each a in T add just
  an inside test on dₐ with the old quiet entries unchanged
  and u a hit.

Both have fewer before requests. M itself works for the
first. For the second, replace the whole site by `u b`.
The before rows left do not read it. On R its new result
is greatest. On an added test the **first** occurrence
in W returns p, so erasing g leaves p. This is substitution
in the tagged conversion. It is immaterial what binders
enclose this site.

Conversely substitute `λz.D₀` for u in B using a fresh z.
At the retained before requests it dominates a miss.
On R it gives a hit. For a in T substitute g I for p
in its new successful inside conversion. No earlier local
is a hit there, so the only change is u, now constantly
g I. This is D₀'s value on a. Restore the erased globals
of B to obtain success. This also works if B duplicates u
under binders. Keep the reconstruction as one fixed operation
with two children, without copying D₀ into B in the search.

Earliness matters. With `e h = g h` the site at the body
of the argument in `e (λx.x)` is read only under g. Plugging
a fresh copy of g I there gives `g (λx.g I)`. The first
subproblem by itself cannot repair this loss of x.

## 3. Following a site upwards

At a global head y use [sparse moves](sparse.md) on the
decorated applications. At the marked head for a request,
its arguments are dark, so shifted tests alone suffice
by the [erased argument lemma](sparse.md#1-inside-observations-of-an-erased-argument).
At any other head y, the one argument containing the mark
receives the single quiet before test. There can also be
inside tests on any of the children. Apply the same rule
independently on all before requests. Inside only gives
inside tests. At a local head follow its actual projection
or discharge a hit. Do not replace a shifted test by an
initial inside supply.

**Lifting lemma.** If a before request continues into a
child, every site read in the child body on that quiet
test is read on this request in the parent body.

At an assigned local this is immediate. At a global, fix
the actual successful tuple and a met move. Suppose we
replace a site read on the continuing test by b. The
tuple of arguments decreases in the positive order, and
the quiet hit is lost. If the application of y still hit,
take a met sufficient move on the decreased tuple. There
must again be one quiet test on this same child, since
y and all the other arguments are dark. This second
move was also met on the original tuple.

By [uniqueness of the two endpoints](retry.md#2-the-projection-is-intrinsic-to-the-call),
each met move on the original tuple takes the same path
in the normalized continuing argument with its slots
free. This needs both the particular g and the particular
occurrence of its bound x. To recall why, distinguish all
g's in the normalized arguments. Erasing all but the g
on a quiet path keeps that path and every shifted test,
so sufficiency forces that g to be the survivor. Give its
distinct occurrences of x separate ground binders and
use a new rigid head accepting this larger function.
Identifying the binders restores g without deleting any
rigid head. The whole result therefore returns just
one binder under the new head. Using b in all positions
except the quiet path's x preserves the move, so it must
be that binder.

Now leave a unary tag at the site in question when
normalizing the continuing argument with its slots free.
Removing that tag by I simply deletes unary nodes.
Therefore both quiet tests read the tag on the same path,
even if normalization copied it. Replacing it by constant
b kills both quiet hits. This contradicts the second
move on the decreased tuple. Hence cutting the site
kills the parent hit too, as required.

The argument lifts *membership* in the reading. It does
not require either the order of the tags or the first
phase of a read to stay the same.

## 4. Keeping a block only for a conflict at one site

Work down the successful decorated syntax, taking the
moving rule whenever available. When Q is empty finish
by [inside synthesis](cuts.md#2-a-finite-obstruction).
At a global call where every child loses at least one
before request allow a promotion immediately. Otherwise
there is one child receiving all of Q. Its successful
body N has old locals and a new quiet block on Q, and
an actual inside list R′. Use the following rule on N.

For each written use of a fresh branching f, inspect
the before requests reading that **particular** site.
At such a read f must project, and just its selected
ground argument site is read at that application.
Indeed a miss there would already give b. On a quiet
test all copies at this written use have the very same
projection. A selected argument has the same early or
late status as the head there, by giving the two adjacent
tags distinct names.

If two readers choose different directions at this use,
call it a conflict. The readers of either selected arm
are a nonempty proper subset of Q. If all readers of
either arm are early, promote the call and apply section 2
in N to that arm. This promotion is followed immediately
by a loss of before requests on each continuing branch.
Otherwise choose one **late-only** reader on each of two
opposing arms. Promote the call and charge it to those
two requests and the two argument sites. Each projection
is recorded by (1). Indeed changing this slot to a miss
cuts all its uses, including the read site, so the quiet
hit is lost. Hence the pair is eligible. It suffices to
pick one such conflict in the entire new block.

**If no conflict occurs, no promotion is needed.** Choose
a single common answer A to R′ using the original variables
of N, including the raw block. This exists since N succeeds.
For an empty list take b. Give the continuing body one unary
variable per fresh branching slot and direction, implemented
inside the callback by

```text
v_f,l = λz. f A ... A z A ... A                   (z in position l).
```

At each written use of f choose the direction l used there,
or any l if unread throughout Q. Replace the application by
v_f,l on just the transformed l-th child. **Different uses
of f may take different l.** Pass a unary slot unchanged
and encode a ground slot w by `λz.w` applied to b.

Before, promise I for v_f,l if f projects to l, and D
otherwise. For each request the only changed applications
are those giving D at unread sites. Projecting to l has
exactly the old effect. Thus the new body succeeds on
these promises and a read at any surviving position
came from a read at the corresponding old position.
To see this with nested occurrences, first cut all
mismatches to b using their tags and then reduce the
remaining projections. Even a surviving tag **at**
a mismatch cannot be read, since its application would
give b. The implementations dominate the promises also
on shifting.

On R′ use the actual unary entries. When f projects to l
the unary passes. At a different projection it hits
because A hits. An H stays a hit and a D stays a miss.
The replacement thus preserves or improves every inside
application, pointwise in all the arguments. This is why
it works below unknown binders even if the inside test
reads the discarded arms. The implementations for A
are chosen before transforming N.

As an example, put `L = λx z.x`, `R = λx z.z`, and
consider the body

```text
y (λf h. e (λx.f x b) (λz.f b z)) .
```

Use `y c = c L I` with `e u v = g u` on one request, and
`y c = c R I` with `e u v = g v` on another. Both hit,
and both uses are under g when read. Keep the first
direction at the first site and the second at the second.
One fixed direction for both sites would fail. In contrast,
using `e (λx.f x x) (λz.f b z)` and `e u v = g u` on
both requests makes the conflict occur at one site.
The rule then allows a promotion. This particular example
also has a simpler solution by ignoring f.

## 5. Counting the charges

**Path cover.** For an eligible request a, all the read
ground sites in its original decorated body can be covered
by at most K chains of written ancestors. To prove this,
substitute `λv.v b` for g in the successful tagged conversion.
This leaves precisely W and V concatenated on b. Every
unmarked occurrence now uses the dark tuple dₐ. Just
one written global site may deviate from that tuple.

Here are the details of the path argument at this exception.
Normalize the arguments of a head separately with their
slot blocks free. This gives a forest of first-order trees
over the slots, b and the unary tags. Give copied tags
distinct temporary names. At an ordinary global, passing
the path test puts all surviving tags in this forest on
one path of one argument. All are seen together on one
quiet tuple, by the [deepest tag argument](paths.md#why-this-tests-arbitrary-terms).
This local reasoning uses only the supplied **head** and
the normalized forest. It still applies when an argument
contains the exceptional occurrence.

At the exception the new head supply also uses b alone.
Each single surviving tag in its forest can still be seen
on **some** quiet tuple of its own argument. Make just
that tag constantly p and all other tags identities.
The result is p. If no quiet assignment exposed the tag,
every argument would send safe inputs to safe outputs,
where safe means b at ground and preservation of safety
at arrows. Safe denotable slot inputs are exactly misses
and projections. The supply over b preserves safety by
induction, a contradiction. A quiet assignment returning p
in this experiment reads the tag in the original forest.
Undo the temporary names. There are at most K choices
of argument and quiet assignment together.

Induct now on the written body. An assigned local takes
at most one child. At ordinary heads use the one selected
child test above. At the exception there is no exception
below it, so each of its at most K tests sees a chain
by the ordinary path lemma. Include any tags at the head
itself in the cover. This proves the claim with one
exception even in the presence of duplication.

**Injection into pairs of chains.** Follow one path of
the constructed expression, before expanding its operations.
A before request can disappear but cannot reappear.
For every charge, trace its two read argument sites back
to the initial body. They are read there, by section 3
and the preservation of reads in section 4. Section 2
also preserves this property. Its first subproblem reuses
the body, and on the before rows of the second only an
unread subtree was removed. The auxiliary unary applications
`u b` cannot contribute new branching uses.

These traces preserve the order of the retained syntax
positions and preserve different arms of a retained
branching use. In detail, descent enters one subtree.
The unary replacements only keep one old arm, with
no copying in the new body. A moving step on one path
either retains the body or replaces one whole site by
`u b`. No step introduces a new use of a branching slot
into a continuing body. In particular two charged heads
on a path came from distinct written positions. Each was
bound by a *fresh* block of a different global call,
and the binder of a charged head is already an older
binder on any further descent. This reasoning does not
count copies in the final printed lambda term.

Fix the pair a,a′ and fix covers for their initial readings.
Choose one chain containing each charged argument site,
in the order a,a′. The same two chains cannot serve twice.
Indeed the heads of two such conflicts would have to be
comparable since their a-arguments are comparable. If
one head lies below the other it lies in **one** arm.
Its two charged arguments cannot then both be comparable
to their respective earlier arm sites, since the latter
are in two disjoint arms. This applies whichever head
is above the other.

There are at most E K² such charges on the path. The
other promotions cost a decrease of |Q|, at most q times,
including departures into inside-only children. This
proves (2). Without the path hypothesis the injection
still works with the actual chain covers for the given
body. Their sizes are then uncontrolled.

## 6. From syntax to returns

For clarity the representation proof terminates even
without using (2). Follow the moves on the given body.
A moving step reduces |Q| on both children. Descending
a global reduces the depth in global heads, since only
unary applications and b are introduced into a continuing
body. At a local head the ordinary syntax decreases.
Use these three measures lexicographically. The old
locals at a cut have a fixed assignment for each before
request and the whole inside list is kept with the
prescribed changes. At reconstruction each recursive
answer suffices on that list. A marked test used a
smaller supply only where permitted by the positive
order. There is no demand on a new answer to reproduce
the decoration of an erased head below the cut.

The construction uses a finite list of operations with
unary parameters, plus promotions as in
[the bounded calculation](promote.md#1-syntax-and-invariant).
A moving step is `B (λz.D₀)`. A global step without
promotion binds the original slots internally, calls
its continuing hole on the indicated unary functions,
and uses inside answers in the other arguments. A
promoted slot used as a head takes ordinary ground
children. Old unary names may form words. All inside
auxiliaries have [bounded shape apart from those
words](colours.md#3-a-finite-list-of-operations-for-the-syntax).
For this application count the raw slots retained by
(2) and the single new block in the finite part of
the auxiliary's input. There are finitely many such
slots of bounded arities. The extra parameters of
moving steps are unary. Include all the resulting
operation shapes. There is no need to guess which
requests an occurrence will serve during this search.

Use [promotion with budget (2)](promote.md) to decide
existence and print an answer. The terms implementing
operations can always be expanded, and the calculation
checks the original requests. In the pure convention
check inhabitation of the original type even for an empty
list and replace b by the body of a pure inhabitant under
fresh binders. This cannot harm a positive test. For
open substitutions collapse extra atoms and close
extra names by spares as in the preparation.

On success normalize the expanded answer. Let h be
its height in ground heads and m ≥ 1 bound the total
number of child tests in one [single-source move](tokens.md)
for the original types. Then

```text
(q+r) mʰ
```

bounds all simultaneous requests across a cut of a
successful derivation, hence also the local returns.
On failure use zero. Take the maximum over the finite
preparation as needed. This is a computable sufficient
bound under the stated condition. It uses a terminating
decision procedure before counting the printed answer.

## 7. Bounded checks

Run from the repository root with Python 3.9.6.

```sh
python3 -B experiments/closed_children_overnight/j_five/sites.py
```

The [program](sites.py) closes pairs of tables before
and after cutting any ground subtrees to b. For one
binary and one unary slot this gives 105 inside pairs
and 187 before pairs. The inside calculation also
gives the path to the bound variable in a g argument.
Nested g there cannot return the binder, so counts
as a miss. For each of the [285 productive dark
supplies](catalogue.md) it checks the lifting implication
on every successful first component with each listed
quiet move.

| After cutting | Number |
|---|---:|
| Application and quiet test both hit | 14,136 |
| Only quiet test hits | 900 |
| Only application hits | 0 |
| Both miss | 24,745 |

On (1), three supplies have no directions for the
binary slot, 38 have just L, 38 just R and 206 both.
The program also checks 20 before readings for the
two examples, 32 inside comparisons and 14 tests of
the moving rule including a duplicated argument
and a late failure. Typed examples compare long
normalization, a three-value observer and direct
head reduction. These are bounded checks. Neither
the general theorem nor the search is verified in Lean.
