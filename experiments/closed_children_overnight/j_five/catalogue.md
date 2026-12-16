# Four probes for one binary and one unary slot

**A finite lemma for the [return bound](ray.md).** Let
`P = o → o → o`, `S = o → o`, `C = P → S → o`
and `Y = C → o`. Use a single atom o of order one, arrow
order `max(1 + domain order, range order)`, long forms and
capture-free simultaneous substitution up to αβη conversion.
The orders of P,S,C,Y are 2,2,3,4. A body abstracted over
a parameter of type Y has order at least five.

Use the [two levels](rows.md#1-terms-and-levels) with ground
spare b, `I = λx.x` and before name `g : S → o`. For a dark
supply y of type Y over b, form the following two pairs of
**inside** tests. A hit is p.

| Plain callback on f,h | Callback with one extra node |
|---|---|
| `f p b` | `f p (h b)` |
| `f b p` | `f (h b) p` |

The before condition in [the path proof](ray.md) holds for
this y **if and only if** it gives the same hit bit within
each pair. In particular for matching at `J = λg.g I`, when
all order-four parameters have type Y it suffices for these
two equalities to hold on every erased before supply. There
is no condition on inside supplies. The conclusion there
is a computable sufficient bound on simultaneous local
returns. A failed equality tests one proof method. It
does not exclude a bound or a solution.

The result follows by finite closure below. The [check](catalogue.py)
covers 285 productive dark tables jointly before and inside.
Of these, 115 pass. The remaining 170 have a forced change
of branch. This is an ordinary proof with a finite Python
calculation, for review. There is no Lean verification.

## 1. The property being tested

A quiet slot assignment is a tuple δ of projections or
misses. At every successful before application `y c` require
a sufficient [sparse move](sparse.md) met by c, with one
quiet test δ before and a set of shifted tests. Sufficiency
means that every before callback meeting all these positive
tests still makes y return `g I`. A dark y must have a
continuation. Erasing c preserves all shifted tests but
cannot produce g. In the required move no shifted test
projects differently from δ at any slot where both project.
A shifted test must include a hit, since the callback has
no p on erasure.

There is also a direct formulation for any list of slots.
In the before tree of c retain one path from the root to
a first g. At each node on this path replace all other
branches by b. Keep the whole argument under the final g.
An agreeing move exists exactly when **one such pruning
succeeds at y**.

Indeed an agreeing move determines a successful path by
δ. Every shifted hit must stop along that path before g.
Pruning preserves all the tests, hence success. Conversely
take a sparse move met by the pruned callback. Its before
test must follow the retained path. Each shifted test
uses the path projections up to a hit, since leaving the
path for b would fail. Retain these entries up to that
hit, setting all other coordinates to misses. A repeated
slot before the hit already has a unique choice of child.
The smaller tests imply the original ones by monotonicity
and still hold on c. This proves the claim.

A changed bit in the table at the top immediately violates
this criterion. A dark y is monotone, so only a change from
miss to hit is possible. Replace p in that pair by `g I`.
The same change occurs before, by substitution for p in a
ground expression over b,p. The only path to g removes the
extra node. The converse requires showing there are no
other causes of failure. Here the particular type C matters.

## 2. Joint calculation at the two levels

Write a productive dark supply as

```text
λc.c (λl r.E) (λi.F).
```

The only other possible head is b, which always misses.
All ground subexpressions over c and extra ground names
have this same grammar, with b or a name as alternatives
to c. We describe the exact tables computed at these
subexpressions. Use D for a slot miss, H for a slot hit
and L,R,I for the three projections at their respective
types.

There are [45 before and 24 inside callbacks](rows.py).
The first free slot at the root is visible even after
erasing g or p, by testing one slot at H and the other
at D. For a nonconstant rooted tree this tells the first
slot. The two groups are as follows.

| First slot | Before | Inside | Common upper tree after erasure |
|---|---:|---:|---|
| f | 25 | 16 | `f (h b) (h b)` |
| h | 9 | 6 | `h (f b b)` |

Use the inside order for the last column. These bounds
follow by removing repeated queries along a path, keeping
the earlier choice of child. The remaining cases are 11
before callbacks headed by g or b, and the two constant
inside callbacks. In counting before callbacks we count
tables, so the constantly failing g case and b coincide.

**One name in each group.** On any set of the before
and inside callbacks in one group, a fixed open ground
expression can return at most one distinct free ground
name other than b and the supplied symbols. Indeed erasing
g and p everywhere preserves a returned free name. Give
p to one such name and b to every other name in the erased
expression. Monotonicity makes it hit also on the common
upper tree. A second returnable name would give another
hit there with p given only to the second name. The normal
form with all names free at that upper tree can only be
b or one name, a contradiction.

For one group therefore close tables with **one** optional
free name X. Each cell gives miss, hit or X. To evaluate
a combined expression

```text
c (λl r.E) (λi.F)
```

in a cell, choose independently to keep the label of E
free or bind it to l or r, and to keep the label of F free
or bind it to i. A bound label gives the indicated projection.
There are two tests at the given callback.

1. Erase g or p, turn both former constant outcomes into
   misses, retain the projections, and let a free X be a
   hit. Success is exactly returning X. Indeed erasure
   replaces a g head or p by b and cannot expose a name.
2. Otherwise set X to b in the original expression. Use
   the original callback's current-level bit with these
   slot outcomes to distinguish hit and miss.

For the second test a possible g-headed expression in
a slot can contain free ground variables. They cannot
supply the g binder's own argument under capture-free
before substitution. Thus the constant classification
in [the two-level argument](rows.md#1-terms-and-levels)
applies. In the first test every such g head erases.

Start with b and X. Iterate this operation to closure,
retaining representatives. Every output is represented
by the displayed syntax. Conversely when reading a term
with many names, any name never returned in a group can
be replaced by b there. This preserves X and all constant
outcomes even under ground assignments by the same
classification. At a combination the two child labels
may stand for different free names. Identify the remaining
free ones with X after binding. This preserves the table
up to renaming, since the parent can return at most one
of them. This proves completeness by induction, including
the case where a child uses one of its own bound names.
The closure sizes on the two groups are 22 and 8, of
which 17 and 6 have no free name returned.

## 3. Literal projections at the root

At a before callback with g or b at the root, every
c-headed subexpression has **no** projection result.
Each argument of the outermost c is a literal projection
or a constant at this callback. A constant may itself
hit before. Its shift still misses. The outer g checks
only the shifted arguments. So the value here is determined
by a pair of literal choices with all nonliteral bodies
marked D. At the two inside constant callbacks y returns
the respective constant.

Fix the literal choices. Where a projection is prescribed,
use it in both groups. In each other argument pick an
arbitrary closed slot table from section 2, independently
for each group. These independent choices are realizable
together, without making that argument a literal projection.
Indeed, for E giving its body in the first group and F in
the second, use at that argument's ground body

```text
c (λl r.E) (λi.F)
```

with three fresh binders. Both E and F may still use the
argument's own enclosing binders. This call selects E in
the f group and F in the h group. It is c-headed even if
one branch simply returns a surrounding parameter. The same
construction at the whole ground body would lose control
over literal projections, which is why it is done **inside**
the two arguments. This proves that the following products
are exact. Count distinct resulting output tables within
each group.

| Literal pair | f group | h group | Product |
|---|---:|---:|---:|
| D,D | 17 | 6 | 102 |
| D,I | 17 | 5 | 85 |
| L,D | 8 | 6 | 48 |
| R,D | 8 | 6 | 48 |
| L,I | 1 | 1 | 1 |
| R,I | 1 | 1 | 1 |

Different literal choices can be distinguished by a
callback `g (λx.f x b)`, `g (λx.f b x)` or `g h`.
Thus the total is 285. Restricting to the inside level
gives the [44 tables](ray.md#7-boundary-and-checks)
previously computed.

## 4. Finishing the finite proof

For each resulting table and each of its successful before
applications, enumerate δ among the six quiet tests met
by c and all subsets of the shifted positive tests of c.
Keep the move when no failing before callback passes it.
Discarding supersets of a sufficient shifted list at fixed
δ preserves existence of an agreeing move. At the one binary
slot a disagreement requires the opposite projection with
H in the unary slot. The unary slot has no two different
projections.

```sh
python3 -B catalogue.py
```

The [program](catalogue.py) checks all 19,665 applications
at the two levels by printing typed lambda terms, normalizing
and using the separate evaluator of [the earlier checks](rows.py).
There are 4,180 successful before applications. The distribution
of those with **no** agreeing move is

| Failures of agreement per supply | Supplies |
|---|---:|
| 0 | 115 |
| 2 | 34 |
| 4 | 68 |
| 6 | 68 |

The 748 failures all require a shifted projection opposite
to the continuing one. For every one of the 170 affected
supplies exactly one pair in the initial table changes its
answer. For all remaining supplies neither changes. The
code compares both pairs at both levels and checks the
corresponding forced example in every nonzero case. This
proves the equivalence. A proof for arbitrary supplies
must still accommodate those 170 behaviours or replace
the move condition altogether.
