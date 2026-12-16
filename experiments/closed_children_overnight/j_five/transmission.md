# A bound from the erased before input

**Ordinary proof for review at order five.** Let a be one
before request at `J = λg.g I` and let R consist of r inside
requests for the same unknown. Erase g on a. Erase p on each
inside input after removing g there. Test whether a query on
these globals can return one fresh hole on the erased a and
a different hole on an erased inside input.

**Theorem.** If no such pair can be separated, there is a
computable sufficient bound on simultaneous local returns.
In the search below it suffices to take **r+1 ordinary higher
heads on the before path**, including its final head if
higher. The search also uses binary queries as first-order
operations. The bound for the original derivations is
obtained separately by reconstruction.

There can be arbitrarily many inside inputs. They may separate
one another, use their arguments in different orders and call
a callback repeatedly. No tests on how a call uses its arguments
are needed. In particular the [three-track obstruction](lags.md)
passes the hypothesis. This avoids comparing its lists with
one another.

The key observation is about a context between two cuts where
the before request has no remaining obligation on its own
erased input. In this context the before answer must work even
if the rest of the solution puts its entire use of a new
unary variable **under g**. This forces a very simple open
normal form on the erased input. Only after proving that
form do we compare the other inputs, one at a time.

## 1. Data and the test

Use the [two levels](rows.md) at one atom o of order 1,
arrows of order `max(1 + domain order, range order)` and αβη
equality. Use long forms and simultaneous substitution avoiding
capture. Write `S = o → o`, I for its identity, b for a
ground spare. The body sought has ground type. It may use its
leading parameters (globals), the available locals and b,
with no direct access to g or p. Globals have order at most
four. Locals have types `oᵐ → o` with m ≥ 0.

* The before globals a are over b,g, and the required answer
  is `g I`. Its local assignments are projections or misses
  (constant b). Keep any initial parameter with a hit here
  among the globals. Put `d = a[g := λf.b]`.
* An inside input t assigns the globals over b,p. Erase
  occurrences of g inside, where g cannot give the fresh
  ground pin p. Each row on t asks for p. Local assignments
  can be projections, misses or hits (constant p). Put
  `t° = t[p := b]`.

Use fixed term representatives. Both d and t° are **dark**,
meaning that b is their only possible free name. Ask whether
one expression over the globals, b and ground holes l,r′ has
normal form l at d and r′ at t°. On these dark tuples this
is exactly the [two-hole question](cuts.md#1-a-fixed-finite-family-of-global-tests).
Test l=p, r′=b on the first and l=b, r′=p on the second.
After supplying either tuple, the only possibilities with
both holes free are l, r′ and b. This gives an effective test
by the repository's projection-target decision based on
Padovani's cellularization.

Require a negative answer for each t from R. We do not test
t° against s° for different inside inputs, or substitute
`λf.f b` for g. Distinguish this from the
[earlier sufficient condition](nested.md#6-a-second-decision-theorem-without-nesting).
If the present test fails, draw no negative conclusion about
matching.

## 2. A context which transmits an arbitrary answer

Let C be a single fresh variable of type `Sᵏ → o` taking k
unary arguments, allowing k = 0. Let w be a finite list of
older unary variables. Consider a ground expression E in the
globals, b, w and C. E can contain higher types. It need
not have an evident linear use of C. We need the following
property at d.

> Give every w identity. For **every** before term c of the
> type of C, if `c I ... I` gives `g I`, then E on d with
> C set to c gives `g I` too.

Here c is over b,g. In particular c can put g *outside* the
uses of its arguments. The open term E on d, with w and C
still free, has normal form

```text
W₀ (C (λz.W₁ z) ... (λz.Wₖ z))                       (1)
```

for words Wᵢ of variables from w, acting by composition.
Words may repeat letters and may be empty.

**Proof.** The normal form starts with a word W₀ on a head
b or C. Test the constant c returning `g I` to exclude b.
For slot i of C use instead

```text
c = λv₁ ... vₖ. g (λx.vᵢ x).
```

With w identity the ith actual argument must transmit x.
In its long abstraction `λz.B` the body B can start with
a word on w, followed only by z, b or another C head. A
further C gives another g, which cannot return x. Thus z
is forced. This argument does not require the body of an
argument to be C-free in advance. It proves that every
argument is C-free after specialization and normalization.
The first test alone proves (1) for k = 0.

**Transfer.** On t° give w arbitrary denotable inside values
and C any denotable inside value c. If this gives p, then
(1) with **these same values** gives p.

Indeed a unary value over b,p is I or constant b or p. The
long form of c is a word on its unary parameters ending
in b or p. In these assignments alone replace b by a fresh
ground hole l and p by another hole r′. Leave all occurrences
of b in E and the global supplies unchanged. On t° this
expression gives r′. To see that the hole survives, first
normalize with the holes free. Of b,l,r′ only r′ can give
p on restoring their values. On d, by (1), the result must
be **one of the two holes**. The words compose identities
and constants at holes and the innermost word also ends at
a hole. It cannot be l, by the test of section 1. Restoring
the values proves the assertion.

This is an inside inequality for arbitrary assignments,
including hits from an older callback. It uses no implication
from an inside test on a dark *argument of order four* back
to a before test. Such an implication
[fails](sparse.md#1-inside-observations-of-an-erased-argument).

## 3. Preparing one before path

We explain how the premise of section 2 arises. Use the
[sparse higher moves](sparse.md#2-the-finite-menu) before.
A sufficient move has at most one before continuation. It
may also ask for many inside tests on the very same argument.
On an inside row use ordinary sufficient inside moves and
keep the actual input and the actual older assignments.

First solve R alone by the [inside decision](cuts.md#2-a-finite-obstruction),
rejecting if impossible. Introduce a new ground variable h
with a miss before and a hit on all r starting inside rows.
It is implemented by that inside answer. On later inside
tests shifted from the before request give h a **miss**.
We never give h to a newly born return from the before row.
For r = 0 the spare implements h.

Call the inside tests just shifted from the before request
and their descendants **extra tests**. They use d, and h is
missed. Keep these separate from the descendants of R even
when one original input happens to have the same globals.
A cut with a before request is **clear** if it has no extra
tests. The start is clear.

Here are three facts about a successful answer.

### Keep one source before

Tag the occurrences of g in the supplies at their written
applications in the long answer. The one surviving g in the
before hit selects a single written site. On the before
evaluation give the original global only there and use d
at every other site, by substitution in the tagged conversion.
This works even for a copied occurrence. On shifting inside,
the selected supply too becomes its value on d. Original
inside rows still use their actual globals at **every**
site. Restoring the original before supplies can only help
by the [substitution order](rows.md#1-terms-and-levels).
This is the [site marking argument](segments.md).

Follow the before path to the selected site. At an earlier
higher global the supplied operation is dark on the before
evaluation. The sparse move must have a continuation into
the child containing the source. Indeed no other child can
supply a before hit on projections and misses. An inside-only
move cannot suffice here, since all the g's could then be
erased and there would be no before source. At the selected
higher global the tagging proof of the sparse rule allows a
move with **no** before continuation. Its argument bodies
are dark on this evaluation. First-order heads use their
usual projection and hit rules.

### Clear the next cut

Take an ordinary step from a clear cut, following the common
answer's head and using sufficient moves met by its argument
values. If a before child exists, all extra tests at that
child are inside on d. While any are present, split by
local columns or by the [binary queries](cuts.md#1-a-fixed-finite-family-of-global-tests).
Use their promises on d for the before row. One branch
retains the before request. Every other branch is inside-only.

Here is the reason this always succeeds on a solvable list.
Remove unanimous local projections by substitution. If no
split or discharge is possible, specialize the common answer
on each represented inside input with locals free. No head
can be b. A p head and a local head, or two different local
heads, give a splitting query by replacing the free locals
by constants at two holes. There is a local head on d, since
d has no p. If all heads are that same local, it also heads
the before term. Erasing g preserves local heads and cannot
create one. No row misses there, so there is a split or a
unanimous projection. This is the
[covered obstruction](one.md#2-permitted-splits-and-the-erased-tuple).
It applies to the marked answer because erasure supplies
exactly d at every site.

Use the same answer on the smaller groups and take an
inside answer for each side branch. Removing a unanimous
projection cannot eliminate the sole source of a successful
before request. The splits strictly shrink the list on
the continuing branch. Only finitely many variables can
be removed there. Thus we reach another clear cut. A
binary query on free ground holes is required to be an
actual projection at d on this branch. Give it its
witnessing expression. The term can be treated as a
first-order operation for the search.

### Use only unary variables at the boundaries

At each clear cut, including the start, turn any newly
available local x into one of the following, using the
[unary replacement](one.md#3-replace-old-locals-by-unary-tests).

* For a projection j on the before row use a fresh unary
  v on argument j, ignoring the others. On the before
  row set v to I. Implement v by applying x to its input
  at j and to h everywhere else.
* For a miss on the before row replace the entire application
  of x by h.

Before, this preserves the original entry. On every remaining
inside row h is a hit. A different projection now gives p,
and all other changes preserve or improve the old value.
This works below binders by the substitution order. Already
converted unary variables and h can stay in place. Thus every
boundary has just older unary variables given identity before,
and the ground h given a miss. Variables bound deeper in the
answer are untouched until they become available. All indicated
implementations are simultaneous, not recursive.

## 4. Each intervening context has form (1) on d

Consider one part from a clear cut to the next clear cut.
It contains one ordinary step with continuation, the intervening
splits and their side branches, and the implementations of
the fresh unary variables. If the ordinary head is first-order,
the intervening work can be empty. Retain a first-order query
as one operation along the path, expanding it to its expression
for semantic calculations. Let w be the older unary variables
at entry and k the number of new unary variables at exit.

Put the hole `C v₁ ... vₖ` at the exit. Pass it the k
implementations just described, including their h arguments.
The future body will be abstracted over precisely these k
variables. It may also depend on w and h in the entry context.
When proving a property of this part take C to be free and
independent of its binders, using fresh names. This gives an
expression E in the globals, w, C, h and b. C occurs once
before expanding the query operations. No side branch depends
on C. At d put h=b.

**Claim.** E at d meets the premise of section 2.

Give w identity before. Choose any c with `c I ... I` a
before hit. At the exit it satisfies the single before
requirement because the new variables are implemented at I
there. To prove the before answer of the whole part, the
descendants of R can now be ignored. Follow the intervening
splits back up, using the actual side solutions for the
extra tests routed off the path. There are **no** extra
tests left at the exit. The query promises used here are
on d. Unanimous projections can be left unused. Hence all
the extra tests and the before continuation of the ordinary
move hold. Together with its other children this proves
the required hit by sufficiency. Every global used on this
before calculation is dark, since the selected site is
strictly below the part. The construction allows c to
behave arbitrarily on **all other** inputs.

In particular (1) holds. Form a replacement of this part
by using the literal words (1) on w with the same hole C.
This uses no globals, no new higher head, and only one C.
Before, the new part transmits `c I ... I`. Section 2 gives
the following comparison inside, on **any** old unary
assignments and any denotable inside c.

```text
E on t° with h=b hits    implies    its replacement hits.        (2)
```

In (2) the occurrence of h in the **rest** of the answer,
abstracted as c, has not been changed. Nor have any older
unary assignments been erased. Those assignments can still
supply a pin.

## 5. Retain at most r parts

This factorization is a finite existence construction from
a successful term. At each ordinary step descend to a proper
argument of that term. A split on the continuing path reuses
the answer on a smaller group. Substituting a projection and
changing old heads to unary heads or h never increases ground
head count in the answer being followed. Thus there is a
finite sequence of parts followed by the selected source and
its inside-only subproblems. Intervening side solutions and
query implementations are kept outside the argument used
for this descent.

Now specialize the entire composition at one of the **r**
starting inside rows. For each part give all p's in its
global assignments and all its own h's the same new ground
name, distinct between parts. Include its ordinary operation,
query witnesses, side terms and unary implementations in that
part. Keep the initial old unary values fixed, and leave p
unchanged in the final source and its subproblems. In
particular a use of a bound unary variable does **not**
retag the result it receives. Define the tags before
substituting the remaining body for the hole, so every
written supplier belongs to exactly one place.

With all tags restored to p this expression gives p.
Normalize first with the new names free. Only p or **one**
new name can be its result. In the latter case mark that
part. Do this for all r rows, marking at most r parts in
total. At any one row, replace every new name of an
unmarked part by b, restoring all others to p. The same
hit follows by substitution in the tagged conversion. In
this calculation each unmarked part now uses t° and h=b
at its own occurrences, exactly the left side of (2).

Contract every unmarked part to its words. Inside, proceed
from the end of the path toward the root. At a contracted
part first use (2) on the old continuation, then use the
comparison of continuations at the word arguments. At a
retained part use monotonicity. This induction is on
**arbitrary** denotable assignments to older unary variables.
It allows a retained part to call a later one on a tuple
computed by calling it again. All r starting hits survive.
Before, use the claim of section 4 at every retained part
and transmission at I at every contraction. The selected
source still gives the necessary hit at the end.

The contractions can now be printed in long syntax. The
new arguments are words of unary variables, with a single
ground input used once. Substituting them for fresh unary
variables in the remaining answer can lengthen unary chains
but cannot insert a global or copy a subtree. Keep each
binary query on the path as a first-order operation until
after the search. Each remaining part has at most one
ordinary higher head on the path to the selected source.
No higher head in a side branch lies on this written path.
Counting the final source too gives **at most r+1**.

## 6. Finite algorithm and the requested bound

Use h and the start conversion of section 3. The search
knows the finitely many binary query promises on the initial
inside inputs and d, together with their witnessing expressions.
For each one use its actual projection on d if it is to
continue the before path. A failed promise imposes no
requirement. For definiteness compute the actual results
on all relevant inputs by normalization with the two
holes free. These are projections or constants. On the
before path interpret the query on d. This is sound when
expanded with the actual globals by restoration of g.

Search as in the [ground rules](rows.md#4-the-search-for-a-witness),
with first-order queries and a budget of r+1 ordinary heads
of order at least three while a before row remains. At a
global site still above the selected source use the dark
assignment on the before row. At the selected source use
its original assignment and allow no before continuation.
Use the actual input on inside rows and use ordinary
sufficient inside moves. On going inside from the before
row use d, the shifted older entries and a miss on h.
With no before row, apply the inside-only decision at once.

For clarity, the algorithm need not guess where to clear
cuts or abstract a continuation. Those were arguments that
a successful term exists within the budget. On that term
the sparse proof at each dark head sends its single before
continuation toward the only possible g. At a first-order
head the projection does the same. At the selected head
the remaining tests can all be inside. Thus the budgeted
search captures the exhibited term.

At a first-order head one can skip a projection unanimous
on all rows and descend directly to its selected child.
All other possible first-order moves strictly reduce row
count in each branch, including discharges. Higher steps
decrease the finite budget. Branching is finite at each
cut by the [denotable tables](rows.md#2-computing-the-finite-data).
For an explicit bound in **this** search let K′ ≥ 1 bound
the number of tests on a single child from one row of any
of these global moves, including the dark assignments.
At most `(1+r) (K′)^(r+1)` rows are needed while a before
row is present, also on entry to the inside-only decision.
No estimate here bounds the size of the inside solutions or
the expansions of the queries.

On success expand the queries, the initial unary conversions
and h, restore the actual supplies and normalize. The
implementation of h is in the original context. Use the
[closing and inhabitation conventions](rows.md#1-terms-and-levels)
for unrestricted and pure answers respectively, checking
pure inhabitation separately and replacing the spare by a
pure ground inhabitant when needed. Let D be the resulting
full ground head depth. If K ≥ 1 bounds the original
[single-source menus](tokens.md) per row and child, use

```text
(1+r) K^D
```

for the simultaneous row count, hence for local returns,
in some original successful derivation. This follows by
the original completeness construction on the printed
witness. Return zero on a negative answer. The two counts
are different. Neither claims a bound for all derivations.
For arbitrary nesting the [finite alternatives](rows.md#3-removing-nesting-from-the-input)
still have to be handled. A negative decision requires
excluding all of them.


## 7. Examples and checks

Put `P = o → o → o` with projections L,R, `K x = λz.x`,
`D = K (K b)` and `Y = (P → S → o) → o` of order four.
Here is a part with one new unary slot and an older unary w.

```text
E c = y (λf v. f (c v) (w (v b)))
y a = a L (λz. a R (K z))               on d
```

The second call returns `w z`, so the open answer is `c w`.
At an inside input replacing R by D, E instead gives `c (K b)`.
Replacing R by `K (K p)` gives `c (K p)`. The first change is
a weakening. The second can provide the only pin on a row,
so that part may need to be marked. In contrast, if y is
`λa.a L I`, E gives `c I`. Set w to `K l` and c to `λv.v r′`.
The results l and r′ separate d and this last input. Erasing
the part by (1) can lose a hit there. This refutes the
unconditional pointwise implication (2).

The tests **under g** in section 2 matter even at k = 1.
Consider `E c = c (λz.c (K z))`. It works on every probe
`λv.vⁿ (g I)` including n = 0. It fails at `λv.g v`.

For [the three tracks](lags.md#1-the-lists-and-the-comparison),
the erased before y always returns b, r is shared, and
the before u is `λc.c L I`. For each track take a common
upper input with the track's y and r and the before u.
It dominates d. It dominates the track too. To check u,
put `v = λw.c D (K w)` for any inside c. If v is I or a
miss use monotonicity at `c L v`. If v is constant p then
`c D (K b)` hits, hence so does `c L I`. A binary query
choosing different holes would force the common upper input
to choose both, impossible over b alone. Thus all three
tests pass even though the three y's can select different
branches. This checks the hypothesis for the fixed start
in section 3 of that note.

Run `python3 -B transmission.py` in this directory. The
[program](transmission.py) compares open normal forms, checks
24 inside callback entries, 450 ground applications and 16
before probes, including three failures under g. Four nested
parts give 243 cases, with all 121 successes preserved by
erasing and then contracting unmarked parts. In 30 cases
losing the only marked part fails. Two simultaneous requests
can require different marks in the same expression. It also
rechecks the failed track comparison at unequal sizes 5 to 8.
These are bounded typed examples. They do not implement the
general search or mechanically verify the theorem.

This proof concerns one before request. With several before
requests, one represented erased input need not suffice to
clear a cut. With a separating query between d and t°,
other inputs can miss at the query. A direct split then
needs a further argument.
