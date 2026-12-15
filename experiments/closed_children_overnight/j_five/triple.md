# Three requests with compatible before projections

**Ordinary draft theorem.** At the fixed target `J = λg.g (λx.x)`
there is a computable sufficient bound on simultaneous local
returns for **three** initial ground requests, under the finite
agreement condition in section 1. It puts no restriction on
the inside supplies. Neither the before nor the inside supplies
need read [paths](guards.md) or [separate blocks](orders.md).
They may repeat calls on different arguments.

This goes beyond [two requests](two.md) and
[one before with two inside inputs](one.md). It allows all three
initial requests to be before. In particular it applies when
the locals introduced by the higher globals have arity at most
one, even with many such slots. That suffices for the agreement
condition but is not necessary.

The main new calculation is at **two represented inside inputs**
with a separating query and at least two before rows. We get
down to **three unary variables and seven inside rows**, plus
variables with a hit on every inside row. The latter have only
finitely many different columns. Where the query is absent, we
use a comparison of prefixes instead of asserting this numerical
bound on the list. Section 6 explains how to compute the bound
for the original rules.

## 1. Inputs and test

Use the [two levels](rows.md) over one atom o of order one.
Arrow order is the maximum of one plus the domain order and
the range order. Use long terms up to αβη with capture-free
substitution. The unknown has order at most five, the target
order four. A ground request evaluates the proposed body with
its supplied global parameters of order at most four.

* Before, use supplies over b,g and require `g I` with I unary
  identity and `g : (o → o) → o`. Write d for that row's global
  tuple with g erased to `λf.b`.
* Inside, use supplies over b,p and require p, where p is fresh
  of type o. Remove g by erasure. An inside *input* is just
  the tuple of globals. A row also gives values to every
  old local, of type `oʳ → o`, including r = 0. These values
  are projections, constant b (miss), or constant p (hit).
  On before rows local entries are projections or misses.

Use the spare b as in the input reduction. The solver cannot
name g or p. Treat leading parameters as globals. Start with
at most three requests, before or inside. Count the initial
requests in a prepared list. The number of inside rows at
later cuts need not be three.

Use [sparse moves](sparse.md#2-the-finite-menu) before, with
at most one continuing before row per parent. The other
requests from that parent are inside, on d, with the old
entries shifted. Inside, keep the **actual** input and all
old entries and use ordinary sufficient tests on the fresh
slots. Do not erase an old inside hit in this search.

**Agreement test.** For each higher global, any subset of the
initial before rows and any tuple of independently successful
argument values on each of those rows, require a simultaneous
choice of sufficient before moves met by the values, including
the shifted tests. In each child and at each new slot, all
projections prescribed for the **continuing before** rows must
select the same argument. Ignore misses. Use the
[finite denotable tables](rows.md#2-computing-the-finite-data).
The test is effective. A single before row imposes no restriction.

This maintains agreement at old locals too. A split just
restricts the rows. Our new variables will also satisfy agreement.
An original parameter initially handled as a local should satisfy
agreement there, or can just be kept global and included in the
input tuples.

## 2. Which inputs survive?

Use the [inside decision and binary queries](cuts.md).
Reject if the inside rows alone cannot be solved. Use any split
available as in [the one-before proof](one.md#2-permitted-splits-and-the-erased-tuple).
A local with no miss can discharge hits and route projections.
A query over the globals with two ground holes can likewise be
used with its promises on the inside inputs and on d for each
before row. A promised hole on d really is that projection.
Before, restoring g preserves the promise. Use a split only
when all the groups are strictly smaller. Remove unanimous
projections by supplying their selected child. Identify duplicate
columns of the same arity and duplicate inside rows.

In a solvable list with before rows and no such split, at least
one before row has its d **unrepresented** among the inside
rows. Indeed supply the globals in the common answer M on each
represented input, leaving the old locals free. A b head is
impossible. Different local heads or a pin among local heads
give a split by replacing each local by a constant at one
of the holes. This works if all d are represented. A d head
must be local since d contains no p. A common local head on
all inputs persists before, since erasing g cannot introduce
a local head. This gives a split or a unanimous projection.
This is the [covered obstruction](cuts.md#4-a-necessary-condition-at-a-mixed-cut)
with the actual inside entries retained.

Each possible inside input is one of the initial inside inputs
or d from an initial before row. Each before row still present
comes from a different initial request. Thus there are **at most
two represented inside inputs** when unsplit. If there are two
and at least two before rows then

* just one surviving before row w is uncovered,
* every other surviving before row has its own distinct
  represented d,
* one or both represented inputs are such a d.

To see the count, charge the uncovered row to its own initial
index. Each of the two distinct represented inputs needs a
different one of the remaining two indices. They leave no
further index for another uncovered row or for duplicating
a covered input.

With no before rows use the inside decision. With one before
row use [the one-before procedure](one.md) directly. We now
assume at least two before rows.

## 3. Zero or one input, or two without a separating query

Here a separating query for two inputs means a term over the
globals and b with two ground holes, promising the first hole
on one input and the second on the other. A constant p on
an inside input suffices for its promise. This is an effective
test by [the query calculation](cuts.md#1-a-fixed-finite-family-of-global-tests).

Use [unary replacement](orders.md#1-describe-a-solution-by-lists-of-first-readings).
Introduce h of ground type with misses before and hits inside,
implemented by the answer for the inside rows alone. At a
local x with a prescribed projection j on some before row,
replace `x N₁ ... Nᵣ` by `uₓ N′ⱼ` after recursively changing
the children. At an unprescribed local use h. Give the unary
variable `uₓ` identity at all prescribing rows and a miss
elsewhere before. Inside use identity at the indicated
projection, miss at a miss and hit otherwise. The implementation
uses x on its input at j and h elsewhere. This preserves the
before answers and can only improve the inside ones. It
does not increase the number of ground heads in the forward
transformation.

On each represented inside input supply its globals and h = p
and leave the unary variables free. The result is a word on
b or p. Retain first appearances of individual letters.
Identity and constant functions make the repetitions immaterial.
Drop letters unused everywhere by replacing them by I.
If two inputs have no separating query, one word is a prefix
of the other. Otherwise take the first differing pair, replace
the earlier letters by I, these two letters by constants at
different holes, and h by b. Give the remaining letters I.
The resulting query separates. Changing h cannot matter before
the indicated letters, as it was just a ground constant.

Use a template of exact tests as in section 5. A single
ordered list of sites describes both words by taking prefixes.
The list can be empty. The order comparison in section 6 gives
termination. There is no claim that the length of this list
is bounded by seven.

## 4. Two inputs with a separating query

Write Q for all before rows. Let w be the uncovered row in
section 2. Use a common long answer M for the completeness
argument. A local x falls into one of two classes.

### A miss on w

Keep the local in the syntax of M, but now promise a **hit
on every inside row**. Keep its original vector on Q.
These stronger inside values preserve the inside answer.
Here is the essential implementation in the old context.

For a covered before row a at which x projects to j, specialize
M to a's before globals, leaving the old locals free. Its
long ground result is a first-order tree at the top until
b or g is reached. Replace every encountered g application
including its argument by the ground hole `zⱼ`. This expression
in the old locals, b and holes has two properties.

1. On a it selects `zⱼ`. Its original path through the
   projections ended at the successful g.
2. On **every** inside row of this d it gives p. In the
   erased tree a g application became b, so such a row
   had already found a local hit before reaching one.

Use the ground inside answer from section 2 on inputs with
no corresponding projection obligation, including an input
with no surviving before row. Combine the two expressions
by the separating query and abstract the arguments of x.
On each covered row with a projection, the query selects
that branch on d and hence gives the required result before.
In detail the erased query on free holes normalizes to that
hole. Restoring g cannot have changed a surviving free hole
to a different head, since re-erasing would leave that other
head or b. On an inside row the query selects its branch or
already gives p. On w there was no obligation beyond a miss.

This implementation is effective without M. The two properties
of each first-order branch are finite vector tests. Close
vectors of outputs on the specified locals under application
of every old local, starting with b and the ground holes.
The entries are a hole, b or p. Save representatives.
In the completeness proof the displayed tree witnesses such
a vector. If a required vector does not exist this choice
cannot be used. In particular a projected variable cannot be
declared a hit before. Ground variables have no projection
case. Equal columns after the change need only one implementation.
Call the retained variables E.

### A projection on w

Use the unary change of section 3 on all these locals, with
the common inside answer for unused slots. They now all give
I on w. On supplying each inside input and giving the variables
E their hit, obtain two words on b or p in the remaining unary
letters. There is no need to distinguish a p coming from an E
from one already present in a global supply.

**A word on a covered input d uses only letters projecting
on the corresponding before row a.** To check this, normalize
first on a with E and the unary variables free. Erasing g
cuts a g application to b. Making E constant p cuts an E
application to p. Neither change can expose a new leading
unary letter. Thus each letter of the resulting word was
traversed before with its actual entry. A miss there would
have prevented success on a. This argument uses the first-order
types of the remaining locals. It does not say that a before
test may itself use p.

Consequently a letter appearing on both words is identity
on **all** of Q. Call such an assignment full. Any used
non-full letter is private to one word. Within that word all
non-full letters have the very same before vector. For three
before rows each projects on w and the covered row for its
word, and misses on the other. For two before rows the only
possible non-full letters occur on the input without a
covered row, projecting on w alone. Thus a full letter can
be implemented by any word of full letters. A non-full one
can be implemented by its entire word.

If both words are nonempty their first letters differ. A
shared first letter is full and has no miss on any inside
row, giving a split or unanimous projection at its old local.


### Three retained letters suffice

Use each word without repeats. Keep a few letters by name,
deleting all others to I at **all** their uses. This may
improve a before miss. To reconstruct, each kept letter will
be implemented by a word of the **original** unary operations.
The following rules implement the before entries or better.
They recover, after taking first appearances, the entire
original word of **each** input on expansion. Equality of
these words also covers rows that have to reach the endpoint.

1. With just one nonempty word keep a non-full letter if
   available, otherwise any one letter, and implement it
   by the word. With both empty keep none.
2. If each word has a letter absent from the other, choose
   such a letter in each, preferring a non-full letter
   whenever possible. Give each its own word.
3. Otherwise call the words A and B with the set of B
   contained in the set of A. All letters of B are full.
   Let y be the **last** B letter in A. Let P be the prefix
   of A strictly before the first non-full letter z, or
   all of A if there is no such letter.

   * If z comes before y, keep z and y, implementing them
     by A and B. In A the later B repetition adds nothing.
   * Otherwise y belongs to P. If some x before y in A
     is absent from B, keep x with implementation P and
     y with implementation B. If present keep z with
     implementation A. In A the whole B is already in P.
     In B only y remains.
   * In the remaining case the prefix L of A through y
     has exactly B's set of letters. Keep the first
     letters of A and B, which differ, with implementations
     L and B respectively. On each input its own order
     comes first, and the second word adds no new letter.
     If A continues past y, keep z if present, otherwise
     the first letter after y, with implementation A.
     This last letter is absent from B.

The individual operations appearing in a word act on each old
row as identities or constants. Repeating an already seen
one adds no effect. Therefore this equality of first readings
preserves the old inside results after substitution, with the E
improvements of this section.

## 5. The actual smaller tests

The following template applies to sections 3 and 4. Keep Q
with its original global inputs and give the retained letters
the indicated before vectors. Keep h where needed or the E
columns. For each represented inside input use the word of
retained letters and remember whether its endpoint is good
(p) or bad (b). A bad endpoint requires a nonempty word.

* For each letter of the word give its earlier letters I,
  that letter a hit and other letters misses.
* For a good endpoint add a row giving all letters of this
  word I and every other letter a miss.

Give h and the E columns hits on every such inside test.
The transformed M passes these tests directly, with no
increase in its number of ground heads. In section 4 there
are at most **seven** inside tests. With three kept letters
at most two can be common in that construction, so the
total length is at most five, with at most two endpoint
tests. With at most two letters the count is even smaller.

For soundness it suffices that at every old inside row the
implementations dominate one new test of the same input.
They do. The shortened word on their values either meets
a first hit or passes through to the good endpoint.
Thus **every** solution of the template gives a solution
of the old list. Use capture-free simultaneous substitution,
applying the substitution order at both levels. If the
choice of a letter was improved before, only a miss was
replaced by a larger value.

To run the search, guess the retained letters among the
old unary replacements, their ordered subsets for the
inside words, endpoint flags and implementations. In
section 3 just use the original implementations. In
section 4 try at most three letters, with arbitrary
implementation words on the old unary replacements
without repetition. Require their before promises and
inside domination as above. These are finite tests.
There is no need to know M or its normalized words.
With no inside input one may take no letters and just
the spare h. Use canonical variable names and identify
equal columns of the same type, or retain the named
letters separately for comparison.

## 6. Search and a computable stopping bound

At a cut first use section 2. For the remaining cases take
a template as in section 5 and then **one ordinary head step**
on the template, with the agreement requirement. Start
again on each child list. Reject a branch returning to a
template comparable to an earlier one as follows.

Always require identical control, including the before rows,
represented inputs, endpoint flags, construction used and
the before vectors and types of h or E if present. There
are only finitely many possible controls by the initial
types and the maximum of three before rows. In section 4
compare by identical templates. There are finitely many.
In section 3 use the longer word, labeling each position by
its before vector and by which words include it. One word
may be empty. Compare by ordered subsequence preserving
these labels, with the **earlier** list embedding in the
later list.

A later solution gives an earlier one without an increase
in ground heads. Rename matched letters and supply I at
unmatched ones. This only improves a miss before. For each
earlier test use the matched later test. The extra earlier
positions of its later word, if any, are all given I.
The same check works on endpoint rows. This establishes
the comparison even for solutions obtained using other
rules further down the tree.

An infinite branch would have infinitely many templates,
since intervening splits strictly decrease row count.
An infinite sequence of words over a finite alphabet
has an earlier one embedding in a later one by Higman's
lemma, also the word case of [the tree comparison](orders.md#4-comparing-two-templates-and-stopping).
Applying this on an infinite subsequence with the same
control contradicts the branch check. Each node has
finite branching. Hence the explored tree is finite.

For completeness, start with a successful term and use
the exhibited choices. Ordinary steps decrease ground
head count strictly, and the other steps on this descent
do not increase it. At a split the same term serves on
each smaller group. If a comparable pair is encountered,
the later answer would give a **strictly smaller** answer
at the earlier template, because at least one ordinary
step intervenes. More formally at each retained template
use a minimum-head solution to continue the existence
argument. The successive minima along the descent
decrease strictly. A comparison would contradict this
minimality. Leaves handled by the earlier complete decisions
need no comparison. This proves completeness. The actual
algorithm does not minimize unknown answers.

For the original [single-source rules](tokens.md), run
the decision, returning zero if negative. On success print
and normalize the witness, expanding the saved implementations.
Use its ground head depth D and a computable maximum K ≥ 1
of the original number of tests on one child from one parent
row. For m initial rows, `m K^D` suffices for the simultaneous
row count, including local returns, in some original derivation.
This follows by applying the original move completeness
proof to that witness. This reconstructed bound is not
the number seven in section 5.

For a pure witness use the usual separate inhabitation check
and replace the spare before computing D. Extra symbols
and atoms in unrestricted witnesses are handled by
[the closing convention](rows.md#1-terms-and-levels).
For nested expressions use the [finite disjunction](rows.md#3-removing-nesting-from-the-input).
A negative answer requires ruling out all alternatives.
An instance outside the sufficient condition cannot be
rejected on that ground.

## 7. A cut with two different orders

Use `S = o → o`, `C = S → o` and `Y = C → C → o` of
orders two, three and four. The unknown with formal parameters
`y : Y`, `z : o` and five unary locals has order five.
Name the locals `u₀,u₁,u₂,u₃,e` and write a digit string
for composition, first letter outermost. Use

```text
M = y (λs.s (0123 (e z))) (λs.s (120 (e z))).
```

Here are the three before assignments.

| Row | `y c d` | z | Unary locals |
|---|---|---|---|
| a | `c I` | `g I` | all I |
| b′ | `d I` | `g I` | miss at 3 only |
| w | `g I` | `g I` | miss at e only |

Take the inside inputs of a and b′ after erasure. Use their
respective strings, with e appended. For each position use
one row hitting only there, identity earlier in that string,
miss elsewhere. This is an example **at a cut** with many
inside rows, not three requests at its entry. The two
erased inputs separate by y applied to constant callbacks.
The covered rows go to different argument bodies and w
can stop. All old columns have a miss somewhere.

The E for e is implemented on argument v by
`y (λs.0123 (e v)) (λs.120 (e v))`. It gives I on a and b′
and p on every listed inside row. Its behavior at w can
exceed the required miss. For the remaining words the last
B letter in A is 2. Their equal-set prefixes are 012 and
120. Keep 0,1,3 with implementations 012,120,0123.
The reduced words are 013 and 10 with both endpoints good,
giving seven inside tests. Expanding them restores the
required orders of first readings. Reversing 012 in the
first implementation loses the first two tests at a's
inside input.

Run from the root using Python 3.9.6 and no packages.

```sh
python3 -B experiments/closed_children_overnight/j_five/triple.py
```

The [program](triple.py) tries the word rules on 3,112
ordered pairs with at most five letters in their union,
up to renaming, including all permitted choices of
non-full private letters. It tests 281,512 successful
old rows with a good endpoint and 275,288 with a bad
one. There are 49 typed checks, including negative
changes, and twelve products. They compare β-normal η-long
readback with a separate finite evaluator on the individual
tests. The examples implement neither the full decision
algorithm nor a Lean proof. Independent review is pending.

The open step includes a local at which two continuing
before rows require **different** projections. Replacing
it by a unary variable can then lose a required branch.
With more original requests a shared letter need not
be available on every uncovered before row, even when
projections agree. Neither inference is used outside
the stated scope.
