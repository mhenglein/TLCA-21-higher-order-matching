# A finite test for unbounded lists at a cut

**Ordinary argument for review.** In the [order-five search](tokens.md),
an unbounded number of rows can require a return to a local variable.
This note gives an exact finite-state test at any **inside-only** cut
whose rows are presented by a synchronized finite automaton. The
number of variables and rows may both be unbounded across cuts.
There is also a necessary test at mixed cuts. No hypothesis on
how many times a functional input is used enters these tests.

The route is to reduce each inside cut to looking for a blocked
group of rows. A partial assignment to the columns describes any
needed group. This uses only one letter of extra data per column.
The [previous decision criterion](occurrences.md#4-a-decidable-class-of-repeated-calls)
bounds the number of rows before the inside decision. Here we
instead ask which *descriptions* of large cuts suffice. Sections
4–5 explain what this buys on a long path of calls and what is
missing for the unrestricted case.

## 1. A fixed finite family of global tests

Use the [two levels of requests](rows.md). Inside, keep the list
of leading parameters of the unknown, called globals. Each row gives
one of a fixed finite set of assignments to them. Call its index
the color. Assignments are over b and p alone, where b is a spare
and p is the required pin. Different names for the same assignment
cause no problem. For now we even allow arbitrary such inside
assignments, beyond the erased ones in a [local return](tokens.md#1-marking-a-source).

The remaining variables are locals of types `oʳ → o`, including
r = 0, with r drawn from a fixed finite set. Each gets a projection,
a constant b (miss) or a constant p (hit). The number and order of
locals is common to all the rows at the cut. A ground term with
access to the globals, the locals and a spare, but **no p**, must
return p on every row.

Make a finite table of additional binary columns, common to every
cut. For each prescription of one of miss, hit, left and right
per color ask if there is one ground expression A over the globals,
b and two ground holes u,v with these properties after supplying
the globals.

* Miss imposes no condition.
* Hit requires A to give p with both holes b.
* Left requires p on holes p,b. Right requires p on holes b,p.

Keep the prescription if yes. These questions concern fixed
finite lists of positive tests. They are effective by
[the repository's decision for projection targets](../../../research/observations.md#projection-targets-at-every-order),
based on Padovani's cellularization. Use the same unknown applied
to the globals and the two holes in each test, expose all desired
p leaves below a common fresh rigid head and bind p outside. As
in [the earlier reduction](sparse.md#4-exact-shape-of-the-outstanding-problem),
replace any extra witness symbols by spares. They cannot supply
the pin. The empty prescription is vacuous. Only these *fixed*
global problems use that decision.

After fixing a color, the normal form of A with its two holes
still free is one of b, p, u, v. Thus a positive answer for left
allows either u or an unconditional p. Likewise for right. This
is why the table uses promises, not a test for exact equality of
functions. In particular we can use a column by filling its holes
with suitable ground terms for the two indicated branches.
The substitution is capture-free. No new leading parameters are
available in the eventual solution.

## 2. A finite obstruction

Include the additional columns with the local ones. Call a
nonempty sublist S **blocked** if, for *every* column, either

* some row in S has a miss there, or
* every row in S has the very same projection there.

In particular a ground column cannot satisfy the second case.
A column failing both alternatives has no misses and either
discharges some rows or splits them by projection into at least
two nonempty groups.

**Theorem.** An inside list has a common term exactly when it
contains no blocked sublist.

If there is no such sublist, the empty list may use b. Otherwise
choose a column failing both alternatives on the current list.
At a local use that variable as head. At an added column use
its witnessing expression from section 1. Fill each branch by
recursing on the rows with the corresponding projection. All
these lists are strictly smaller and inherit the hypothesis.
This prints a common solution.

Conversely suppose S is blocked and has a common solution M.
Replace every local having a unanimous projection on S by that
projection. For every other local i temporarily substitute the
constant returning its own new ground name dᵢ. Normalize after
supplying the globals of each color. The only possible answers
are b, p and the names dᵢ. The answer cannot be b. More explicitly,
normalize first with these latter locals **left free**. If the
head is b it cannot change on supplying the locals. If it is
p it stays p. If it is local i then replacing the remaining
locals by constants gives dᵢ. On a row with a miss at i the
original answer would instead have been b.

If any answer is p, identify all dᵢ with u. The resulting
expression over just the globals and holes gives a column
without any miss on S and with a hit. Prescribe miss outside
the represented colors. This contradicts blocking. If two
distinct dᵢ occur, map one to u and all others to v. The
resulting binary column splits S, also impossible. So every
answer is the same dᵢ. But the corresponding local has a miss
on some row of S. This contradicts success on that row. This
proves the theorem without an arity bound on the number of
different holes a solution could have used.

For pure witnesses, test pure ground inhabitation in this
context as well. If it holds, substitute any fixed pure ground
inhabitant for the spare throughout the constructed term,
avoiding capture. This can only improve the hits. If it fails,
even an empty list has no pure term. The type-set test in
[section 4 of the search](rows.md#4-the-search-for-a-witness)
is enough.


## 3. The rows need no second-order encoding

Use a word w whose letters specify blocks of local variables,
possibly empty, of bounded lengths and arities. Prefix a fixed
header for the finitely many additional columns. A simultaneous
row is its color and a string giving its entries, one block per
letter, including the header. Suppose a finite automaton reading
w and **one** such row in parallel recognizes exactly the rows
of the cut at w. It may accept zero, one or many different rows
for a word. They are all required.

**Theorem.** The language of w with a solvable inside cut is
effectively regular. In particular one can decide whether any
word in a given regular language gives a solvable cut.

Record one more track σ on w. For each column choose either
a legal projection index or a star. Call a row compatible if
it has precisely the chosen projections in the non-starred
columns. Require

1. at least one compatible row exists, and
2. for each starred column some compatible row misses there.

If this holds the set of **all** compatible rows is blocked.
Conversely, given a blocked S, write the unanimous projections
in its columns and put stars elsewhere. Every row of S is
compatible and they together supply the misses. In particular
we need not quantify over arbitrary sets of row strings.

The first requirement is regular on w,σ. Intersect the row
automaton with the letterwise checks for compatibility and
project away the row. For the second use one extra track marking
one starred column, including its coordinate within its block.
Use the same construction with a miss required at that mark.
Complement on valid marked strings and project away the mark.
This identifies the strings with a star lacking a witness.
Complement again. Intersect the two requirements, project away
σ and complement relative to valid w. These are effective finite
automaton operations by product, guessing deleted tracks and
determinization by sets of states. Empty-word and zero-local
cases work with the fixed header. In the pure case add the
inhabitation test, which only records the types present.
For the last assertion intersect with the supplied language
and check reachability of a final state. There is no complexity
claim.

**Why large sets matter.** For n ≥ 2 consider n unary locals
and one dark color. Row i has a hit at i, a miss at its cyclic
successor and identity elsewhere. No expression solves the
cycle. Its rows form a blocked set. Every proper subset works,
since in every nonempty proper subset some i present has its
predecessor absent. The i column then has a hit and no miss.
This is a family of legal return lists. No assertion that a
given input forces them is needed. The family is synchronized
regular, as is the variant with the wraparound miss removed.
The second family is solvable for every n. Testing all sublists
up to a fixed cardinality cannot replace the blocked-set test.

## 4. A necessary condition at a mixed cut

Use the [single-source rule](tokens.md). Now a color denotes
an *original request*, and its global data for section 1 are
always the **erased** tuple over b. This table gives no hits.
Use the actual local entries as before. Suppose a blocked
sublist S has at least one local-return row for every color
represented in S. Then the mixed cut has **no** solution.

Indeed, use the proof in section 2 with the erased tuples.
For every color the local-return row excludes a b head.
The common expression must therefore select a single local i
at its head after the unanimous projections have been supplied.
The miss on that column might belong to a row with its original
global source still alive. But restoring that source cannot
change this head. Normalize with the remaining locals free
before erasing g or p. Such erasure takes a g or p head to b,
takes b to b, and preserves a free local head and its index.
Hence a miss there contradicts success of the actual row too.
This argument works with copies of a row and with a ground
local.

For synchronized rows this exclusion test is effective as well.
Guess the nonempty finite set of colors to use, restrict the
row relation to them and require a compatible return for each.
Section 3 then works unchanged. At a mixed cut with no
available split or discharge and no such obstruction, at least
one represented color must therefore still lack a local return.
This is a necessary condition only. For instance one before
row with a ground global assigned `g (λx.b)` has no local
return and no solution.

## 5. Where a regular row description comes from

For example, take a sequence of applications along a path.
Each letter fixes the global head, the child on the path and
one [sufficient move](tokens.md#2-a-smaller-kind-of-move)
for each of the finitely many kinds of row. The kind records
the original request index and whether the source is global or
local. A finite extra state travelling with a row is also
allowed. A letter can prescribe the transition and move for
every such state. Require the same prescriptions for all
histories currently of the same kind and state. A prescription
is relevant only where such a row exists.

The relation of one descendant row to that word is regular.
Guess its initial row and at each step follow one test of the
prescribed move in the selected child. Output the corresponding
new block. A continuation preserves the old mark if present.
A fresh return changes the old mark to a miss, if present, and
adds one new mark. To print the final string in one pass, guess
which return is the last, output earlier marks as misses and
allow no later fresh returns. Require a last mark exactly for
a final local source. Initial marked rows are handled as an
initial creation. This is precisely a finite automaton on the
two tracks. If a move is forbidden or absent for a reachable
kind and state, a single history witnesses that defect. Exclude
such words by the same operations.

A side child at a specified position uses the prefix up to
that position and the corresponding alternative child in
the last letter. If all its rows are inside, section 3 tests
it. One can demand success at every such side child, by
excluding existence of a marked position and child with
a failing side cut. Thus, for example, existence of a path
of these prescribed moves with all side children and the
terminal child solved inside is decidable, with **no bound**
on the length of the path or the number of returns.

The prescription matters. In the unrestricted search, the
move may depend on the entire row, and the syntax may query
an old local in the middle of the path. Section 5 alone gives
no finite-state description for such choices. A failure of
this restricted search therefore does not exclude a solution.


## 6. Checks

From the root run

```sh
python3 -B experiments/closed_children_overnight/j_five/cuts.py
```

[The script](cuts.py) compares the partial-assignment test
and the recursive construction against direct saturation of
ground term tables. Write P for `o → o → o` and S for `o → o`.
Use one global `h : (P → o) → o` and one local `v : S`.
The type of `λh v. M` is order five. Supply h as `λc.c a`
with a either projection of P or either constant. Supply v as
identity or either constant. These make 12 inside rows. Inlining
h leaves a first-order context after normalization, and conversely
a may be applied as `h (λt. t u w)`. Hence using just this
binary column for h is complete in this example. There are seven
joint tables. Of all 4,096 sublists, 48 work and 4,048 fail.
The three methods agree. The script also checks the cycles
through n = 7, all single deletions, and 54 typed evaluations
of the cyclic and open chains.

A mixed control shows why section 4 needs coverage by returns.
Give h two colors by using `a = λu w. g I` before and the right
projection inside. Give v a miss in the first and a hit in
the second. With the globals erased there is no total splitter
on both colors. At constant b for a, a term over just a,b and
two holes can only select a hole by having that hole already at
the root, so it selects the same hole at the other color.
The unary column has a miss. Yet `h (λt.t b (v b))` satisfies
both original rows. Adding a return with a erased and v a hit
in the first color makes a blocked, covered sublist. The script
checks the two original evaluations and the effect of erasing
the first source. Typed tests use both the long normalizer and
the three-value evaluator. Python 3.9.6, no packages. No claim
of formal verification or implementation of the general automata.
