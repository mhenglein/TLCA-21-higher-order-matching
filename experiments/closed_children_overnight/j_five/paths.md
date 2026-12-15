# A bound when each inside input reads one path

**Draft ordinary decision theorem at order five.** Allow arbitrarily
many simultaneous before and inside requests at
`J = λg.g (λx.x)`. Section 1 gives a finite test of the supplied
globals. It asks whether, on each relevant inside input, two
incomparable places in the written body can both contribute to a
single reading. If the test excludes this, there is a computable
sufficient bound on simultaneous local returns.

With q ≥ 1 before requests left and n possible inside tuples, a
successful list can be reduced to **at most `q n (2n+1)` inside
requests**. This is independent of the number and arities of the
old local variables. The table bound in section 5 includes the
initial list and the effect of one ordinary step.

The test allows repeated calls to the same callback, including
ones which need more than one test on it. The calls can depend
on earlier results. The before computation has no path restriction
except for the condition on its *erased* inside supplies. With
one before request even this last condition can be dropped for
its own erased tuple. Distinct inside tuples may be separable.
There is no nesting condition on the projections across requests.

The key is to use a different replacement for each **written
occurrence** of an old head. A branch of syntax puts a firm
restriction on the before rows that can need that occurrence.
The proof combines [the two-level reduction](rows.md),
[the single continuation for before](sparse.md) and
[compression by blocks](nested.md). In particular the same
variable can now occur at many starts, with incompatible
choices made separately there.

## 1. A finite test on each inside tuple

Use the [ground requests](rows.md#1-terms-and-levels) at
one atom o of order 1, with arrow order the maximum of one
plus the input order and the output order. Use long forms
modulo αβη with fresh binders. Inside, the only ground names
needed in the supplies are b and p. Erase g to `λf.b`.
A global has order at most four. A **local** is a variable
of type `oʳ → o`, including r = 0. Its inside entry is a
projection, constant b (miss) or constant p (hit).

At a written ground head we can add a *tag*, a fresh unary
variable around the result. Tags are for the proof only.
With the globals supplied and all other variables assigned,
the long answer is a word of tags ending at b or p. A tag is
read if it occurs in this word. Positions in syntax are ordered
by ancestry, including through leading lambdas on arguments.
Two positions are incomparable if neither contains the other.

Here is the finite test for one fixed inside tuple t. For each
global supply y, take its argument types `C₁,...,Cₖ`. In a
long argument `cᵢ = λf₁ ... fₐ.E` each f is a local by the
order bound. Use **first-order trees** E with the f as heads
taking ground children, and b,p as possible leaves. Place two
tags, red and blue, each once, wrapping incomparable nodes of
the forest of these k trees. In particular different trees
are incomparable. Reject t if

```text
y c₁ ... cₖ
```

can read both tags for any such choice. Call t passing if no
global rejects it.

This is effective despite the unbounded trees. Interpret o by
the four sets of tags, both b and p by the empty set, and a
tag by adjoining itself. Use full finite function spaces. This
detects the tags in a closed application exactly by the normal
word. Compute the finite tables of possible argument bodies
on all assignments to their f. Close under the f heads,
starting at the constants. Keep the set of tags used in the
syntax too. At a head require disjoint sets from the children.
Permit a tag around a node only when its whole tree is still
untagged. This gives exactly one tag of each color at
incomparable nodes upon taking disjoint sets with union both
in the forest. Empty forests never reject. The least finite
closure is exact by tree induction and printing a witness
for each new table. There is no definability assumption about
the functions in the full spaces.

### Why this tests arbitrary terms

**Lemma.** At a passing t, tag any ground occurrences in any
long body over the globals, spare and assigned locals. The
distinct written positions read are on one path in the body.

First examine one application of y. Supply all globals and
older local entries in its arguments and normalize each
argument separately with its leading f still free. These
arguments have exactly the forest form above, now with
possibly many tags and repetitions. Give every tag occurrence
in the normalized forest its own name for this analysis.
If two incomparable ones survive, turn all others into
identity and these two into red and blue. The two still occur
by substitution in the normal word. This contradicts the test.
Thus all the surviving occurrences in this forest lie above
or at one deepest occurrence in one tree, unless none survive.

All of them are visible together on **one** tuple of projections
and misses on that tree's f. To prove it, replace b,p in the
supplies and forest by b, the deepest tag by constant p and
the other tags by identity. The application gives p. Call
a denotable inside value safe at o if it gives b, and at arrows
if it sends safe denotable inputs to safe outputs. Every term
over b alone is safe by induction. At types of the f, the
safe inputs are exactly projections or misses. If no tuple
of these makes the chosen tree give p, all arguments are
safe and the erased y cannot give p. This contradiction
supplies the tuple. In the original forest on those same
projections and misses, the path to the deepest tag is
therefore read, including every tag above it. This argument
does not assume a single invocation or an evaluation order
for y.

Now induct on the **written** long body. A local head keeps
at most one child, and a tag at a head is above that child.
At a global head, if any tags in the arguments survive,
the preceding paragraph puts them together in one argument
on one assignment to its f. Undo the temporary renaming of
its normalized tags. The induction hypothesis for that
written argument puts their original sites on one path.
Terms inside it may themselves use the globals. This proves
the lemma, including the case where one written tag was
copied into several places by normalization.

Conversely, a failure of the finite test really can read
incomparable sites. Replace occurrences of p in the argument
trees by b, which preserves the two tags. The trees now
form an allowed body using the offending global, the spare
and the two proof tags. This converse concerns which places
are read. It says nothing about solvability.

## 2. Mark occurrences and remove unreachable branches

At a cut let Q be q ≥ 1 before rows with fixed global supplies
over b,g. Their goal is `g I` with `I = λx.x`. Each old local
has a projection or miss on each of them. Let R be any list
of inside rows, with at most n fixed global tuples, all passing
section 1 for now. Their goal is p. Allow arbitrary local
entries, including several hits or none. The common body has
no access to g or p. A spare b is allowed for the search.

Suppose M solves the cut. We may take an inside solution A
of R alone. The [inside decision](cuts.md#2-a-finite-obstruction)
can find one or reject its absence. Introduce a ground h with a
miss on Q and a hit on R. A implements it, since the miss is
least. We do not expand h in the smaller problem.

For **each occurrence** s of an old local x in M introduce a
separate variable of the same type. Write P(s) for the set of
before rows that

1. project to the indicated child at every strict old-local
   ancestor of s in the written body, and
2. project at x at s.

Ignore all intervening global heads and all variables bound
within M in this definition. They impose no condition.
Make a body N as follows.

* If P(s) is empty, put h instead of the application at s.
* Otherwise use the separate variable at s, with x's projection
  on P(s) and misses elsewhere on Q. In any argument slot j
  not selected on P(s), put h instead of that child.
  Continue recursively on the other children.

Before, this preserves success. For each row substitute its
old projections and misses in the original syntax. Beneath
an old head with a miss, or in a child that the row does not
take, changing anything has no effect, even under lambdas.
On the remaining syntax the transformations use the same
projections or misses. This is why P(s) needs no information
about the higher globals. Inside, first give each retained
occurrence its original entry on the row. N still hits, since
each removed ground subterm has been replaced by p, the top
inside result. N has no more ground heads than M.

## 3. Count the paths that matter

On R mark each retained occurrence s in N by its own unary
tag. Mark h by an extra tag if needed to distinguish a hit
there from one supplied by the globals. For one row, keep
the first appearance of each distinct s in its normal word.
By section 1 these sites form a chain of old-local ancestors
in N. All retained old-local ancestors of a read site must
be read **first**, with the projections along that path.
Indeed making the tag at an ancestor constantly b removes all
the tags below it. A descendant read before the first use of
that ancestor would survive this change, which is impossible.
A wrong projection or a constant would have removed that
descendant already. Thus each site has the same preceding
list whenever it is read, even if the site is copied.

Stop a recorded path at the first of the following events.

* An occurrence gives a hit.
* An occurrence projects to a slot not selected by P(s).
  Count this as a hit **at s**. Section 4 supplies it.
* The path ends at h or a global p. Call this a terminal.
  In this case record all preceding projections.

A read miss would end the word at b, so cannot occur.
A projection to an unselected slot goes straight to h.
A constant hit leaves no further tag below it.

For a fixed t, after fixing the entries of the sites already
read, the next new site is determined, or there is one fixed
terminal. To see this, replace each unread occurrence by a
constant returning its own fresh name. Free names reveal the
next site, independently of the entries replaced. One can
also see this by making exactly the unread tags constants
in the conversion to the word. Repetitions of a site already
read do not change its entry.

For each site s read on these paths, let C(s) be the nonempty
set of inside tuples t represented there. Give it the label

```text
P(s) × C(s).
```

Along paths these sets only shrink. Sites sharing a pair
(q₀,t) in their labels lie on one chain. Indeed t determines
the first site. The projections of q₀ at strict ancestors
fix the route to any later site carrying the pair, and t
determines the successive sites. This applies also when
the same old variable occurs at different places.

Group consecutive sites with equal labels into a **block**.
Such a block is a chain. No other child carrying a nonempty
label can branch off a nonfinal site of the block, since
that child's pairs would also be in the next site's label.
All rows of P(s) at a nonfinal site select the same slot
leading to the next site. A recorded path going on by that
slot cannot terminate before this next site. Its t occurs
at the next site, so determinacy gives that very successor.

There are at most `2qn−1` nonempty blocks when qn > 0.
Their labels are a family of nonempty subsets of a qn-element
set. Distinct labels are disjoint or strictly nested, with
no repetitions between blocks, by the chain property for
each pair. Add the full set and all singletons if missing.
In the containment tree every nonsingleton has at least
two children, which gives the bound. With n = 0 no blocks
are needed.

There are at most qn different terminal records, including
the tuple in each record. If no site was read, choose any
q₀. Otherwise take q₀ in P at the last site selecting the
recorded last projection. Such a row exists because an
unsupported projection was counted as a hit instead.
All earlier projections agree with q₀ too. The pair (q₀,t)
fixes the record by determinacy.

Retain Q as given to N in section 2. Use these new inside
tests with N's variables.

* For a hit anywhere within a block use one test per such
  t, retaining the projections strictly before the block
  and giving a hit to its first site.
* For a terminal retain its tuple and all its recorded
  projections. Give h a hit if the terminal is h.

All unspecified entries are misses. The same N works.
In the hit case replace the first tag of the block by
constant p. In the terminal case preserve the entire path.
Earlier projections and h where required suffice. Changing
unread tags to constant b cannot affect the normal answer.
These tag changes are exactly the stated changes at the
separate occurrences. A single h given a miss for a global
terminal is harmless since then h was never read.

This proves the bound `q n (2n+1)` on new inside rows.
The proof has counted blocks and terminals in the written
tree, without a bound on the length of any chain.

## 4. Return from the smaller list

Use simultaneous capture-free substitution. Noninitial sites
of blocks, and sites never read inside, can just use the
original old variable. At the start s of a block implement
its variable by the following first-order term over the old
locals, h and the spare. Abstract ground holes zⱼ, one for
each slot at s.

Run down the block with the original old heads. At each
nonfinal site continue in the unique selected slot and put
h in every other slot. At the last site use h on unselected
slots. In a selected slot put the hole for the projection at
the **first** site. In a singleton block this means zⱼ in
slot j. Otherwise every row in P(s) agrees on that first
projection.

On each before row in P(s) this is exactly the required
projection. Elsewhere on Q a miss imposes no condition.
On an original inside row stopping in this block the
implementation gives p. Up to the stop it follows the
selected slots, then receives a hit or takes h.
On a row passing through to a later block or terminal,
it transmits the required first projection. Section 3
ensured there was no exit earlier in the block along a
selected slot. All other required earlier projections use
either the same argument at an earlier start or the
unchanged original variable. The advertised h hit holds
at every inside row.

Thus the new columns, as implemented, dominate the promised
ones on every associated row. The
[substitution order](rows.md#1-terms-and-levels) proves that
*any* solution of the smaller problem gives a solution of
the larger one. Use A for h. If A happens to succeed before,
this is still above the ground miss. We never replace a
required projection by constant success before.

Here is the associated finite certificate, so the procedure
need not know M, its labels or its blocks.

1. Keep the before globals. Guess the smaller list of local
   columns and inside rows on the same allowed tuples.
   Use only projections or misses on the guessed before
   entries of local columns. Use
   the row bound and identify duplicate columns at a fixed
   arity. Each original inside row must be associated with
   a guessed row of the same tuple.
2. For each guessed column of arity r require one implementation
   over old locals, b, h and r holes. On an original before
   row with a required new projection, it must select that
   very hole. On each original inside row it must be at least
   the associated entry. Take h as a miss before and a hit
   inside. Check the availability of A once, on R alone.
3. To check the implementation, start with the vectors of
   b, h and the holes, one coordinate per original row. Close
   under the old first-order heads, whose entries are known.
   Results belong to b, p and the r holes. A hole denotes its
   actual projection. This is a finite exact test, by reading
   and printing the trees.

If several columns of the smaller problem coincide, using
one of their implementations suffices. Every demanded entry
is identical. Identifying variables in the smaller answer
does not increase its number of ground heads.

## 5. Finite search and the original returns

For fixed ground tests use the [ordinary steps](sparse.md#2-the-finite-menu).
There is at most one before continuation per before row,
with the same globals and projections or misses on new locals.
Its other requests are inside, with its globals erased. On
an inside row retain its inside tuple and old local entries.
Use ordinary sufficient sets of inside tests on the new
locals. All these choices can be computed, including a bound
K ≥ 1 on the number of rows from one row to one child.
No step increases the possible set of inside tuples, if
the erased before tuples are included from the start.

Let m be the number of initial rows and q₀ the initial before
count. With n the number of possible inside tuples require
them all to pass section 1. Set

```text
B = max(1, q₀ (1 + n (2n+1)))
L = max(m, K B).
```

Keep lists of at most L rows, with those tuple choices.
Allow the initial and ordinary local arities and arity zero.
For each arity r keep at most `(r+2)^L` columns by identification.
Compute least closure in this finite table.

* Use the inside decision for a list with no before rows.
* On at most B rows with a before row use ordinary steps.
* On a larger list with before rows use the certificate of
  section 4, requiring at most B total rows after reduction.

Ordinary construction and section 4 give soundness. For
completeness induct on the pair of ground head count of
a common long answer and row count, ordered lexicographically.
Ordinary steps on that answer strictly reduce the first
count in the child bodies. Sections 2–3 do not increase
it and strictly reduce the second count when used. Zero
requests can use b. In particular an implementation in
section 4 is never used as a smaller term in this induction.

**One before row.** One may omit the test of its erased
tuple d. On a large mixed list use the
[splits and covered obstruction](one.md#2-permitted-splits-and-the-erased-tuple).
Apply any available split first. These rules work for any
number of inside tuples. They use only that d is over b
alone. After removing unanimous projections, if there is
no split, any inside row with tuple d makes the list
impossible. Otherwise all the inside tuples actually present
pass section 1 and the proof applies. Splits reduce list
size without increasing head count. Keep d in the count n.

The table decides the ground problem. For a computable
sufficient bound in the original [local-return search](tokens.md),
first decide the input in scope. Give zero on a negative
answer. For a positive answer reconstruct a long solution,
including the implementations. With D its ground head depth
and K₀ ≥ 1 a per-child branching bound in those original
menus, `m K₀^D` suffices by applying their completeness
proof to this actual term. If those menus require initial
source choices, use the successful choices supplied by
tagging the reconstructed term. This argument concerns the
ordinary starting requests of that search, with the source
in the global inputs. It does not apply its menus directly to
an auxiliary row with several local hits. The new certificates themselves
are not required to be single-source moves.

For pure substitutions also test pure inhabitation in the
leading context. Replace the spare in a successful long term
by a fixed pure ground inhabitant there if possible. For
unrestricted substitutions use the
[spare and extra-atom convention](rows.md#1-terms-and-levels).
For nested inputs apply the [finite disjunction](rows.md#3-removing-nesting-from-the-input)
first. A negative decision requires exclusion of every
alternative. A failed path test gives no negative verdict.
The order-five bound is on unknown types. J has order four.

## 6. A repeated call and a boundary

Take S unary, P binary, `C = P → S → S → o` of order three
and `Y = C → o` of order four. Write L,R for first and second
projection, D for constantly b at P, Z for constantly b at S,
I for identity and `K z = λw.z`. Use this dark supply.

```text
B c = c L (λz. c D (K z) I) I
Y₀ c = c D Z (K (B c))
```

The path test passes. In the callback tree the only
branching head is the first argument f. Across all the
calls f is D or L. A right child can never be read.
Deleting all right children leaves only one path, no
matter how often the body is entered.

Before, consider `c f v w = w (f (g I) b)`. The application
of Y₀ hits. The term `c′ f v w = f (g I) b` meets every
before test on projections or misses that c meets, but Y₀
misses on c′. A dark call must continue. Thus for this c
the only child needs more than the one test allowed by
[the protected-child criterion](occurrences.md#4-a-decidable-class-of-repeated-calls).

Nor is Y₀ a [fixed conjunction](segments.md#1-the-condition)
inside. On these three callbacks its answers are p,p,b.

```text
c₁ f v w = w (f p b)
c₂ f v w = w (v p)
c₃ f v w = w (f (v p) b)
```

A common successful test for c₁,c₂ either hits at w or
has w identity, f left or hit, and v identity or hit.
Every such test passes on c₃. This rules out a conjunction.

Changing D to R in the inner call of B can defeat the path
test. At `c f v w = w (f (red (v b)) (blue b))` the outermost
w of Y₀ enters B. At L it reads red, then v calls the
callback at R and reads blue. These tags lie in opposite
arguments to the same written f. Only the changed supply
has the second projection available.

## 7. Checks and open point

From the root on Python 3.9.6 run

```sh
python3 -B experiments/closed_children_overnight/j_five/paths.py
```

[The program](paths.py) closes the two-tag tables of section 6
on the 20 argument inputs used by those two supplies. Unary
arguments in that calculation are constants or union with
a fixed set. The closure has 182 entries, 78 with both
tags placed. Of these, zero read both for D and six read
both for R. There are also two open normal-form checks,
five typed outcomes and 16 common successful inside tests
of c₁ and c₂, all successful on c₃.

The reconstruction check uses a fixed tree with repeated
binary and unary variables, a ground variable and global
choices that can change the path between tuples. It takes
all 289 ordered pairs of successful before assignments in
the sample and one triple. For each it uses all 458 successful
inside rows on the sample. In the 132,820 associations,
29,359 hits move to an earlier site. The check computes
the new requirements and separately evaluates the old and
new trees, the actual replacements and the reconstructed
trees. It includes projections without before support,
global and h terminals, and distinct blocks starting with
the same old variable. For the triple, 44 typed trials
including a surrounding Y₀ are checked both by normalization
and by the finite evaluator, with 22 product checks.

These are bounded controls. They do not implement the
general decision procedure. No independent review or Lean
check is claimed. The issue for the general bound is what
can replace the chain property if one tuple reads
incomparable occurrences. They need not have compatible
before supports or be read in the same order on different
tuples.
