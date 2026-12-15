# A computable bound from the order of first readings

**Draft ordinary theorem at order five.** For one before request
at the identity child `J = λg.g (λx.x)`, there is a computable
sufficient bound on simultaneous local returns in either case below.
Allow arbitrarily many inside requests with n different fixed global
inputs. All local entries can vary. The two tests on the globals
are effective.

* All but at most **one** inside input pass the
  [path test](paths.md#1-a-finite-test-on-each-inside-tuple).
  The remaining input is arbitrary.
* The inside inputs pass the **block test** in section 3. They may
  all read several arguments of one call, in different orders.

Here we need not count or test the erased input of the one before
request. No restriction is placed on that request's globals.
Section 5 gives a version with several before requests, subject
to a further condition on how their continuations project.

The proof searches a finitely branching tree. It discards a branch
when a later list would already solve an earlier list by deleting
and renaming variables. This gives a stopping argument, without
an elementary size estimate. Crucially the comparison is between
**chosen intermediate lists**. Comparing all reachable lists in
this way would run into the [three-input obstruction](lags.md).

## 1. Describe a solution by lists of first readings

Use the [two levels](rows.md#1-terms-and-levels) with one atom o
of order one, arrow order `max(1+domain order, range order)` and
αβη equality. Work in long forms with fresh binders. Globals
have order at most four. A local is a variable of type `oʳ → o`,
possibly ground. Use the [spare](rows.md#1-terms-and-levels) b.
Before, require `g I`, where I is unary identity. Inside, require
a fresh ground p. The witness cannot mention g,p directly. Inside
erase g to `λf.b`. A local entry is a projection or a miss (constant b),
or inside also a hit (constant p).

Let Q be the list of remaining before requests and R be the inside
requests at a cut. Assume Q nonempty. For now require, at each
local x, that **all projections on Q select the same slot** j(x).
Misses may be arbitrary. This holds in particular for a single
before request. An input t inside fixes only the globals, so
there may be many rows with that t.

First solve R alone by the [inside decision](cuts.md#2-a-finite-obstruction).
Reject on failure. Write A for the resulting term. Use one new
ground variable h, missed on Q and a hit on R, implemented by A.
At a local x with no projection on Q replace the entire application
by h. At each other local x replace its application recursively by
a unary letter uₓ on the transformed child j(x). Use these entries.

| Input | Value of uₓ |
|---|---|
| Before | I at a projection, miss at a miss |
| Inside | I at projection j(x), miss at a miss, hit otherwise |

Implement uₓ by applying x with the argument in slot j(x) and
A in all others. This is [the unary reduction](one.md#3-replace-old-locals-by-unary-tests).
A miss before at x is still a miss, including at the shifted level.
At a before projection only the prescribed child matters. Inside the
changed operation dominates the old one. Thus a common solution M
gives a solution M′ with no more ground heads. Variables bound within M
are unchanged. The implementations need only give the promised values
or better, and work by simultaneous substitution without capture.

On each t occurring in R, supply the globals in M′ but leave h
and the letters free. The result is a word ending in b (bad),
or p or h (good). Keeping only the **first** reading of each letter
in the word preserves the effect on every inside row. Indeed the
entries are identities and constants.

Here is an extra operation needed for the comparison. Give **each
written occurrence** of a letter a separate name, even those of
one uₓ. Substituting back recovers the words just described.
For each t keep the site responsible for the first reading of
each original letter there. Take the union of these choices across
the inputs. Replace all other sites by identity. If there were k
original unary letters, at most nk sites remain. This deletion can
only help before, since a deleted entry was I or miss. Inside, with
the original entries restored at the retained sites, all first
readings of the original letters are preserved. The calculation
allows copying by the supplied globals, including uses under binders.
Deleting a written unary head simply selects its child.

For each represented t record a word Wₜ of the remaining **site
names**, keeping first readings now by site. Record the endpoint
as good or bad. Names are distinct within a word. A bad word cannot
be empty. Use these records to make the following intermediate list,
called a template.

* Keep Q and its globals. Each site takes the before vector of the
  letter it came from. Give h a miss before.
* For each site in Wₜ make one t row. Give the earlier sites in
  this word I, the chosen site a hit, and all other sites and h
  misses.
* If good, add a t row with I throughout Wₜ, a hit at h, and all
  sites outside this word missed.

The transformed body with separate names solves this template,
with no increase in ground head count. In the extra row the terminal
can actually be p even if h is never used.

Conversely, **any** solution of the template gives a solution at
the original cut by the implementations above. On each original
inside row the chosen entries dominate at least one of its t rows.
Use the first constant along Wₜ, necessarily a hit, or the extra
row for a good endpoint if all pass. On Q use the recorded before
vectors. The substitution order justifies this comparison through
every higher argument.

These are finite choices without M. Guess at most nk sites and
their source letters, the words with no repeat of a site, and the
endpoint flags. Check domination as just specified. Every site
must occur in at least one word. With R empty, take no sites,
no words and keep h. The same proof applies.

## 2. Two families of orders

A template will be presented by a finite ordered tree. Each leaf
represents one site and carries two labels, its before vector and
the subset of represented inputs reading it. At each internal
node, for each represented input, specify a permutation of the
children. Reading the leaves in these orders, omitting leaves
not carrying that input, must give exactly its word. Require
between two and d children, where d is the maximum of 2 and all
global and local arities in the syntax. These arities are bounded
by the initial types and their subtypes. Allow a separate empty
presentation for zero sites. There are finitely many presentations
to try at the given number of sites. An explicit guessing algorithm
can label the leaves by site numbers for this check, then forget
the numbers.

**First family.** Suppose all except possibly one represented t
pass the path test. By [the path lemma](paths.md#why-this-tests-arbitrary-terms)
a passing input reads sites in one chain of written ancestors.
An ancestor is read before a descendant even on the exceptional
input if the descendant occurs. Indeed replacing that ancestor
by a constant erases every copy of the descendant. If the
descendant came first, its tag would survive in the word.
Thus ancestry and the exceptional word can be extended to a
common total order. A cycle would give a reversed ancestral
pair on that word, by contracting the portions using only
ancestry. A binary tree in the common order presents all words.

**Second family.** Allow separate permutations of the children
at every written node. Section 3 shows how to check a sufficient
condition for this presentation. Use the written tree with one
leaf per site. At a unary site take the site leaf followed by
its child subtree. At other heads use the written argument
subtrees, ignoring their leading lambdas. Remove empty parts
and contract single children. Permutations on unused children
can always be completed. The proof needs one common underlying
tree for the whole template.

## 3. The block test

Fix one inside tuple t, and each supplied global y in turn.
If y has arguments c₁,...,cₐ, each of order at most three,
form the [test forest](paths.md#1-a-finite-test-on-each-inside-tuple).
That is, an argument `cᵢ = λf₁ ... fₘ.E` has a first-order body
tree over the f with b,p also allowed. A tag is a fresh unary
wrapper. Different arguments have disjoint binders. Read tags
from the outside in on the normal word of `y c₁ ... cₐ`.
Exclude both of the following.

1. Two tags placed once at incomparable positions **within one**
   argument tree are both read.
2. Red and green are placed once in one argument tree, blue
   once in a different tree. The first readings of these tags
   are red, blue, green in that order. Allow comparable positions
   in the first tree, including adjacent nested wrappers.

This is a weaker demand than the path test. The word `red blue red`
alone would not violate the second condition. First readings count.

For effectiveness use as ground domain the finite words without
repetitions over the two or three tags, with b,p empty. Prefix by
a tag and discard later repetitions. Use full finite function
spaces. This model reads first occurrences exactly by conversion
to the normal word. Compute possible argument tables by finite
closure, retaining the set of tags written in each tree. Start
with b,p, apply the f with disjoint syntax sets on children, and
wrap with a tag not already used. For condition 1 wrap only an
untagged tree. Select the placements across arguments as specified.
These closures are exact by induction on trees in one direction
and retention of a witness at each insertion in the other.

**Proof that this suffices.** For arbitrary written arguments of y,
specialize all globals and assigned outer locals. Normalize each
argument with its leading f and its site tags still free. Use a
different temporary name for **each** tag occurrence in this
normalized forest. Erasing all tags except a chosen two or three
by identity preserves their first-reading order. Consequently
the read occurrences in each normalized argument lie on one
chain, and all its first readings form one block among all the
arguments. Otherwise there is a forbidden pair or triple.
Within one chain the first readings follow ancestry by the
constant substitution in section 2.

For each nonempty block, the occurrences in that normalized
argument can be read together on **one tuple of projections and
misses** for its f. Here are details since the supply may call
its arguments repeatedly. Replace b,p throughout by b, the
deepest read tag of this argument by constant p and **all** other
tags by identity. The result is p. At o call b safe, and at
arrows call a denotable inside value safe when it maps all safe
denotable inputs to safe outputs. A term over b alone is safe
by induction. At f types the safe inputs are exactly projections
and misses. The supplied y and the other arguments are safe after
this change, so this argument is unsafe. Hence some such tuple
reaches the marked occurrence. Reinstating the tags on that
tuple reads all the tags down to that occurrence in order,
as a prefix. Every tagged ancestor of the occurrence was also
read in the original application.

Now return to the written sites. Different normalized copies
can refer to the same written site, but only within the same
argument. Keeping just the first such reading preserves the
block property. By induction on the written body the first
readings in each argument on its chosen tuple are presented by
its written subtree. Taking a prefix just restricts the set of
leaves. Combining these restricted orders in the block order
gives the desired permutation at y. A local with its value
supplied selects at most one child. A unary site is read before
its remaining subtree. Ground endpoints contribute no sites.
This proves the assertion simultaneously for every assignment
of outer locals by projections and constants. In section 1
the sites themselves are the free unary wrappers and h can be
set to b for this argument.

## 4. Comparing two templates and stopping

Keep as finite control the surviving before requests with their
global inputs, the represented inside inputs and their endpoint
flags. Compare presentations only at equal control. Compare
empty presentations with each other. For trees use ordered
embedding as follows.

* A tree fits in a tree with the same root label when the
  corresponding children fit recursively. Internal labels
  include the degree and all permutations.
* It also fits if it fits in a child of the second tree.

These rules are decidable on finite trees. If an earlier tree
fits in a later one, the leaf injection preserves both membership
in each input and its order. In particular, on each later word,
removing the unmatched leaves gives the entire earlier word
after renaming.

**Any later solution now solves the earlier template with no
increase in ground heads.** Replace the matched site variables
by the corresponding earlier ones, and unmatched sites by I.
Keep h. Before, matched entries agree, and I dominates any
deleted miss. For an earlier site row use the later row for
its matching leaf. Every preceding site in that later word
either matches an earlier preceding one or has been set to I.
The chosen hit is preserved. For an extra endpoint row use the
matching extra row. All unspecified demands are misses. This
proves the assertion by substitution. In long syntax the
identities just select children.

Here is the finite-tree fact used for termination, the bounded
degree case of Kruskal's tree theorem. In an infinite sequence of
these trees some earlier one fits in a later one. For completeness,
suppose a sequence with no such pair exists. Choose each successive
tree smallest by node count subject to the prefix still admitting
such an infinite sequence. Among the immediate child subtrees of
the chosen trees every infinite sequence has a fitting pair.
Otherwise pass to a bad subsequence whose parent indices strictly
increase. This is possible since a finite prefix has only finitely
many children and repetitions fit. Splice this subsequence in at
the first parent index. No earlier tree of the retained prefix can
fit a new subtree, since then it would fit its parent. This
contradicts the minimal choice at the splice. Finally take
infinitely many chosen trees of one root label. Their child tuples
must have a fitting pair component by component. Indeed in any
sequence with the fitting-pair property on every subsequence,
there is an infinite subsequence with all forward pairs fitting.
Select an element and an infinite tail uniform in its comparison
with that element, repeating inside the tail. Infinitely many
selected elements with the same comparison give the assertion,
since a bad subsequence is impossible. Use this successively at
the finitely many child coordinates. The two roots now fit, a
contradiction. Finite controls and the empty case are handled
by taking an infinite subsequence of one kind.

**Search.** Start with one prepared list.

1. Use the inside decision when Q is empty. With just one before
   row one may first use the [splits and covered
   obstruction](one.md#2-permitted-splits-and-the-erased-tuple).
   Eliminate unanimous projections. Split whenever possible,
   solving the strictly smaller groups separately. If unsplit,
   an inside row of the erased before tuple rules out a solution.
   This is why that tuple need not pass either test in the
   one-before version.
2. With Q still nonempty take a template from section 1 with
   an allowed presentation from section 2. Try all choices.
   Discard the choice if any earlier template on this same
   branch fits in it at equal control.
3. At a retained template take **one ordinary head step** using
   the [sparse menus](sparse.md#2-the-finite-menu), then recurse on
   each required child starting at step 1. Inside keep the actual
   old assignments and tuple, using ordinary inside tests on new
   locals. A before row gives at most one before continuation
   and may send inside rows on the erased tuple, with the older
   local entries shifted. Empty demands may use b.

Every node has finite branching. On an infinite branch splits
alone cannot continue forever. There would be infinitely many
templates, hence a forbidden pair. A finitely branching tree
without an infinite branch is finite, since an infinite tree
would have a child with infinitely many descendants at each
stage. This proves termination for negative inputs as well.

Soundness uses only finite derivations, expanding implementations
and splits. For completeness, at each solvable cut choose the
template supplied by a solution of **minimum** ground head count.
At a template use an ordinary step witnessed by a minimum solution
there, which need not be the solution used to choose that template.
Children have strictly smaller minimum count than this template.
Splits and passage to a template never increase minimum count.
A discarded template on these choices could therefore solve an
earlier one with strictly fewer heads than its minimum. This
contradiction proves completeness. Using the size of the expanded
implementations for this descent would be unjustified.

## 5. Several before requests and the return bound

Let there be q₀ before requests initially. Use the same method for
arbitrarily many of them under these effective hypotheses.

* Include all erased before tuples in the inside inputs. Apply
  either family of section 2 to this finite set together with the
  initial inside tuples. An initial local with disagreeing before
  projections may be treated as a global and counted in these
  tuples. Its order is at most two.
* At each global y take any nonempty subset of remaining before
  requests, and independently at each take any tuple of denotable
  argument values on which that application succeeds. Require
  some simultaneous choice of sufficient sparse moves met by
  these arguments with the following property. **If all these
  before requests continue to one and the same child**, then on
  each new local all their projections agree, ignoring misses.
  In all other cases impose no condition.

This second test is finite by [the table computation](rows.md#2-computing-the-finite-data)
and the sparse menus. It holds automatically with one before request.
Use just the allowed moves in step 3. They suffice even if the
actual arguments on the several requests come from one common
body, since the test covers their tuple of values.

If a child inherits strictly fewer before requests, simply **move
its new locals into the globals**. That is, remember their values
in each input tuple from here on, also when shifting. Their entries
are low-order projections and constants, so the path and block
tests on individual tuples are unchanged. Along one branch this
can happen at most q₀−1 times while a before request remains.
There are finitely many such contexts and extensions of input
tuples. Keep them in the finite control. Other moves keep all
before projections agreeing on each local by the test. At a
template the new locals are unary or ground anyway.

For the **first family** there is one extra detail. Multiple
extensions of the exceptional input might appear. Require the
first-family test also after the bounded extensions, counting
different extensions as different inputs. One can enumerate all
these finite menus of extensions in advance. A simpler sufficient
condition is to require agreement on the new projections for
each child among all before continuations into it, including if
the number drops. In that case always keep new variables local
and no extension is needed. For the block family there is no
further restriction. In this several-before version one may skip
the optional splits and covered test entirely.

**Computing a sufficient bound.** The finite tree itself bounds
the number of rows needed in this search. For the original
[single-source moves](tokens.md), use this algorithm on ordinary
initial requests with the source in the input parameters. Return
zero if negative. Otherwise print an actual long witness with all
implementations restored. For m initial rows let D be its ground
head depth and K ≥ 1 the maximum per-row number of tests to one
child in the original menus. Then

```text
m K^D
```

bounds even the total simultaneous rows on a successful original
derivation. Use [the source and move proof](tokens.md#3-why-these-moves-suffice)
on the printed term, including the initial source choices.
This does not assume the intermediate templates themselves
are single-source moves. For pure answers check pure inhabitation
in the original leading context and replace b by a pure ground
inhabitant there before computing the depth. For unrestricted
answers use [the spare convention](rows.md#1-terms-and-levels).
For nested inputs use [the finite disjunction](rows.md#3-removing-nesting-from-the-input)
first. A disjunct outside the hypotheses has no negative verdict
from this method.

## 6. Examples and checks

Write `S = o → o` and `P = o → o → o`, of order two. The
[three-input family](triangle.md#1-a-fixed-set-of-supplies)
passes the block test. Its three y values each read a single
argument at projections and b. The other supply `r f z = f z`
can see one chain in f and then z. It can see both, so none
of the three inputs passes the path test. The periodic words
therefore give examples with unboundedly many sites in the
specific displayed presentations. The comparison can delete
whole periods. This does not give a lower bound on other terms.

Permutations can actually differ. At type `S → S → o` use the two
values `λf k.f (k b)` and `λf k.k (f b)`. In either value each
argument receives a single ground input, and contributes at
most one chain before transmitting that input or stopping.
These pass the block test. They read the two given unary
markers in opposite orders.

For failure of the block test take `r : (S → o) → S → o`
of order four with `r c d = c d`. Take
`c f = red (f (green b))` and `d x = blue x`. The reading
is red, blue, green. With this supply on just one input and
path supplies elsewhere, the first family still works.
A witness taking r as a parameter can have order five,
while J has order four.

Run with Python 3.9.6 and no packages from the repository root.

```sh
python3 -B experiments/closed_children_overnight/j_five/orders.py
```

[The program](orders.py) checks deletion and renaming on 512
triples of readings, including repeated copies and separate uses
of the same letter. It checks 12,468 template tests and 22,656
old positive rows. In 6,144 pairs of small trees with varying
permutations it finds 384 embeddings and checks 4,224 dominated
rows. There are 432 placements and endpoint choices for the
three-tag test on the permutation supplies, and open normalization
checks including the interleaving example. Four deletions on the
periodic family use 76 typed tests by long normalization and an
independent finite evaluator, including negative controls, plus
twelve products by normalization.

These are bounded checks. They do not implement the general
search. No independent review or Lean verification is claimed.
With two inputs reading across branches there need not be a
common total order. With interleaving there need not be a block
order either. This proof gives no general return bound in those
cases.
