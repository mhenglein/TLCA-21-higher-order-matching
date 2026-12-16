# Two before requests and one inside request

**Ordinary result for review.** At `J = λg.g (λx.x)`,
a prepared list with at most two before tests and at most
one inside test of one unknown of order at most five has a
computable sufficient bound on simultaneous local returns.
There is no agreement or separation hypothesis. With one
before request [the earlier bound](common.md) allows any
number of inside inputs.

This improves the [three-test result under agreement](triple.md)
for a mixed list. It also handles three before tests when
one has g only in closed identity calls `g I` after the
supplies are normalized. Replace just those calls by the
inside pin p in that test. Indeed with the calls abstracted
as a single ground name the answer can only be that name
or b. This does **not** convert an arbitrary before test.

In the difficult case at a cut one before test has already
produced inside rows and the other has none. At the first
conflicting selector on the former input we can stop.
On the extra inside input a test may continue past that
selector. We replay its whole remaining test sequence
in one unary function. This gives a template with at most
**14 inside rows at that kind of cut**. The full search
can still have larger cuts. There is no Lean verification
or independent review.

## 1. Conventions and reduction to the difficult case

Use one atom o of order one and arrow order given by
`max(1+domain order, range order)`. Write `S = o → o`,
`I = λx:o.x` and `g : S → o`. J has order four. Use
αβη equality, long forms and capture-free simultaneous
substitution. We use [preparation](rows.md), including
for repeated and nested occurrences, with the closing
rule for arbitrary open substitutions and the additional
inhabitation check for pure ones. At a before request
the supplied parameters are over b,g with target g I.
At an inside request the supplies are over b,p with
target p. The ground answer can write its parameters
and b, with no direct access to g or p.

Use [packing](uniform.md#2-a-common-type-for-all-the-parameters)
and the [one-slot library](retry.md#5-what-remains-on-an-arbitrary-list)
as in [the common-tree proof](forks.md#1-tests-and-terms).
Packing is valid at both levels. Here **leave the initial
inside request inside**. Denote its input, the tuple of
globals, by u. The two before requests can also produce
inside rows on their respective dark inputs d, obtained
by erasing g. An input fixes the globals, but its rows can
have different old local assignments. A local can be
a miss D, a projection, or inside also a hit H. Write
L,R for binary left and right. All local arities are at
most two. Keep a common inside solution A to the inside
rows alone by [inside synthesis](cuts.md), rejecting
failure. This uses the repository's projection result
based on Padovani's cellularization.

Take local splits, remove unanimous projections and
split by a total separating query whenever available.
A query is over the globals, b and two ground holes, with
one promised hole per branch. Require its directions on
the dark input of every before row and on the represented
inside inputs, permitting an unconditional p on an inside
input. These promises are effective by [the finite query
test](cuts.md#1-a-fixed-finite-family-of-global-tests).
On a dark input the prescribed hole must be selected,
which persists before. Count only splits giving strictly
smaller lists. The same witness works on any sublist.
Without before rows use the inside decision. With one
use [the one-before decision](one.md), since at most
two other inside inputs remain.

At an unsplit solvable list with two before rows, at least
one of their dark inputs has no inside row. Otherwise
normalize the witness on each represented inside input
leaving the old locals free. The head cannot be b. An
unconditional p among local heads, or two different local
heads, gives a total split by supplying constants at the
holes to the locals. A common local head also heads the
before computations, since erasing g cannot create it.
It has no miss anywhere, giving a split or a unanimous
projection. This is the [covered obstruction](cuts.md#4-a-necessary-condition-at-a-mixed-cut).

There are now at most two represented inside inputs.
If there is only one, none, or two with no separating
query between them, use the [common-tree templates](forks.md#3-one-tree-for-the-inside-inputs).
With two before rows every conflicting selector is total
on those rows. That construction at the cut needs no
extra test concerning partial selectors, and works also
with u containing p. With two separable inputs we are
left with the following configuration.

* One before request a has its dark input t represented.
* The other w has no inside row at its dark input.
* The second represented input is u, distinct from both
  dark inputs. A query separates t and u and may miss on
  the dark input of w.

For use in the completeness proof call the pair t,u
**relevant** if t is a dark input of a current before row,
u is still present and distinct from both dark inputs,
and t and u can be separated. Keep the two row identities
even if their dark inputs coincide. The configuration just
displayed has distinct dark inputs.

## 2. Why the first choice on t can be terminal

Use the [maximum price](forks.md#2-a-condition-used-only-to-prove-completeness)
on the finite library. It cannot increase on replacing
locals by first-order expressions in new locals and holes.
At a template take a least-price successful witness.
For any global head step retaining both before requests in
a child, each fresh binary slot at that child is first
used **under g on both** before continuations with opposite
projections. This is the [restart argument](retry.md#3-restarting-on-a-mismatch)
at minimum price. Choose the moves by marking the origin
at this head independently per request, as in [the child
test proof](forks.md#choosing-the-child-tests). In particular
after supplying the child globals and old locals, its
path to g under the continuing assignment cannot read a
fresh binary slot. If the origin is in the child, retain
all g's in that argument when marking.

We maintain one property of the **inherited** binary
selectors which have different directions on the two
before rows. For each relevant t,u, at every row of
input t the selector has D, H or the direction it has
on the corresponding before row. It cannot take the
other direction. We require this at templates even for
selectors that were newly bound in the preceding step.

Here is how this is used and maintained.

* Initially there are no such selectors. Splits restrict
  the lists. On an ordinary step an inherited selector
  keeps its old entries or receives the before projection
  on a new shift. An existing inside row cannot change its
  global input. If u as a distinct third input disappears,
  it cannot return with both before requests still present.
* In a common-tree template no relevant t has any rows.
  Otherwise this t and u would give a separable pair.
  The condition on the new template is empty.
* In the separated case below the **first** conflicting
  selector on t, when reached, can only be inherited.
  Its new template demands on t will be R in the orientation
  below, with every other selector at D. This resets the
  property at the next template.

The price argument only uses a minimum at the template
or after splits before a global step. In particular **do
not minimize the child before using the assertion on fresh
slots**. Use the concrete child of the minimum-price
parent to produce the next template.

## 3. A guarded word on each input

Use the particular successful body M from the descent.
Introduce h of ground type with D before and H inside,
implemented by A. We can also introduce a unary name G
with the following promises.

```text
            w       a       every inside row
G           D       I       H .
```

For the implementation at t normalize M with the before
globals of a, leaving the old locals free. In the resulting
first-order tree cut each g and its whole argument to a
hole z. The prescribed before projections lead to z.
On every inside row of t the old erased tree already
found p before reaching any of these cuts. So this
expression gives p there. On u use A. Combine the two
by the separating query and abstract z. If the query
gives p outright inside, that also works. The before
obligation on w is only a lower bound. This is the
[guard construction](triple.md#4-two-inputs-with-a-separating-query).

Make these changes to the old locals in M.

1. For one missed on w with a projection at a, use G
   on the indicated child. With no projection use h.
2. At a local projecting on w and having no conflicting
   projection on a, use the [ordinary unary test](one.md#3-replace-old-locals-by-unary-tests)
   on that child. It passes on w, and on a passes or
   misses according to its original prescription. Its
   implementation puts A on every other arm.
3. Orient every conflicting binary x so w takes L and
   a takes R, swapping its old arguments and implementing
   by the reversed selector if necessary. Use
   `x(s, G(r))` for its application to s,r. Call x a
   selector in the rest of the proof.

These changes preserve both before computations on their
chosen paths. In particular they cannot expose a previously
unread fresh selector on the way to g. On the inside rows
they only improve the original answers.

Supply the globals for one inside input. Until h, a G,
a p or a b, read the unary names and the selectors, always
following the left arm of a selector. h, G and p give good
endpoints and b a bad one. This is well-defined by leaving
the old names free and taking long normal forms. Copies
of a selector keep a guarded right arm. Keep first readings
only. A unary I or a selector L passes. R or H gives a hit
and D fails. All original inside rows pass their word
tests.

At t the unary prefix α before the first selector uses
only names passing on a. Indeed on restoring g and assigning
the before locals, a unary miss here would fail on a.
A first selector J₀ is also read **before** g on a.
Consequently J₀ is inherited by section 2 and all actual
rows of t reaching it have R or H. For purposes of the
template we can end immediately at J₀. This assertion
concerns the actual rows. At an arbitrary valuation the
L arm could continue.

At u write β for the unary prefix up to its first selector
F, and W for its entire word, including β. Either first
selector may be absent. They can coincide. Write Sᵤ for
the set of **unary** names in W.

## 4. Shortening the two prefixes

We need at most **five** ordinary unary names. Keep some
of α and β, replacing every other ordinary unary by I
everywhere in the changed body. Each kept name will be
implemented by a word of the original unary tests.
Require

1. expansion and first readings recover α and β exactly,
2. before promises hold, and
3. for each kept name belonging to Sᵤ its entire
   implementation uses names from Sᵤ.

Every name passes on w. Call a name full when it also
passes on a. Every name of α is full. Only a name
private to β relative to α may be non-full in these
prefixes. Composing full names therefore suffices for
a full name, and any word is allowed for a non-full one.

First omit requirement 3. A common initial segment
can be represented by its first name with implementation
the segment itself. Remove the segment and use
[the three-letter rule](triple.md#three-retained-letters-suffice)
on the remaining words, whose first names now differ
if both are nonempty. This uses at most four names
in total. In detail, two private names can print
the two words, choosing a non-full one in β if needed.
In the inclusion case the smaller word has only full
letters. Use its last letter in the larger word to
print the smaller, printing the larger first through
a preceding private letter if possible. Where their
first segments have the very same set, their distinct
first names print these segments in their own orders.
A non-full letter can print the longer word when the
prefix of full letters has ended. The cited rule gives
the case distinctions, including empty words.

To enforce 3 proceed as follows.

* If each prefix has a private name, use the two
  private names as above. For α take one outside Sᵤ
  if possible. Otherwise all of α belongs to Sᵤ.
* If α is contained as a set in β, use the four-name
  rule directly. Likewise if all of α belongs to Sᵤ.
* Otherwise β is contained in α and some letter of α
  is outside Sᵤ. Cut α just before its first such name z.
  Use the four-name rule on this prefix and β. They
  are both full and contained in Sᵤ. Also retain z
  with implementation α. This last word restores the
  remainder of α. Any further retained letters there
  print only repeats since all of β belongs to α.

This proves all three requirements. The third will
be needed when W passes every test and the endpoint
has to do the work.

## 5. One replay at the extra input

Keep F and J₀ when present, just once if equal. Implement
them by their old oriented selectors. Replace every other
selector by F if possible, otherwise by J₀. When neither
is present keep one representative if needed before, with
no inside requirements. All these selectors have the
same two before projections.

When F is present use one more unary V. Implement it by
the word W of **original** tests. At an old oriented
selector x the corresponding unary is `λz.x z A`.
It passes on w. All ordinary unaries in the word pass
there too. Give V the lower bound D on a. On an inside
row V is the identity if W passes all letters, otherwise
the constant at its first nonpassing result. In particular
if W succeeds before its endpoint then V is H.

In the modified syntax, at every occurrence using F,
including one obtained by replacement, put

```text
F (V s) (G r) .
```

An occurrence using a different J₀ retains the guarding
of section 3. This syntax preserves the before computations.
V passes where the L arm is chosen, G where the R arm is
chosen. On t only the shortened α and possibly J₀ have
to work. If J₀ = F, V is not read on its terminal R.

Here are the inside tests for the new syntax. In all
of them put h and G at H, and other unspecified entries
at D. Use the shortened prefixes with the retained names.

* For each position in either prefix require a hit with
  all its predecessors passing and that letter at H.
* On t after all prefix passes, require J₀ at R when
  present, or an endpoint test when the endpoint is
  good. With no selector and a bad endpoint take no
  further test. If no F occurs at u use the same endpoint
  rule there.
* At u with F present, after all prefix passes take
  a test with F at R and another with F at L and V at H.
  If W has a good endpoint also take a test with F at L,
  V at I, every kept unary in Sᵤ at I and each other
  retained selector actually read in W at L.

The modified witness passes all these tests. In the last
one every old selection in W still passes, now using F
or the other retained selector, and the endpoint still
hits. There are at most `5+1` tests on t and `5+3` on u.

On each old row the implementations dominate one of the
new tests. A hit along the old unary prefix gives one
on the shortened prefix by section 4. At J₀ on t, R
suffices and H dominates R. On u at F a hit or R
also suffices. If F passes, V replays all of W and
can supply a hit anywhere in the rest of the word.
If all of W passes, the endpoint must be good. Every
kept name in Sᵤ then passes by requirement 3 of section 4.
This is why an implementation using a letter private to
t at a later position of W would not do.

All forward changes are first-order substitutions using
only new local names. The old witness therefore gives
a witness of no larger price on the new tests. The
implementations, which can be larger and use globals,
serve only to reconstruct ordinary solutions.

## 6. Decision and returns

Use [the search with templates](forks.md#5-the-template-search)
with the following order of operations. At the initial list
and just after a global step also do the reductions of
section 1 **before** guessing a template. These steps can
use the same concrete witness on sublists, removing only
unanimous projections by substitution. Thus they preserve
the first-use restriction on fresh selectors whenever
both before rows remain. Stop at the stated base cases
and reject the covered obstruction where applicable.

Use the common tree at a cut without separation between
the represented inputs. Otherwise guess a template from
section 5. Check the required promises and coverage by
the finite test of [the common-tree search](forks.md#5-the-template-search).
This need not find the original M or know whether a
selector first appeared under g. For example there are at
most five ordinary unaries, the fixed h,G,V and at most
two binary selectors in the new case. Try all indicated
types, before vectors and tests. In particular the entry
condition from section 2 is enforced at the template.
Accept only after reconstructible ordinary success.

Compare the new templates by equality after canonical
naming. They form a finite set. Keep the previous
subsequence comparison on the common-tree templates.
These two classes together still have an earlier comparable
pair on any infinite path of templates. Prune at such
a comparison. After a template do local reductions and
splits again, followed by one global step on each
remaining nonempty branch before guessing another
template. This is finite branching. The well-quasi-order
and the strict progress of the local reductions prove
termination.

For completeness minimize price at each template,
and again after reductions just before the global
step if necessary. Each child of that step has a
strictly cheaper witness. The restriction on fresh
slots from section 2 applies to those very children.
The substitutions leading to the next templates do
not increase price. Thus minimum prices strictly
decrease along this successful descent. A comparison
would contradict minimality at the earlier template.
This proves that some successful branch is kept.

The [original count](tokens.md) now follows as usual.
For n original requests and a successful printed and
expanded witness of ground-head height H₀ after long
normalization, use `n K^H₀` with K ≥ 1 bounding the
total number of child tests of an original move.
Use zero on failure. The original syntax and moves
are those of the prepared list before the changes of
parameters. Perform pure replacement before measuring
if required. The bound is computable and includes all
the simultaneous local returns. A maximum over the
finite preparations suffices when all required lists
are covered.

## 7. A short example and checks

For a concrete replay suppose t reads `v J₀`, with
J₀ terminal at R, and u reads `v F x J₀` followed by
a good endpoint. Let v be full, and F,x,J₀ three
distinct selectors. The new syntax can keep F,J₀
and put F in place of x. At u take

```text
V z = v (F (x (J₀ z A) A) A) .
```

If v passes, F selects L and x selects R, the old
answer uses the guarded right branch of x. In the
new syntax already the first V gives p. If all pass
then V is identity, the second F passes as well and
the endpoint succeeds. On w all three selectors
choose L. On a they all choose R so V is never needed
there. This example uses the row values at a cut.
It makes no assertion that the cut is forced at a
shortest solution.

From the repository root with Python 3.9.6 run

```sh
python3 -B experiments/closed_children_overnight/j_five/outsider.py
```

The [program](outsider.py) checks 15,405 choices of
ordered unary prefixes, additional letters and non-full
sets on an alphabet of four. It checks 22,698 path cases,
including distinct and coincident terminal selectors,
and 1,156 typed tests by normalization, three-value
evaluation and direct head reduction. These are bounded
controls on the reduction, not a Lean proof or a
general solver.
