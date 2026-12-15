# Deleting calls before a branch

**Draft ordinary theorem for simultaneous returns at J.**
Suppose there are q before and r inside requests. The following
finite condition on the **before** inputs gives a decision
without any test on the inside inputs. Neither side has to
[read a path](guards.md). Several arguments, duplication and
arbitrary re-entry are allowed.

At every successful application, there must be a way to

* reduce the number of before requests in **each** child, or
* continue all the before requests in one child using just
  one projection-or-miss test each, with no further requirements
  from these requests. At each fresh variable all prescribed
  projections must agree, ignoring misses.

Quantify over all subsets of the original before requests
and all independently successful argument values as in section 1.
**This is only sufficient.** Section 3 gives a wider condition.
It can cover even a before call that requires extra returns
on its own child.

Under the condition, there is a search using at most **r
retained higher calls** on the common path before the first
decrease of q. The count is at entry to this part of the search.
Some operations stand for terms. Section 5 gives a computable
bound for the original [single-source derivations](tokens.md)
by reconstruction. Section 6 exhibits inputs where r actual
calls are necessary on the common path in the original syntax.

The method uses [erasing by source](tokens.md#1-marking-a-source),
the [safe-function argument for unary slots](unary.md#2-a-common-replacement)
and [replacing off-path branches](one.md#3-replace-old-locals-by-unary-tests).
It matters *when* the branch replacements are made. A source
can move during that change. The numerical bound counts
sources **after** changing the calls.

## 1. Scope and the finite application tests

Use [the two levels](rows.md#1-terms-and-levels). Terms are
simply typed over one atom o of order one. The order of an
arrow is the maximum of one plus the domain order and the
range order. Use αβη equality, long forms with fresh binders
and capture-free substitution. The target is `J = λg.g I` of
order four, where I is unary identity. Unknowns have order
at most five.

At a ground cut the globals have order at most four and the
locals have types `oᵏ → o`, including ground. There is a spare b.
Each before request has globals over b,g, locals assigned
projections or constant b, and wants `g I`. Each inside request
has globals over b,p, using erasure of g there, and wants p.
Its locals can be projections or constants b,p. The solution
cannot mention g,p directly. Call the fixed global tuple of
an inside request its input. Many rows with that input can
use different locals. Count distinct requests here, including
their local entries. Duplicate rows may be identified.

Fix any nonempty subset Q of the before requests and any
higher global y. Its arguments have types of order at most
three. For each member a of Q take any tuple of denotable
before argument values on which its supplied y succeeds.
Quantify independently over all these choices. The
[finite value calculation](rows.md#2-computing-the-finite-data)
and the [sparse moves](sparse.md#2-the-finite-menu) apply.
A sparse move may have inside tests, and at most one before
test in total. A test on a child checks its body on a tuple
for the new variables. Before tests prescribe projections
or constant b, called misses.

Require one of the following alternatives at these data.

1. **Decrease.** There are sufficient moves, met by the
   chosen arguments, with strictly fewer than |Q| before
   continuations in each child. This includes a stop.
2. **Common continuation.** There is one argument i, and
   for each a a tuple δₐ of projections and misses for that
   argument. Its chosen value passes this test before. This
   **one** test by itself suffices for y on a, regardless of
   the other arguments. In every slot j all non-misses
   among the δₐ select the same position.

Here and below q = |Q| on the current part of a branch.
Order at most two uses the ordinary head rule. A successful
such head either decreases q or all before requests have
the same projection. Old local heads need no agreement
condition. A disagreement there already decreases q.

## 2. One argument instead of all the arguments

At the start of a part with q before requests and r inside
requests, solve the inside sublist alone by the
[inside decision](cuts.md#2-a-finite-obstruction). Reject
if impossible. Introduce a new ground variable h, b before
and p on each of the r inside requests. Any original solution
still works. In the converse substitute the common inside answer
for h. Its value before is at least b. Do this **once** for this
part. A new request inside from a before row would see h missed.
It must not be included among the r hits without a new argument.

Suppose alternative 2 holds. Write C for the type of child i.
For each fresh variable fⱼ choose the common position eⱼ
if one is specified. Make a value πⱼ equal to that projection
or, if there is none, a miss. Ground variables thus get misses.
Form a one-argument operation F, of type `C → o`, over the
original globals, b and h. With argument c, call y with
every other argument constantly h. At i use

```text
λf₁ ... fₖ. c f₁′ ... fₖ′.
```

When eⱼ is specified, `fⱼ′` calls fⱼ with the given input in
position eⱼ and h everywhere else, ignoring the other inputs.
When unspecified, it is constantly h at the required arity.

Three facts justify this operation.

**Before.** If c passes δₐ, so does the modified argument,
because at δₐ all the modified slots have exactly the original
values with h missed. Hence F c hits.

**Inside.** For h = p, replacing the other arguments by
constant h can only help. Each modified slot dominates the
original. A projection to the designated position is unchanged,
a different projection gives p, and the original constants are
unchanged or improved. Thus F applied to the old argument
preserves all hits, on every inside tuple of denotable
argument values. This is true even if the old argument
contains uses of older locals bound by other calls.

**Erasing the operation.** On one inside input t specialize
F with h=p and its supplied globals. Let `Fₜ⁻` erase **all**
occurrences of p in this operation to b, leaving its formal
argument free. For every denotable inside argument c,

```text
Fₜ⁻ c hits   implies   c π₁ ... πₖ hits.
```

Indeed inside call b safe at ground type, and call a denotable
function safe if it maps all safe denotable inputs to safe
results. Every term over b alone is safe by term induction.
The safe inputs at the types of the fⱼ are precisely projections
and misses. If the erased application hits, its modified
argument at i must be unsafe. All other arguments are constant
misses and y itself is now safe. Thus there is a tuple of
projections and misses at which that modified argument hits.
For each of these fⱼ the changed slot with h=b is either
a miss or the projection πⱼ. Monotonicity in c's inputs
proves the implication.

The erasure concerns **the operation**, never the argument c.
In particular c may carry p or be called within another
callback. A proof just for arguments without p would not
justify deleting nested calls.

## 3. The more general finite test

Instead of alternative 2 allow the following certificate.
Use any supplied finite library of terms F for a child i.
Their only free variables may be the original globals, b
and the new h. They may apply c many times. For deletion
supply a tuple π of projections and misses at the fresh
slots. The tuples δₐ are as before and the chosen child
values pass them. Require δₐ ≤ π coordinatewise for every a.
Check all three conditions below.

1. At each before input a, with h=b, **every** denotable
   before c passing δₐ gives a hit at F c.
2. At each possible inside input t for this part, with h=p,
   on **all** denotable tuples of inside arguments on which y
   hits, F applied to argument i hits.
3. At each such t and for **all** denotable inside c,
   `Fₜ⁻ c` hitting implies `c π₁ ... πₖ` hits.

These are direct finite tests by the same denotable tables.
Compute the erasures on actual term representatives.
No enumeration of all definable order-five operations is
assumed. Section 2 supplies an automatic library entry for
alternative 2. Section 6 gives a certificate when the literal
alternative 2 fails. Failure of a finite library gives no
negative verdict. In the search keep only operators passing
these checks, in the matching context.

One may also use programs for π over the globals, b and h.
Use their actual values on t in test 3, with h=p. On each a
with h=b require only projections and misses, dominating δₐ
there. Different before inputs can then have different π
values. Add these finitely many low-order operations as
columns to the local context at entry, keeping their particular
values on every row. In later calls inherit those columns as
ordinary locals, including their shifts on a change of level.
They have simultaneous implementations by the indicated terms.
This option does not give F access to other old locals.

Use the finite menu of inside inputs including the erased
before tuples for subsequent parts. At the initial part
it suffices to check only the actual initial inside inputs,
since no new inside row from Q is used until a decrease.
In particular for a single before request followed by
no further before requests this is the only such check.


## 4. Why r calls suffice

Take a solution. Follow the before requests as long as
they remain together. Proceed as follows in the written
syntax, recording the prescribed projections and misses.

* At a first-order head continuing all of Q in one child,
  keep the other child terms and continue into that child.
  The old local context has no new binders at this step.
* At a higher head use a decrease when chosen. Otherwise
  take a common continuation with the operation F of
  sections 2 or 3. Put F on the **same** argument i, discarding
  the others. Record δₐ for the before rows and continue in
  the body of argument i.
* Stop the construction at the first decrease. Use the
  original head there with its original arguments.

At each step the original child succeeds on the indicated
before continuations. Thus the construction is possible down
the original finite tree and must end in a decrease. During
this proof treat each written F as a separate formal operation.
The tree being followed contains its one argument, without
expanding F.

Induction back up the path gives success on Q, using test 1.
On each inside input the new term gives at least the old
answer **on every assignment of the older locals**. At the
decrease the expression is the same. At a first-order head
use monotonicity. At F use the induction on all assignments of
the newly bound variables, then test 2 and monotonicity. This
also explains why test 2 covered more than the initial inside
entries. There may have been many calls of the argument
from the old y or from F.

Now on each of the **r original inside rows** separately,
supply the globals, h and the locals. At each F occurrence
use its representative specialized to that row, leaving the
argument separate. Give every p in that representative its
site's name, a fresh ground variable. Leave all other pins p.
Normalize. Since identifying all these names with p gives p,
the normal form must be either p or **one** such name. This
uses that the tags are ground and substitution by p preserves
a long ground normal form. In the latter case mark that site.
Take the union of marks over the r rows. There are at most r.

On a fixed inside row erase p in every unmarked F
simultaneously. By substitution in this tagged conversion
the row still succeeds. Now remove each unmarked F by replacing
`F c` with `c π₁ ... πₖ`. By test 3 this preserves success even
under older binders. More explicitly, compare the erased tree
on the left to the contracted tree on the right. At an erased
operation first use test 3 on the left argument, then induction
on the argument body at the π inputs. At a retained operation
apply monotonicity with the compared arguments. This gives
the inequality at every ground expression on arbitrary
denotable older assignments. An older operation may supply a
function containing another use of its own callback. The
pointwise comparison covers that case.

Before, go back up the chosen path with its original entries.
At a deletion the new π on a dominates δₐ. The child already
hits at δₐ by the induction, so it also hits on π. At a
retained F use test 1. Thus deleting these same sites
preserves **all** before requests. Moreover the same decrease
can still be used at the end. A projection required before
is unchanged. Any old miss changed to a projection is an
improvement, also on the erased inside tests of the decrease.
One can leave a fixed π as a local column instead of reducing
its application. This preserves the syntax of the final head.

This proves the bound on the number of F occurrences. The
unexpanded first-order heads need no count because they do
not add any rows or locals. The argument never erases p from
an old local just because its application occurred in a side
argument. Such a local could carry a return from much earlier.
The restriction that F uses no older locals is important.

## 5. An algorithm and the two bounds

At a part with q before rows, r inside rows and q positive,
make the h check and introduction in section 2, with any
fixed π columns from section 3. Keep the following rules.

1. A first-order head may send all before requests into one
   child. Use the ordinary tests. Side children have no
   before request. Decide each such list directly.
2. Use one of the allowed F operations, decreasing a budget
   initially r. Send just δₐ on each before row. For each
   inside row compute sufficient inside tests on the child
   using the ordinary finite tables, keeping its original
   globals and older assignments. Use this row's value of F
   at h=p. The ordinary rule can take all the tests passed
   by the actual argument. No row just born from a before
   request is being treated as having h=p.
3. Take an ordinary decrease at a global or local head,
   using sufficient sparse moves with fewer before requests
   in **every** child. Inside use ordinary sufficient moves.
   On each child with some before rows start a new part.
   Without before rows use the inside decision. The old h
   remains available with exactly its inherited entries.

All menus in this description are effective. Let K ≥ 1
bound the number of child tests on one child per row for
the ordinary and added operations over the finite menus.
With m initial requests and q₀ initially before, put

```text
L₀ = m
Lᵢ₊₁ = Lᵢ K^(Lᵢ+1)         for 0 ≤ i < q₀.
```

A part starting with at most Lᵢ requests spends at most Lᵢ
units on F and makes one decrease. First-order continuations
do not increase the row count. Thus no child in this part
or list at the next entry exceeds Lᵢ₊₁. Along a branch the
number of decreases is at most q₀. Hence `L_{q₀}` bounds
the total simultaneous rows in this **augmented** search.

Use least closure of the resulting finite table. Keep entry
states separate from the states with an active budget, so h
cannot be reset for free. Keep q and the surviving before
indices, the finite inside inputs, the remaining budget and
the assignment columns. The arities come from the initial
types, the finite library and ground. For an arity k,
identify equal columns, at most `(k+2)^(L_{q₀})`. Equivalent
columns can use the same variable. The current h can be
remembered separately for printing F. With the optional π
programs remember their implementations at entry as well.
At an entry to the next part they are just inherited variables.
A finite derivation prints a term by the indicated rules,
expanding F with capture avoided, then the π programs and h
with their correct scopes. These substitutions and the
domination checks give soundness.

For completeness use section 4 on a successful list. The
contracted term admits the chosen before tests along the
path, the ordinary inside tests at the listed operations,
and the specified decrease. Off the path all remaining lists
are inside-only. At the decrease apply induction on q to
each successful child list. Thus a finite derivation exists.
No estimate on the length of an expanded operator is used
to justify a decrease. The traversal of first-order heads
is finite on the exhibited term, and least closure also
terminates on failure.

For an original list in [the single-source format](tokens.md)
run this decision on its starting requests. Use zero if
negative. If positive, expand and normalize the printed long
answer. Let D be its ground head depth and K₀ ≥ 1 the
per-row per-child bound of the original single-source menus.
Then `m K₀^D` is a computable sufficient bound on simultaneous
rows, in particular local returns, in some original proof.
Apply the original tagging and move completeness argument
to the reconstructed term. This bound accounts for calls
hidden in F, in the π programs and in the inside answers.
It is not asserted that the original rules admit `L_{q₀}`.

As usual for a closed pure answer check pure ground
inhabitation in the leading context and replace the spare
in a final witness by such an inhabitant before computing D.
For unrestricted substitutions the [closing convention](rows.md#1-terms-and-levels)
allows additional names and atoms. For nested occurrences
use the [finite disjunction](rows.md#3-removing-nesting-from-the-input)
first. The decision on a prepared list gives a negative
answer about the original instance only after exclusion of
every alternative.

## 6. Examples and limits

Use the curried types

```text
P = o → o → o        S = o → o         order 2
C = P → S → o                         order 3
Y = C → o                             order 4
```

Write L,R for the projections of P, `K z = λu.z`, `Z = K b`.
An unknown with parameters of type Y and ground result has
order five. These lists can be given as actual simultaneous
applications, using the [J product](../../../research/fixed_target/child.md)
with the same substitution in each factor.

### Both sets of inputs can fail the path test

Use two parameters a,m of type Y. Before use

```text
a c = c L I
m c = g (λx.c L (K (c R (K x)))).
```

The first has a direct common continuation. At m, if the
application succeeds the surviving g is the fixed outer g.
Thus a decrease with no before continuation is available
by [tagging](sparse.md#2-the-finite-menu). For the mandatory
before test on m a callback can use both branches. In fact
`c f v = f (red (v b)) (blue (v b))` reads red then blue
when looking through g. Inside both a,m can have arbitrary
supplies. For instance `λc.c L (λz.c R (K z))` also reads
both these tags. There is no bound on the number of such
inside inputs. The common-continuation proof works even
if m introduces many simultaneous tests under g.

A typical unsafe deletion would replace a by a call at L,I
without changing the callback beforehand. At the inside
supply `a c = c R I`, take `c f v = f b p`. Simply taking
the left child loses the pin. Using section 2 makes the
right child h. When that h supplies the hit, the call is
marked and is *not* deleted. The fact that a site had no
pin in its original supplied operation did not justify
deleting it.

### An example requiring the wider certificate

Take a parameter y of type Y with the before value B and
inside value T

```text
B c = c L (λz.c R (K z))
T c = c L (λz.c (K (K p)) (K z)).
```

Assume just one before request for this example. Use the
displayed T on the initial inside requests. Other parameters
can take different inside values. This example concerns the
test on y. The other parameters must also meet the criterion.
The before supply is the re-entry in [the sparse example](sparse.md#5-a-worked-example-requiring-both-levels).
There, `c f v = f (g v) (v b)` succeeds. Its only hit on a
tuple of projections and misses is at L,I. Yet
`c′ f v = f (g v) (g I)` passes that same test and fails B.
B is dark, so a before continuation is necessary. This
excludes both a decrease and the direct alternative 2 there.

For a successful B c, at least one of `c L I` and `c R Z`
must hit before. Indeed `λz.c R (K z)` is a projection or
constant, at the unary type. If it is a constant hit then
setting z to b gives `c R Z`. Otherwise it is below or equal
to I. Use the corresponding F from this table with δ = π.

| Required test | F c |
|---|---|
| L,I | `y (λf v.f (c L v) (v h))` |
| R,Z | `y (λf v.f (v h) (c R Z))` |

At B these expressions reduce to the stated tests. At T
the inner call gets a binary constant p, so the expressions
give `c L (K p)` and p respectively. Both dominate T c.
Erasing the operation alone gives `c L Z` and b. These
are bounded by the respective deletion tests. This proves
all three conditions of section 3. In particular test 3
allowed the argument c itself to contain a pin.

### r actual calls can be necessary

For r ≥ 1 use parameters a₁,...,aᵣ of type Y and one
ground parameter z. Before supply `λc.c L I` at every a
and `g I` at z. On inside input i supply the same at each
a except `aᵢ c = p`, and b at z. Nest all r calls with
their callbacks ignoring both inputs and continuing to the
next call, ending in z. This closed pure solution passes.

In any long solution follow the before computation in the
original syntax. Each a enters its callback with L,I, so
the path through the bound slots is fixed. Only z can
supply the required g. For each i the inside computation
follows that very path until an aᵢ or z. The latter gives b,
so aᵢ must occur before z. These r different calls are
therefore necessary even for unrestricted solutions. This
is an exact count of original higher heads on that path,
not a lower bound for all possible added operators.

## 7. Checks and the remaining case

With Python 3.9.6 from the root run

```sh
python3 -B experiments/closed_children_overnight/j_five/spine.py
```

The [program](spine.py) uses the earlier [tables](rows.py)
of 45 before and 24 inside denotable values at C. For the
wider certificate it makes 255 typed comparisons. Of the
20 before hits, 15 pass just L,I, one passes just R,Z and
four pass both. There are two further controls for failure
of the direct rule.

On 140 small paths with 490 higher calls before the final
head, it assigns distinct ground names to the possible sources.
It reads back 1,236 tagged results by long normalization.
Among the successful initial inside rows used, 13 change
the source in the preparation. The union retains 209 calls
and 130 paths get strictly shorter. There are 1,401 typed
comparisons of the original, prepared and contracted terms,
plus ten product checks. The required-call family has 41
typed controls and five products. Individual typed success
tests use both long normalization and the separate finite
evaluator. These checks cover finite examples of the proof,
not the full decision algorithm. No independent review or
Lean verification is claimed.

The remaining problem includes applications where a
continuing before row needs additional inside checks on
the same callback, and the extra obligations resist
section 3. An operation that also needs an arbitrary **older**
local to pass a side test is especially problematic. Erasing
its own pins need not make that operation safe. The older
variable can still supply a pin, including one bound during
a previous call. The estimate of r retained calls cannot be
assumed for those operations.
