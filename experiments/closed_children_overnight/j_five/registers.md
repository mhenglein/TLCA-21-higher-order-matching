# Replacing a branching variable by a newer one

**Draft lemma on the number of available variables.** At
`J = λg.g (λx.x)` there is a finite condition G under which
an answer, if one exists, can be written with only a bounded
number of branching locals available at each recursive call.
Between decreases in the number of before requests, **one
current variable per pattern of conflicting choices suffices**.
The number of changes of that variable is unrestricted. The
bound is on the variables passed to a recursive body. It
does not bound simultaneous returns.

The lemma uses [two levels](rows.md), [sparse moves](sparse.md),
[inside synthesis](cuts.md#2-a-finite-obstruction) and the table
of [two projections](merge.md#1-the-two-path-comparisons).
We put the **newer** projection on the outside of that table.
This changes where a miss is dangerous. In the
[example](#4-a-miss-at-the-older-variable) the older variable
misses on an actual required inside test. See the end for
a limit on the use of [bounded promotions](promote.md).
This is ordinary mathematics and [bounded checks](registers.py)
for review.

## 1. Setting and condition G

Use one atom o of order one. Arrow order is the maximum of
one plus domain order and range order. Use αβη equality,
long forms and simultaneous substitution avoiding capture.
Write `S = o → o`, `g : S → o` and `I = λx:o.x`. J has
order four. A [prepared list](rows.md#3-removing-nesting-from-the-input)
asks for one ground body over its formal parameters of orders
through four, called globals, and the spare b. At each before
request the body must give g I, at each inside request p. It
has no direct access to g or p. Use the [closing and pure
conventions](uniform.md#1-scope-and-the-spare), including
inhabitation in the pure case. The lemma works with initial
inside requests or after moving them before with p replaced
by g I. Test G on the list actually used.

Write q for the number of before requests. The inside pool
T consists of the initial inside tuples and all erasures of
before tuples, with g set to `λh.b`. A local of type
`oˢ → o` has arity s, possibly zero. Call it branching if
s ≥ 2. Before a continuing request gives a local either
a miss D (always b) or a projection Πⱼ. Inside it can
also give a hit H (always p). In particular D is least
at both levels and H is greatest inside.

Use the [quantifiers of the storage test](cache.md#1-the-finite-test).
For clarity, at each higher global y, for each nonempty
set Q of surviving before requests and **each** independent
choice of successful tuples of denotable argument values
there, require the following choices.

1. Take sufficient sparse before moves met by the tuples.
   If every child gets strictly fewer than |Q| before
   requests, there is no further condition at this choice.
2. Otherwise all Q enter a common child i. For each t in T
   and every successful inside tuple at y choose a sufficient
   inside move met by it. In child i collect all its required
   inside tests and all the shifted tests from step 1.
   In **each** collected test, require a nonmiss at every
   new branching slot of i.

These are finite quantifiers on [effective tables](rows.md#2-computing-the-finite-data).
We can weaken the last requirement to the particular slots
chosen as representatives to replace older variables below.
The simple version tests every branching slot. There is no
nonmiss requirement on quiet before entries, on new unary
slots, on old variables or on the other children. Keep all
the older inside entries on descent. In particular an older
hit need not turn into a miss at a later call. A shift from
before keeps the entire quiet assignment.

## 2. One replacement

At one such child let A be a common ground answer for its
inside tests, including all the old assignments. We construct
it separately before making any replacements. It may use
old and new raw variables and globals. If there are no
such tests use b. Suppose x and f are branching variables
of the same arity s with identical quiet entries on Q.
We want to retain f and remove x. Use

```text
vⱼ = λz. x A ... A z A ... A           (z in place j)
x* = λz₁ ... zₛ. f (v₁ z₁) ... (vₛ zₛ) .
```

The body can now use f and the unary names vⱼ. On a
before projection j, vⱼ transmits its input. We can promise
I there and D for all unused v's. At a before miss promise
D for all v's. The expression x* then has the old value
also on shifting. Inside give each vⱼ its actual entry
with A hitting. On these entries x* realizes

```text
f = H                           H
f = Πⱼ, x = H                   H
f = Πⱼ, x = Πₖ, j ≠ k           H
f = Πⱼ, x = Πⱼ                  Πⱼ
f = Πⱼ, x = D                   D
f = D                           D .
```

Consequently if f never misses on the required inside
tests, x* dominates x on all required assignments. It
makes no difference how x was bound or whether the older
assignment and the newer assignment came from the same
global. At `f = D` and `x = H` the comparison fails.
At `x = D` there is **no** condition on f inside.
This asymmetry is the reason for the direction of the
replacement.

A new slot with a unique before projection j (possibly
mixed with misses) needs only `λz.f A ... z ... A`,
applied to the j-th argument. The same comparison
shows this works. With no before projection one can
use A as a constant, made available as `λz.A` and
applied to b. Ground slots can use this last rule
or their own constant unary functions. For an original
unary just pass it unchanged.

## 3. The count and what it counts

Let m bound the number of branching slots in a single
callback block. Let B be the finite set of branching
arities in the input. At a recursive boundary it suffices
to allow

```text
q m + (q+1) ∑_{s in B} (s+1)^q
```

branching locals alongside arbitrarily many unary names.
During the implementation of one step also allow that
step's raw block. This is a bound on the free local
variables of each continuation **before substituting
the unary arguments**. An older branching variable may
occur in the expression supplied at such an argument.

To prove this, begin with any successful body. On a
path, begin a new interval each time |Q| strictly
decreases. At such a decrease keep the whole new
block, using at most m new branching variables. Do
not replace variables saved in earlier intervals.
Within the current interval classify each new branching
slot by

```text
(s, its tuple in {D,Π₁,…,Πₛ} on Q).
```

When at least two projections occur, keep one variable
of this pattern. On the next occurrence in a new block
choose one such fresh f, replacing the previous variable
by section 2. Other copies of the pattern in that same
block may be replaced in exactly the same way using
this f. Use the unary rule for a slot without two
projections. There are at most q decreases on a path,
and at most the indicated sum of patterns per interval.
This proves the count, including paths where a first-order
head itself causes the decrease. A child with no before
requests can be finished immediately by inside synthesis.

Here are details of the induction.

* A first-order head just sends its projected rows to
  the respective children. It has no new block. At a
  higher head choose the moves of G on the **actual**
  successful values in the current problem. For a child
  all its required inside rows have a common answer,
  namely its present body. By [inside synthesis](cuts.md#2-a-finite-obstruction)
  take A on those rows using only the existing globals
  and raw slots, including the current unary names.
  This works before making **any** of the replacements.
  Use the same argument to finish every child with no
  surviving before request.
* As in the [finite shape bound](colours.md#3-a-finite-list-of-operations-for-the-syntax),
  a path of A needs at most `|T| ∏ₓ (arity(x)+2)` nodes
  other than words in older unaries and a final b.
  Here x runs over all current nonunary locals and the
  new raw block. Use the fixed finite query list.
  Ignoring the old unaries, each other useful head
  either ends that path or strictly decreases the
  number of different remaining tuples. Thus only a
  bounded implementation with places for words is
  needed, even if the number of inside rows is large.
* Substitute the selected first-order expressions into
  the continuing body, leaving their unary names as free
  parameters with the entries just specified. At each row
  the substitution preserves success by the [positive
  order](rows.md#1-terms-and-levels). This covers multiple
  uses, erased arguments and uses under lambdas. The
  new body is in the smaller context. In particular x
  has **no** free occurrence in it. The use of x in a
  defining argument for vⱼ stays outside. Rename bound
  variables on every insertion.
* Normalize these local replacements before descending.
  In the recursive body they only project, drop or wrap
  existing ground arguments in first-order syntax.
  They introduce no higher application. For a formal
  induction first count the maximum number of higher
  global heads on a path in the current long body,
  then its size. A higher step decreases the first
  number even after the replacements. A first-order
  step with no new block decreases the second when the
  first is unchanged. The separately constructed A and
  the vⱼ definitions do not enter this induction.
* On reconstruction supply the actual unary arguments.
  They meet the promised entries. The child answers
  therefore meet the chosen moves, so the parent hits.
  The argument never guesses independent implementations
  for two uses of one bound variable.

This proof does not use a bound on the height of the
starting solution. Its induction on that height proves
existence of the displayed representation only.

## 4. A miss at the older variable

Take `P = o → o → o`, `C = P → S → o`, `Y = C → o` and
`E = P → P → S → S → o`. Their orders are 2, 3, 4, 3.
Use the following body with parameters y,z of type Y,
e of type E and b of type o, giving a term of order five.

```text
y (λF H. z (λk u. y (λf h. k (f (u b) b) (e F f H h))))
```

Here H denotes a unary variable. Write L,R for the
binary projections, Z for `λx.b` and `K t = λx.t`
with x fresh. Use the following three before requests.

```text
          y c                 z d                  e F f H h
0   c (K(K(c L I))) I    d L (K(d R Z))      g (λx.H (h x))
1   c L I                d R Z               g (λx.F (f (H (h x)) b) b)
2   c R I                d R Z               g (λx.F b (f b (H (h x))))
```

All three give g I. On row 0 the outer y callback gives
`g H`, and on the continuing test with H = I the inner y
callback on k = R gives `g h`. At either such use
`(D,I)` suffices. In fact the only minimal sparse choice
on this callback value has this quiet test and no
shifted tests. A demand for a projection instead would
accept `λf h.g (λx.h (f x b))` or its reflection, which
the supplied y rejects. Rows 1 and 2 use (L,I) and
(R,I) respectively at both y's. Thus F and f have the
same conflicting pattern (D,L,R).

At z on row 0 take the quiet call (R,Z) and the
shifted call (L,K p). The latter asks for p with
F a miss, H = I and u = K p. At the inner y on that
inside request, (L,I) suffices. The body there uses
`f (u b) b`, which gives p. On all inside demands of
this final child A may be `u b`. Putting f on the
outside of the implementation for F works. Putting
F on the outside of the implementation for f gives
b at the indicated test, even with that A.

This is a loss of **a particular sufficient test**.
All three complete applications still succeed even
with the reversed replacement. On row 0 the actual
outer y can call its argument on (L,I) again. That
call was absent from the quiet promise for F. The
example does not exclude a different proof of
sufficiency, an alternative implementation or a
smaller witness.

## 5. Checks and scope

Run `python3 -B registers.py`. On the [joint catalogue](catalogue.md)
of 285 productive dark supplies at Y, the inside test
can restrict every successful callback's positive
table to entries with f nonmissing. Check that this
restriction still suffices. In the before table use
the [minimal moves](catalogue.py) per quiet choice,
requiring f nonmissing on their shifts. For a single
supply used both before and on its erasure, 106 tables
pass both checks. Of these, 30 can also insist on a
nonmiss on the quiet test, 68 fail the [path criterion](ray.md)
and 12 fail the [anchor criterion](anchor.md). These
are counts of tables, with overlaps. For lists of
these supplies the choices are independent at each
request and inside input. The program checks all the
displayed y and z choices, the selected test and the
nine complete applications. It tests the replacement
on all entries and ground arguments at arities 2–4.

[Keeping higher-arity slots through recursive calls](promote.md)
uses a bound on **how often** fresh branching slots
are introduced along a path. The present lemma bounds
how many remain available at one call. Each replacement
can still use the previous variable in several new
unary arguments. Repeated replacements could therefore
require an unbounded sequence of the calculations at
a promotion. A bound on the number of pieces in their
word calculations, or another stopping argument, still
needs proof.
