# Several callbacks and different before inputs at J

**Ordinary decision argument for independent review.** At
`J = λg.g (λx.x)` take repeated unknowns of order at most
five. Let each direct parameter of order four take any
number of arguments. In **each** argument allow

* any number of ground slots and
* at most one functional slot, taking any positive number
  of ground inputs.

All counts, arities and orders of slots can differ. Arguments
of order at most two are allowed alongside these callbacks.
There is no restriction on the terms supplied, the number
of input tuples, their erasures or the branching of the
before requests. In this class there is a computable
sufficient bound on simultaneous local returns.

More precisely, for a solvable prepared list with q before
requests it suffices to keep at most **max(0,2q−1) written
order-four applications in the whole body**, in a language
with a finite set of additional operations on ground inputs.
They have explicit implementations. Section 6 gives the
bound after expanding them. No bound on occurrences of the
unknown in the input is assumed.

For example the following parameter of order four is allowed.
Here o is the base type, `S = o → o` and `B = o → o → o`.

```text
(B → o → o) → (o → S → o → o) → B → o
```

The preparation and the proof use [two levels of tests](rows.md).
Use one atom o of order one, arrows of order
`max(1+domain order,range order)`, αβη equality, long forms
and simultaneous substitution avoiding capture. The result
applies to the [finite disjunction for nested inputs](rows.md#3-removing-nesting-from-the-input)
and to simultaneous tests for one unknown. It allows arbitrary
well-typed solutions by the spare convention, and separately
closed pure ones by the pure inhabitation test. Use a spare
b during the search. In the closed pure case first check each
unknown type has a pure inhabitant, and in the final body fill
b by a pure ground term in its leading context. See
[the single-site argument](segments.md#2-mark-one-syntactic-site-per-request).

### Relation to existing results

The project's [one-operation theorem](../../../research/stretch-operations.md)
already gives a Lean decision for several callbacks of one
such functional slot, of common type with no other slots,
at arbitrary targets. The present proof is specific to J.
It allows extra ground slots in these callbacks. It builds on
[the callback scan](../../../research/callbacks.md),
[the sparse before move](sparse.md), the
[lower-order replacement test and cost proof](replacement.md)
and [unary probes](probes.md). In particular the earlier test
asked for a replacement on **all** before arguments.
Here we replace a call only where all surviving before paths
lead to one chosen child. The replacement can depend on that
choice. It has to work on **all** inside arguments, including
ones seen only through re-entry.

Section 2 gives a uniform construction for the inside level
with **any** number of functional slots. Section 3 is where
we restrict the chosen argument. Section 7 gives a finite
test allowing still other cases and an explicit limit. These
are ordinary arguments, not Lean theorems or a decision for
all order-five inputs.

## 1. The two comparisons

Write `I = λx.x` and `K a` for a constant function with
result a, of the arity in use. Before, expressions are over
b,g and a ground hit is `g I`. Inside they are over b,p
and a ground hit is p. The shift of a before term to inside
sets g to `λv.b`. Call terms over b alone dark. A witness
uses its formal parameters and b. It has no direct access
to g or p.

Use the [positive order](rows.md#1-terms-and-levels).
A ground hit has to be preserved. At arrows test on
denotable arguments at the current and any later level.
In particular a before comparison must include the shift.
All terms preserve the order under application and substitution.
At first order an inside operation is a projection or a
constant p or b. Before, with the shift included, it is
equivalent to a projection, constant `g I` or constant b.
Indeed on fresh ground names its head is a name, b or g.
A g head must return its own fresh binder under g to hit.
Ordinary before assignments to the ground names cannot
supply that binder, and a g head always misses inside.

Take an order-four parameter y with formal arguments

```text
cᵢ : Cᵢ = Bᵢ₁ → ... → Bᵢₘ → o,        Bᵢⱼ = oʳ → o, r ≥ 0.
```

Empty blocks are permitted. The cᵢ denote actual argument
terms when evaluating a call. We use the same letters for
placeholders in the replacement. A **gate** for y is a term
using just y,b and finitely many ground holes, abstracted
over the holes. Treat it as a first-order operation, and
compute its values on each input from its implementation.
We will use a fixed finite set of such terms. The search
may keep them as separate leading symbols. On expansion
each is applied to the arguments of the occurrence in the
witness. The implementation has no free local from that
occurrence. Use fresh binders when substituting.

## 2. A scan that preserves all inside hits

For every list of types Cᵢ construct a term A on the cᵢ,
using just gates for y and operations of order at most
three. For every inside y and every inside tuple c,

```text
y c₁ ... cₘ hits    implies    A(c₁,...,cₘ) hits.        (1)
```

No bound on functional slots is needed here. In particular
y need not be dark for (1).

**Decision trees.** Normalize an inside argument cᵢ with
its slots free. Its body is a first-order tree on those
slots ending at b,p or a ground slot. On any path after a
functional slot f was visited and child j taken, replace
all further applications of f on that path by projection
j. This is correct on every inside tuple. A constant at
the first visit ignores the rest, and a projection will
always choose j. Thus we can use a tree with each functional
slot visited at most once per path. This normalization is
only a proof about values. The constructed A has to work
on the original cᵢ, without reading its syntax.

**Partial trees.** Use one partial tree per argument,
starting with a hole at the root of each. Expand a hole
by any slot not yet visited on its path, giving each
new child a separate hole. A ground slot adds no holes.
Keep all holes distinct in the whole forest T. Each
tree has bounded depth and degree, so there are only
finitely many such forests up to numbering holes.
The gate Q_T takes one ground input per hole. Apply y
to the callbacks written by T with those inputs at the
holes. Thus Q_T itself contains none of the cᵢ.

**Program.** At a hole h of the ith tree use the test
`E_h = cᵢ V₁ ... Vₘ` with the following choices.

* For a slot visited on the path to h use the projection
  specified by that path.
* For any other slot f of arity r use the constant
  function of r arguments returning `Scan(T[h ← f])`,
  or that ground expression itself at r=0.

Put `Scan(T) = Q_T((E_h)_h)`. At no holes left this is
just the nullary gate. Every recursion fills at least
one node of a finite forest. A terminal b or p in an
actual callback is read by the test itself. It requires
no extra kind of gate. Take A to be Scan at the initial
forest.

**Proof of (1).** Suppose the reduced actual trees agree
with T at every filled node. Complete their remaining
holes by their actual subtrees. If y succeeds on these
trees then Q_T with p in all holes succeeds, by inside
monotonicity. With its ground inputs free Q_T is b,p
or one of those inputs. Thus it is p or selects a hole
h. In the latter case the actual subtree there cannot
be b. Replacing all other holes by p would give b
despite increasing the arguments. If the subtree is p,
E_h reaches p. Otherwise its head is an unvisited slot
f, and E_h reaches the recursive scan on an enlarged
forest still agreeing with the actual trees. Induction
on the remaining possible nodes gives the hit. Using
the reduced actual trees in this calculation is valid
even when their values are applied to arguments built
by the scan. This proves (1).

A consequence used below is transmission of a ground
projection on dark data. If all inputs are dark except
for ground holes, and the original outputs a particular
hole, set it to p and all the others to b. By (1) the
scan hits. With the holes free the scan can only be b
or one of them. Hence it outputs that same hole.

**Why (1) alone is insufficient before.** For `y c = c I`
and `c = λv.g v` the application gives `g I`. The scan
at the initial hole uses c on a constant function. This
can never transmit the fresh binder beneath g. We will
use the scan to compute an operation on the slot's
inputs instead.

## 3. One child can carry the before source

Fix an argument j. Keep the other arguments of the scan
implicit, writing A(c) for the scan with c in position j.
Write Y(c) for the original application with the same
convention. We want a replacement R(c) satisfying both
of the following.

1. Inside, preserve all hits for arbitrary y and arguments.
2. Before, preserve all hits for **dark y and dark other
   arguments**, with any before c. The same j serves all
   the before tests in this comparison.

If Cⱼ has ground slots alone, A(c) itself works. Indeed
c is equivalent before to a projection or a constant
b or `g I`. In this representative replace `g I` by p.
All remaining data are dark. Normalizing the resulting
application gives b or p. Substitution of `g I` for p
shows it must give p whenever the original hit. Use (1)
and substitute back. This includes a ground c.

Now suppose Cⱼ has one functional slot f of arity r>0
and m ground slots w. Write it in this order for ease
of notation. Use the following expressions, in which
the variables abstracted on each line are fresh.

```text
T(z)       = A(λf w₁ ... wₘ.z)
P(x₁,...,xᵣ) = A(λf w₁ ... wₘ.f x₁ ... xᵣ)
a          = A(c)
R(c)       = T(c P a ... a) .                            (2)
```

There are m copies of a. The only high operation y in
these formulas is through its ground gates. In particular
P does not contain the actual c.

**Inside.** Suppose Y(c) hits, so a gives p. Leave c free
in Y and normalize. The open head is either p or c, since b
would preclude success. If it is p then T always hits by
(1). If it is c then T(p) hits by (1). It suffices in the
second case to show `c P p ... p` hits.

Normalize the actual c with its slots free. A b head is
impossible in this case. A p head or a ground slot works
immediately. For an f head, let πᵢ denote projection i and
put

```text
zᵢ = c πᵢ p ... p.
```

On arbitrary inside inputs f,w the callback `λf w.f z₁ ... zᵣ`
dominates c. For a constant f the two give this constant.
For a projection πᵢ use monotonicity in w. By (1),
`P(z₁,...,zᵣ)` therefore hits. This equals the inside
value of `c P p ... p`, again by the constant and projection
cases for P. This proves the inside property. In particular
the proof allows the same f to occur any number of times.

**Before, when c has no g at its root.** We show that c
is equivalent in the two-level order to an expression over
b and a single ground value `g I`. This is immediate for b
or a ground slot. For an f head use the expression

```text
λf w.f (c π₁ w) ... (c πᵣ w).
```

It agrees on every denotable tuple at both levels. If f
is constant both calls give its constant, and for a
projection they agree by substitution. Each `c πᵢ` is
first-order in its ground arguments. Replace it by its
representative as in section 1. This proves the assertion.

Now use that representative of c in Y and R. Both expressions
use only b and the ground value `g I`, since y and every
other argument are dark. Replace this whole ground value
by p. As in the case with only ground slots, the original
hit gives an inside hit, the already proved inside property
transfers it to R, and substitution back gives the before
answer. This reasoning would be unsound on arbitrary c
with a g head applied to a function involving f.

**Before, when c has a g head.** Y with c free must start
with c since all other data are dark. Write this open
normal form as

```text
c V W₁ ... Wₘ ,
```

where V and W may contain further copies of the free c.
By the last observation of section 2, T is identity on
this before assignment. With the slots free the actual
c has body `g (λx.U)`. To return x, the path through U
can start at x itself, in which case we are done, or
at f. Neither a closed ground argument nor b nor a
further g head can produce the freshly bound x.

In the f case the supplied `V[c]` must be a projection
πᵢ. Its long body otherwise starts with b or g, neither
of which can yield x on this application. With that
projection, U reduces to x independently of the ground
arguments. To see this, reduce with the w still free.
A surviving w could not have been turned into x by
the actual before supplies, which have no access to x.

It remains to show **P is the same projection**. Shift
inside. The actual c now becomes constantly b, say c₀.
So V[c₀] is still πᵢ inside. Give zᵢ the value p and
the other z entries b. With `c′ = λf w.f z₁ ... zᵣ` we
have c₀ ≤ c′, whence V[c′] dominates πᵢ. Therefore

```text
Y(c′) = V[c′] z₁ ... zᵣ
```

hits inside. By (1) P on these ground inputs hits too.
With the inputs free, P is over b and these names alone.
It must give its ith input. Thus P transmits exactly
what c needs beneath g. This argument compares V on
different whole callbacks. It does not assume V is
independent of c.

These cases establish (2) once for each possible chosen
child. Other arguments can have many functional slots
in this local lemma. The type condition in the introduction
makes the lemma available for **any** choice of child.

## 4. A worked example with re-entry

Use `C = B → o → o` and `D = S → o`. Write L,R′
for the first and second binary projections. Take

```text
y c d = c (λs t.d (K t)) (d I)
c f w = g (λx.f b x)
d v   = v b .
```

Here the supplied binary operation is R′. The application
gives `g I`. On replacing c by `λf w.f u v` it gives v,
so P in (2) is R′ by the transmission result. T is
identity. The ground slot is unused by this c.

For a different effect choose

```text
y c d = c L (d I)
c f w = f w b
d v   = g v .
```

The answer is again `g I`. The surviving g now comes
from d. Choosing d in section 3 is justified. Choosing
c would require a dark d and need not work. In fact
the bare scan on d at the point where its root is
inspected supplies a constant operation and misses.
Section 8 includes a direct wrong-choice test.

The roles of c and d may be different on different
requests in **one** list. The next section explains
why that does not call for simultaneous replacement
with two different formulas at a site.

## 5. Counting sites with a common body

Add the finitely many Q_T as first-order symbols. The
assignments of a symbol on a request are those of its
defining expression with the supplied y, including on
shifting. Use [the cost construction](replacement.md#2-a-bound-even-for-copying-replacements)
in this extended syntax. For each y price it above **all**
its replacements (2), including the ground-only choices.
Only the gates and the placeholders for its arguments
are used in them. Thus the prices are defined without
a cycle.

Here are details of the strict comparison. At o take
natural numbers, at arrows monotone maps ordered pointwise.
Use the default value at `A = A₁ → ... → Aₘ → o`

```text
e_A(x₁,...,xₘ) = 1 + Σ size_Aᵢ(xᵢ)
size_A(v)       = v(e_A₁,...,e_Aₘ).
```

Give all first-order gates, lower-order parameters and
the spare their defaults. To the default of each y add
the pointwise sum of the costs of its finitely many
possible replacements, abstracted over the argument
placeholders. Thus replacing one saturated y at ground
type strictly lowers cost there at every assignment to
the binders. Under abstraction the decrease is weak
pointwise and strict when taking size. At a surrounding
head the default summand transmits strict decrease of
one argument's size and the remaining cost cannot
increase. This applies with bound variables assigned
their defaults on the path to the edited ground site.
The interpretation respects βη, so normalizing the
edited term keeps the saving even when arguments are
copied many times.

Take a minimum-cost successful extended body. On each
before request choose the written global site that
supplies the unique surviving g. A gate itself can be
such a site. To justify this, give each site its own
tag for g in the supplied term and normalize on the
request with the tags free. Forgetting the tags gives
`g I`, so exactly one tag survives. Erase g to `λv.b`
at all other sites of this before calculation. Substitution
in the conversion preserves the result. Leave each
original inside request unchanged.

For each before request follow [the sparse moves](sparse.md)
on this marked evaluation to its chosen site. On the
way there only the child containing that site can supply
a before hit. A dark head needs a before continuation,
since with inside tests alone all g occurrences could
be erased from its arguments. At the site itself all
arguments are dark and the before test stops, requiring
only inside tests of them. Old locals in every before
continuation are projections or misses. First-order
heads use their usual hit or projection rules.

Call a ground node exceptional if it is a chosen site
or has at least two different children containing chosen
sites. There are at most q chosen sites. The tree
connecting them to the root has at most q leaves, hence
at most q−1 branching nodes for q>0. When q=0 there
are no exceptional nodes.

Suppose an order-four site y is not exceptional.

* If some before paths reach it, they all continue to
  **one** child j. On each such before evaluation y
  and **every other argument** are dark, after supplying
  the older projections and misses. The chosen site for
  this particular request is in j alone. Use (2) for j.
* If none reaches it, the scan A from section 2 suffices.

Every inside evaluation needed at the edited node is
preserved by section 2 or 3. This includes the original
inside requests, tests shifted at enclosing calls and
applications on previously bound local hits. No choice
of child was imposed for any of them. To make the
replacement under binders precise, keep the sufficient
moves at ancestors, using [ordinary positive tests
inside](rows.md#4-the-search-for-a-witness). All demands
they send to the changed subtree are met on the old
assignments. Thus each ancestor still passes. There
is no assumption that arbitrary arguments supplied to
an enclosing binder during a normalization are dark.
The dark old assignments are needed only on the sparse
before continuations. This is the reason for using those
moves.

Evaluate new gate occurrences on the indicated marked
value of y, copying the old argument assignments wherever
the replacement uses them. These evaluations are
consistent with the original marked values on the other
sites, before reducing the new redexes. Restore the
original before supplies at every site. By monotonicity
this preserves success, also in the gate definitions.
At this point all trials use the usual supplies on
one actual edited body. We no longer require a unique
mark on it.

The cost would now be strictly smaller. This contradiction
shows that **every order-four site is exceptional** in
the chosen minimum. The total budget in the introduction
follows.

## 6. A computable bound on the original rules

Let N be the total number of prepared requests for this
unknown. Add all the gates from section 2 to the finite
tables, with values computed by normalization. Write

```text
s = max(0,2q−1)
K = max(1, maximum number of demands to a single child
             from one row in an order-four single-source move).
```

The [menus](tokens.md#2-a-smaller-kind-of-move) are finite
and effective. In an extended search use a budget of s
order-four applications on a path. At order at most
three each row need send at most one demand per child
by [the projection argument](factor.md#1-where-a-row-can-branch-along-one-path).
Thus **N Kˢ** simultaneous rows suffice. The proof of
section 5 gives the required witness in this budget.
Use the [finite search](rows.md#5-what-bound-would-suffice)
with the number of order-four calls still available in
the state. Equal local columns of the same arity can be
identified. A ground term printed by a finite accepting
derivation works on all the given tests. If the table
does not accept, there was no solution, since the original
language embeds into the extended one.

To obtain a sufficient bound in the **original** rules
without any gates, a negative table may return zero.
Otherwise print a finite witnessing term from the table,
expand all gate definitions and take its long normal
form. It works on the actual inputs by the definition
of the gates. Count the largest number d of order-four
heads on any path in this term. The original rules now
need at most **N Kᵈ** rows at a cut, by the same argument.
This is a total computation from the prepared list, with
no unbounded search for an original solution. For nested
inputs perform it on the finitely many prepared alternatives
and take the maximum when a single bound is wanted.

The quantitative count using s is for extended syntax.
A gate may call y. Dropping all charges for order-four
applications after inlining would be unjustified.

## 7. Testing a wider class

Here is a finite sufficient test without the type restriction.
For any y,j use as vocabulary b, the argument placeholders
and the first-order gates of section 2. We may add any
effectively given finite set of further ground gates over
y,b. Ask for **one** ground term in that vocabulary serving
the following finite tables.

* On each before tuple give y its dark supply. Test every
  before argument in position j and all **dark** arguments in
  the other positions. Require preservation of every before
  hit of the application.
* Inside, use each actual inside supply of y and each shift
  of a before supply. Test **all** inside arguments, with the
  same requirement for inside hits.

In both bullets give the gates their defining values at
the indicated y. Do this separately for each y,j. The
vocabulary abstracted out has order at most four. Use
[enumeration over b alone](replacement.md#1-the-finite-criterion)
to decide existence with these tables. In particular,
**dark** means having a representative over b alone.
Merely missing the target before would not suffice. The
tests are effective by the same enumeration with the
appropriate generators for each argument.

If every pair passes, sections 5 and 6 work verbatim.
Price y above these finitely many terms and A. We can also
first mark one written site per **initial** inside request,
erasing p at the other sites on that request. A tag argument
as before gives this, since the normal form must be p after
erasing g inside. In this variant the second bullet needs
only the dark supplies on **all** rows, still tested on all
inside arguments. Include the new marked sites among the
exceptions. Section 2 still works at sites with no before
continuation. The budget is now `max(0,2q−1)+r` for r
initial inside requests.

For example this variant allows mixing the types of section
3 with parameters taking a **single** argument with any
number of unary slots and ground slots. For the latter use
identity at all unary slots and b at the ground slots.
With dark y the only possible source of the required
ground value is this one argument. Its long body is a
word of unary slots ending in b, a ground slot, or a
source. Without the source there can be no hit. Inside,
a terminal p works at identities. Before, a terminal g
must transmit its fresh binder through unary slots alone,
and using identities preserves this. This recovers the
edit in [the unary argument](unary.md) on these parameters.
For a parameter with several arguments we cannot infer
that a particular argument supplies the inside hit.

**Limit.** Take `C = (o → o → o) → (o → o) → o`,
`y : C → o`. Already with one possible choice of j,
[three before tests](replacement.md#4-two-supplies-which-cannot-share-a-replacement)
rule out any term in the vocabulary above, even allowing
all first-order queries over the erased global tuple.
Their y supplies are dark. This rules out both versions
of the test. It does **not** rule out bounding the number
of such calls by another argument.

## 8. Checks

From the repository root with Python 3.9.6 run

```sh
python3 -B experiments/closed_children_overnight/j_five/focus.py
```

[The program](focus.py) builds typed versions of the finite
scan and (2) with gates expanded. It checks implications by
long normalization and a separate three-value evaluator.
Here are the counts for the two types in section 4, including
calls that re-enter either argument.

| Assignments | Trials | Original hits | Hits after edit |
|---|---:|---:|---:|
| Before with d dark, choose c | 180 | 55 | 59 |
| Before with c dark, choose d | 180 | 51 | 56 |
| Inside | 432 | 258 | 258 each for A and the two choices |

The check is per trial. Further tests include the unsuccessful
choice in section 4, packed equations at J, a ternary slot
between two ground slots, a first-order argument and a ground
argument. The scan alone preserves 26 original hits in 96
inside trials using all 24 [inside values](rows.py) of the
two-functional-slot type in section 7 with four supplies.
These are small checks of the constructions. The arguments
for arbitrary inputs and the cost bound are mathematical.
