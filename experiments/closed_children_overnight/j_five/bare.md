# Two slots and a callback starting with g

**Draft decision theorem at J.** Allow any number of
before requests, arbitrary inside requests and several
callbacks per global. Here is one sufficient condition.
Each callback with a branching slot has two slots of
positive arities s,t and no other slots. The arities
can be different and either can be one. At each such
callback require the following on the before data.

> There is a slot which is never needed under g when
> the callback **starts** with g.

This concerns the head with the slots free, at a
successful application of the dark global. Section 1
specifies the quantifiers and gives two stronger ways
to use the test. The requirement does not constrain
use under g if a slot is read first. For instance
one request can start by calling the second slot,
reach g and then need the first slot to get x. It
can do so in the opposite direction to another request.
The proof also allows an arm to invoke the same
callback again on a different arm.

For q before requests, **q promotions per path**
suffice in the [extended search](promote.md). A
promotion lets an entire new block of variables
stay in scope at their full arities. Section 6
gives the computable bound on simultaneous local
returns in the original rules. The argument uses
[positive tests](rows.md), [sparse moves](sparse.md),
[inside synthesis](cuts.md) based on Padovani's
cellularization, [restarting on a projection](anchor.md),
the [two-slot word](twoslots.md) and the earlier
[finite calculation](colours.md). This is an ordinary
proof for review. There is no Lean check or independent
review here. The test can fail. The unrestricted
return bound remains open in this draft.

## 1. The test at an application

Use one atom o of order one, arrows of order
`max(1+domain order, range order)`, long forms,
αβη equality and simultaneous substitutions avoiding
capture. Write `S = o → o`, `g : S → o`, `I = λx:o.x`,
`J = λg.g I` and `Bₙ = oⁿ → o` with n ground arguments.
Take an unknown of order at most five. Use
[preparation for repeated and nested occurrences](rows.md#3-removing-nesting-from-the-input)
and the [open, spare and pure conventions](uniform.md#1-scope-and-the-spare).
We seek a single ground body over its leading parameters,
called globals, the spare b and, at a cut, its old locals.
It cannot mention g or the pin p. Before we ask for
`g I` on supplies over b,g. Inside we ask for p on
supplies over b,p. Erasing g to `λh.b` gives the dark
input of a before request. A shift uses this erasure.
A local takes ground inputs only. It can be a miss at
b, a projection Πⱼ or inside also a hit at p. An input
with a constant before hit can stay global.

Fix a nonempty subset of the before requests, a global
y and one argument position i. Use each request's
**dark** y. Independently on each request take any
tuple of arguments on which this y gives `g I`, with
g allowed only in the argument c at i. Call that
position active. When holding the other arguments
fixed write Y for the resulting function of c. Thus
Y before is dark. On a success it has open head c,
since nothing else could give g. At an inside test
the other arguments and the global use the actual
inside values. There Y may also give a constant.
For the new rule the types are

```text
C = Bₛ → Bₜ → o         c : C           Y : C → o .
```

Their orders are three and four for s,t positive.
Write f,r for the slots in this order. At a before
success normalize c with both slots free. It starts
with f, r or g. In the last case follow a met
sufficient sparse move at Y. Its one before
test on c is a quiet pair δ of projections and
misses. It follows the branch under g to the
variable x bound there. Call a slot **required**
in this case if setting it to a miss at δ destroys
the before hit. No slot counts as required in this
test if the callback started with f or r.

The definition is effective. For a leading g the
shifted callback has no positive test. A leading
slot instead gives p on setting that slot to a
constant p and the other to a miss inside. The path
on δ is independent of the chosen met move by
[uniqueness of the two endpoints](retry.md#2-the-projection-is-intrinsic-to-the-call).
Equivalently in the leading-g case normalize Y
with the callback free. Write the body as `c V W`.
Once a callback with head g is substituted, only
literal projections in V,W can transmit the bound
x. Every other slot body starts with b or c and so
has become b or g. The quiet test using the literal
projections and misses elsewhere, together with the
leading g, gives exactly the stated path. When V,W
were computed using other arguments these have
already been supplied.

In particular a simple test is to check for a
slot **without a literal projection** at every
relevant Y with head c, always the same slot at
this argument position. The test may be made on
[finite tables](rows.md#2-computing-the-finite-data)
using `λf r.g (λx.f b ... x ... b)` and its analogues
for r. Use these tests instead of assuming that an
arbitrary representative of a table has a particular
syntax.

For a wider criterion require **at each choice of
subset, global, position and successful tuples** at
least one of the following.

1. All slots in the active argument have arity at
   most one, or the [first-use test](retry.md#1-the-finite-test)
   at this call finds at most one direction per
   branching slot first used under g. This test
   also allows arbitrary callback types.
2. There are just the two slots of positive arity.
   At least one is not required on any of these
   requests. Exchange the names so this one is f.

In particular the choice of slot in 2 need not
be the same on different applications. No test
is needed on the inside inputs. Other arguments
of the *same* call may have any slots when only
i carries g. For a result on every call one
must of course check each possible active position.
A single functional slot with no other slots can
be padded with an ignored unary slot supplied with
a miss. This preserves all applications on extending
the argument by a dummy binder, and any solution
using the padded global expands using its definition.

## 2. The replacement

The following two probes do not use the active c.
In a list of t arguments use the same expression in
every position of the second probe.

```text
P(z₁,...,zₜ) = Y (λf r.r z₁ ... zₜ)
Q(x₁,...,xₛ) = Y (λf r.r (f x₁ ... xₛ) ... (f x₁ ... xₛ)).
```

Write `Kₙ a` for a constant function returning a on n
arguments. All binders are fresh. Give a new operation
the arguments

```text
D       = Y c
e(d,w)  = c (Kₛ d) (Kₜ w)
X(u)    = λx₁ ... xₛ.u (Q(x₁,...,xₛ))
Aⱼ(u)   = c (X(u)) Πⱼ                     1 ≤ j ≤ t
M(u,v₁,...,vₜ)
        = c (X(u)) (λz₁ ... zₜ.P(v₁ z₁,...,vₜ zₜ)).
```

Here X is an abbreviation. D is the **whole old call**,
including its side arguments in the multi-argument
case. The operation on D,e,A₁,...,Aₜ,M has body

```text
Y (λf r.M u v₁ ... vₜ)

u w  = e(D, f w ... w)
vⱼ z = r (A₁ u) ... (Aⱼ₋₁ u) z (Aⱼ₊₁ u) ... (Aₜ u).
```

The definitions of u and v are within the two binders.
The side arguments for Y, when present, are additional
arguments to the operation. The listed recursive
arguments bind only ground variables or **unary**
variables of type S. The operation itself has order
at most four. Nothing in it tests a syntactic form.

Here is how the apparent circularity at D is removed.

* On a before request with c starting with f, **only D
  needs to keep g**. Indeed e always chooses d. Hence
  X is constant at D and M gives D at this call.
  Erasing g throughout the other copies of c leaves
  that first f unchanged. Y acts as identity on a
  constant callback.
* On a before request with c starting with r, e chooses
  w. Then D can be b. The proof of success is in
  section 4.
* With a leading g no use of f is required. Section 4
  also proves success with D missed in this case.

Choose the orientation so that **at least one before
request does not start with f**. This is possible
because if all start with f, neither slot is required
and we can exchange them. Thus D needs strictly fewer
before requests. No claim that this is a smaller
term is made.

Inside, a constant Y is immediate. Otherwise a successful
call at an f-rooted c is preserved by the argument
for D. A c constant at p remains so, and one constant
at b cannot succeed. It remains to check the r root.

## 3. Inside when c starts with r

Assume Y has open head c. First replace just f, giving

```text
ĉ f r = c (λx₁ ... xₛ.f (Q(x₁,...,xₛ)) ... (Q(x₁,...,xₛ))) r.
```

This is exactly what u implements at an r root.
The new slot keeps the constants of f and uses Q
at **every** projecting f. We claim `Y ĉ` still hits.

Reduce repeated visits to a slot along a path to the
projection taken on the first visit. A constant would
already have stopped the calculation. This gives the
same denotable value, which suffices by the substitution
order. At each r arm there is now b, p or an f node
on b,p leaves. Use the [word calculation](twoslots.md#4-inside-groups-reading-f-first),
here with r first. In detail, take fresh unary labels aⱼ
and distinct ground names xⱼₖ and normalize

```text
Y (λf r.r (a₁ (f x₁₁ ... x₁ₛ)) ... (aₜ (f xₜ₁ ... xₜₛ))).
```

The result is a word of labels ending at b, p or one
name. The actual c is tested by setting aⱼ to the
corresponding constant at a leaf or to I at an f
node, and supplying the actual leaves. Setting all
labels to I and identifying xⱼₖ with xₖ computes Q.

Changing the f nodes as displayed in ĉ leaves each
constant arm as it was. At an f node with leaves L
it gives an f node with every leaf equal to Q(L).
Thus all label actions are the same. If the word
ends in a name xⱼₖ then Q selects k, so the end
value also stays the same whenever it matters.
In fact in this case the label aⱼ occurs, since
changing it to a constant would remove the name
at its only source. A b or p endpoint is already
unchanged. This proves the claim for arbitrarily
many copies of the argument.

For the alteration of r, fix f and apply the
[restart calculation](anchor.md#2-the-term) to ĉ.
If P selects j, r retains its constants and the
projection Πⱼ. At a different projection Πₖ it
becomes constant at `ĉ f Πₖ`, by the vⱼ formula.
An inside hit at that test persists, since the
r-rooted callback now gets a constant hit. If P
is a constant hit the new r always gives p.
A miss at P is impossible, since giving r only
p children improves any r-rooted callback inside.
Consequently every positive test of ĉ is preserved
and the whole Y application succeeds.

## 4. Before when c starts with r or g

Y is dark here. Suppose c starts with r. A met
sufficient move has quiet pair δ with r = Πⱼ.
Every hit on the shifted callback requires one
of the following.

* r is a hit.
* r projects to an arm where f is used in the
  reduced erased tree, and f is a hit.

There are no other sources in that tree. Older
locals were supplied at quiet values. These tests
are all preserved by the change to ĉ, because it
preserves the constants of f.

**The direction under g.** If the quiet hit uses
f with direction i, then Q selects i. This also
covers a first use of f **under** g. To prove it
take a test callback with root r. At the j-th
branch put an f node with `g I` in position i
and b elsewhere. Put an f node with just b
leaves at every other branch. It still passes
δ. On the shift it passes every test above, so
by sufficiency Y on it gives `g I`. All occurrences
of g here are the one ground expression `g I`.
With that leaf replaced by p the result is p,
by substituting `g I` back into an expression over
b,p. Raising all branches to the same f node with
p in position i preserves the inside hit. This
is exactly Q on that vector. Since Y is dark,
the open answer can only be a hole or b. Thus Q
selects i as claimed. In particular no test needs
to manufacture x outside its binder.

Now ĉ passes the quiet pair too. If f is unused
on the quiet hit, its replacement cannot change
the result. Otherwise it projects as before by
the claim. Thus `Y ĉ` still hits. P must have
a direction, since in this success changing g to
`λv.p` and giving r only p children preserves a
hit. Use the same alteration of r as in section 3.
On a quiet mismatch, the restart already gives
`g I` exactly because **r was at the root** of ĉ.
On a shifted positive test the argument of section
3 works pointwise, without assuming a successful
whole application after erasure. This proves success
with D set to b.

**Leading g.** The original shifted callback is
constantly b. The met move therefore needs only
a quiet test. If r is used at direction j, P
selects j. Indeed the simpler callback
`λf r.r b ... (g I) ... b` with the hit at j
passes that quiet test. Substitute p at the
marked leaf as above. Under the proposed
replacement r therefore keeps its required
projection. If r is unused its value does not
matter. The expression for X may now give a
miss or a g head, but the path to x reads no f.
With D missed the very same quiet test works.
This is the one place where the hypothesis on
the slot called f is needed.

Conversely, for a leading g **using** f the
particular operation with D missed cannot work.
Then e is g-headed regardless of its inputs.
The new X has a g head and cannot pass x.
In a successful call the open head of Y is c.
If r gives a literal projection there, P has
that same direction and the v formula keeps
it. With the altered callback still g-headed,
a nonliteral r argument at that head could
not transmit x. More explicitly, on the
original quiet path the r positions preceding
the first f must be literal, and at each such
position the same branch is taken. The first f
then blocks the required x. This converse only
tests this formula.

## 5. The recursion and side arguments

Here are details allowing the choices to change
at different calls. Keep the original successful
body in the existence proof. Before at old locals
use only projections and misses. Inside also allow
hits. We may have old first-order names whose
values are promises implemented by expressions
on the physical variables. Use them like old
locals. Their implementations have to dominate
the promised values, including on shifting a
before row.

At an original global head, mark the supplying
occurrence of g independently on each before
request. Identifying distinct g tags cannot remove
a g head, so only one tag survives. Erase g except
in the supplying part, which is the head or one
argument. This preserves success by substitution.
If some request uses the head, the [erased argument
lemma](sparse.md#1-inside-observations-of-an-erased-argument)
allows inside tests alone on its arguments. If
requests use different arguments, they can continue
only to the indicated arguments. In both cases the
number of before requests decreases on every child.
Allow a promotion for the original head, permitting
all its fresh slots. Empty before sets finish by
[inside synthesis](cuts.md#2-a-finite-obstruction).

Otherwise one argument i carries the before source
for every request at this head. The criterion of
section 1 applies. In the first alternative use
[restarts](retry.md#3-restarting-on-a-mismatch)
on the branching slots, choosing freely at inactive
arguments. This is an operation with only unary or
ground slots in the new arguments. Its children
are copies of original argument bodies with
first-order changes to the locals. A head already
binding only unary or ground slots needs no change.

In the second alternative use the operation of
section 2. On before data, take P,Q with Y dark
and the other arguments dark. On the inside use
their actual values. As formal first-order names
these give just projections and misses before,
also allowing hits inside. The before entries
are unchanged on shifting. A single implementation
of each of the two names exists on all current
rows. Indeed, use the definitions with the old
body's side arguments and old implementations.
At before requests the projections on the dark data
persist on restoring g. Inside, improvements preserve
hits by monotonicity. This argument allows
correlations between different side arguments.

Regard the new head as taking the side arguments,
D, e, the Aⱼ and M. For each before request use
exactly the erasures in section 2. The head itself
and the side arguments are dark. For an f root
only D needs a before test. In all other cases
D can be b, so no before test goes there. The
[sparse moves](sparse.md#2-the-finite-menu) on
the new head give at most one before continuation
per request. To obtain these choices keep the
g's in just the stated children for this request.
An erased child needs only the shifted tests, by
the erased argument lemma. A before test on a
ground child uses no new variables. On an inside
row take sufficient tests of the successful tuple
at the actual inside values. Restore erased
supplies in the reconstruction. This can only
improve hits. This argument at the new head
also covers an operation calling e repeatedly,
or calling M on an argument which uses Aⱼ.

* D is the old whole body at this step. It has
  **strictly fewer** before requests. Shifted and
  other inside tests do not affect that count.
* Each of e,Aⱼ,M uses a copy of the body of c on
  first-order expressions. Keep P,Q formal. After
  normalization only old variables, these first-order
  names, unary or ground inputs and projections
  are needed in the expressions replacing the
  slots. Only proper subterms of the old call
  contribute original global heads.
* A side argument receives only inside requests.
  Use inside synthesis directly with its own
  slots free. This is where a side argument can
  have branching slots without an uncharged
  recursive promotion.

For precision the recursion is on before count,
then greatest number of original global heads
on a path, then remaining size. Local heads
simply follow the indicated child or discharge
a hit. First-order replacements in the proper
children can copy subterms but cannot increase
their global depth. D can retain the entire old
depth at the smaller before count. Queries and
inside-only fillings need no recursive step.

**Why P,Q do not add hidden promotions.** Implement
them using [inside columns](cuts.md#1-a-fixed-finite-family-of-global-tests)
on the original globals, physical locals and
formal ground holes. For a projection give p
just to the desired hole, for a hit give b to
every hole, and for a miss impose nothing.
Include the dark assignments of before requests.
A hole returned there is the actual projection
on restoring g, since there is no inside pin
in the dark input. The preceding existence
argument witnesses exactly these tests. The same
synthesis works for an inside-only child with
its raw slots. Only the actual globals, previously
retained blocks, physical older unary names and
the fixed fresh variables of this synthesis
are needed. It is unnecessary to expand a chain
of earlier definitions in the search.

Use the [shape bound](colours.md#3-a-finite-list-of-operations-for-the-syntax).
Apart from words of older unary names the number
of possible operations is bounded effectively.
Indeed count each different input and assignment
to the bounded collection of other variables just
once. A query or a non-unary column used by the
inside procedure strictly reduces that count on
each continuing branch. The remaining words can
have any length. At a written P or Q application
take this bounded operation with ground children
for the actual arguments and older words in its
word positions. Inserting it needs no extra raw
variable in a recursive child. The new head itself
has the displayed fixed wiring and the bounded
inside fillings for the side arguments. Encode a
ground input to a recursive child as a constant
unary applied to b. All of this fits the vocabulary
of [bounded promotion](promote.md#1-syntax-and-invariant).

## 6. The bound

Charge a promotion only at a loss of before
requests. With q before and l inside requests
initially, the preceding construction needs at
most q promotions per path. Use
[the finite calculation with this budget](promote.md#6-termination-and-scope).
Its soundness is on the actual expanded operations.
It does not have to certify any guessed tag or
which form c had in an existence argument. This
proves the two implications of the decision.

On failure return zero. On success expand a witness,
using the [open or closed convention](uniform.md#1-scope-and-the-spare).
For a closed pure witness also check inhabitation
of the original unknown type, even on an empty list.
Use the body of a pure inhabitant for the spare,
with fresh names. This preserves hits since b is
least. For an open witness the closing and atom
reduction of the preparation apply. Let h be the
height in ground heads of the expanded long body,
and B ≥ 1 bound the total number of tests over all
children from one row of an [original move](tokens.md).
Then

```text
(q + l) Bʰ
```

bounds all simultaneous rows in a successful
original derivation on this witness. Each step
descends one ground head and multiplies the row
count by at most B. This bounds local returns in
particular. Take a maximum over the finite
preparation as needed. The algorithm has not
assumed an upper bound on the depth of the
original successful term.


## 7. Examples and checks

Let F be binary and h unary. Put `C = B₂ → S → o`
and `E = C → o`. Use L,R for the binary projections,
`K a = λx.a`, `Z = K b`, `D₂ = K Z`. In the following
table y and e are the two leading parameters of the
unknown of type `E → C → o`, order five. Each entry
gives the body after abstracting the arguments.

| | y applied to c | e applied to F,h |
|---|---|---|
| 1 | `c L Z` | `g (λx.F x b)` |
| 2 | `c D₂ (K (c R I))` | `h (g (λx.F b x))` |
| 3 | `c L (K (c R Z))` | `F (h b) (g I)` |
| 4 | `c L (K (c R I))` | `F (h b) (g (λx.h x))` |

The original `λy e.y e` works. Row 3 first takes
the left branch to reach h. A second application
takes the right branch to g. In row 4 the final h
has to return x. With **h as f** of the proof and
F as r, D takes row 2. Indeed h under the initial
call returns a second call using R and I. Row 1
uses F under the leading g, so h is free of this
requirement. In rows 3 and 4 the probe Q for h
calls `y (λF h.F (h x) (h x))`. It returns b in
row 3 and x in row 4, precisely where transmission
is needed. None of these four y's binds h to I
at its outermost call. Hence the simple test
applies to arbitrary lists using those y's, even
with other supplies for e. As a global e itself
has no branching slot in an argument. The
[product at J](../../../research/fixed_target/child.md#many-tests-one-equation)
combines the four applications into one pure
one-atom test with the same unknown repeated.

To see the scope of the test keep rows 1 and 3
and replace rows 2 and 4 by

| | y applied to c | e applied to F,h |
|---|---|---|
| 2 | `c D₂ I` | `g h` |
| 4 | `c L (K (c R I))` | `h (g (λx.F b x))` |

Both slots are now required below leading g's.
Choosing F as f loses row 1, choosing h loses
row 2. The [first-use test](retry.md) also meets
opposing projections in rows 1 and 4. These two
and row 2 are the [three-request obstruction](anchor.md#6-three-requests)
for replacements with no retained branching
variable over y alone. Row 3 adds a forced
change of direction. The original term still
solves the four requests. These are limits
on particular reductions.

From the repository root run

```sh
python3 -B experiments/closed_children_overnight/j_five/bare.py
```

The [checks](bare.py) try both orientations on the
[285 joint productive tables](catalogue.md) with a
binary and a unary slot. The slots that can be
required at a leading g are neither on 102 tables,
just F on 96, just h on 85 and both on 2. This
allows arbitrary lists drawn from the 198 with
no such h requirement, or from the 187 with no
such F requirement. These families overlap.

| Choice of f | Keep g only at D | Set D to b and succeed | Predicted losses | Inside successes kept |
|---|---:|---:|---:|---:|
| F | 2,648 | 1,232 | 300 | 2,929 |
| h | 860 | 3,227 | 93 | 2,929 |

Every loss has the indicated leading g and
required f. The script also checks 25,052
pairs of words and trees for the Q calculation,
644 more typed trials through arities four and
three, including 46 expected losses, and the
20 individual rows and five products of the two
examples. The typed controls use head reduction,
the three-value observation and long normalization.
They test the construction. They do not implement
the decision algorithm of section 6.
