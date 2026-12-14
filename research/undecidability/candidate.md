# Can the script restriction be removed?

**Working argument for adversarial review, not a verified claim.**
Here is a possible reduction from acceptance by a finite controller with
a binary FIFO queue. It uses two atoms. It would conflict with the
general claim on [Stirling p. 3](https://lmcs.episciences.org/757/pdf#page=3),
so the soundness direction needs especially careful scrutiny.

[The source problem](queue.md) is undecidable by directed word
reachability. The checked game theorem [Queue.graphs](AdvGraphRun.lean)
allows fixed references to earlier states. This note concerns the
missing reduction from those games to unrestricted matching.

The [numerical step](guard.md) has since been checked. The Lean
version uses the same input and binding counts for all steps.

## The two sorts

Let o be the data atom and r a different answer atom. Write U = o → o,
C = U → U, A = C → C. Use a common finite palette D of at least three
colours. Give disjoint colours to the states and the labels of each
game, allowing reuse across games. Reserve a separate colour \*.
A register has type T = C^D → C. The notation means one curried
argument for each colour. Put K = A → r and R = K → r.

There is one unknown X with the following parameters, returning R.

| Name | Type |
| --- | --- |
| initial | T |
| stop | T → R |
| write0, write1 and read | T → T → (T → T → R) → R |

A write takes a state, ignores the second input in the game and binds
a label and a state. A read takes a state and a label and binds a dummy
register and a state. Stop takes a state. These roles
are checked by the game interpretations. The final observation always
has the form (λu. X args (λa. u (a n))) = (λu. u m), with u fresh at C → r.
Use finitely many such tests, with the same X. They can be combined at
a rigid constructor. Use ordinary βη equality throughout.

## A protected numerical interface

For a pure operator h : C^d → C, use the following wrapper at the same
type. Numerals are Church numerals. All terms are simply typed.

```text
clean(v) f x  = v id (v f x)
test(p,v) f x = (p id)^3 (p (λ_. v f x) x)
B(h) p₁ ... p_d =
  test(p₁, ... test(p_d, clean(h p₁ ... p_d)) ...)
```

For a mask M ⊆ D supply a protected register B(h_M) where h_M is
the Church product of its inputs in M, with empty product 1. All
operation answers passed to user code are protected by B at arity one.
We care about positive values capped at 3. A result of 3 or more
cannot match either probe. The wrapper is needed because the user
can apply a supplied functional inside a lambda, passing it an
argument with access to the surrounding variables.

### Circuit lemma

Take a pure term over supplied protected registers and protected unary
answers. There is a family of trials. Register masks and the operations
attached to the answers may vary with the trial. Each unary answer,
before protection, on positive numerical inputs is in one of three
uniform classes.

* It fails to be a numeral on every trial and input.
* It gives zero everywhere.
* It gives a positive numeral everywhere, with capped value specified
  by a monotone function of the capped input in each trial.

Apply the term to any number of additional positive numerical inputs
to obtain a C result. The same three alternatives hold. In the
positive case one fixed expression gives its capped value in every
trial. The permitted operations on positive numbers are

* constants 1 and 3, addition and multiplication, capped at 3,
* an input x,
* a register gate for position i and colour c, returning its argument
  if c is in the current mask of i and 1 otherwise,
* application of one of the positive unary answers.

The last three items can occur any number of times. In particular a
unary answer cannot inspect variables bound inside the user's term.
If it is called at all, its effective input is a number.

Here is a proof strategy. Interpret o by natural counts with a separate
failure ∞, as in [the counter](AdvCounter.lean). Constants go to
failure at the end of their arguments. Identify all counts at least
3 and ∞ for comparisons. Vary the positive numerical inputs as part
of the trial index. Keep a tape of independent ground endpoints. A
ground family must be an offset on a fixed tape coordinate, where the
offset is identically zero or given by a positive circuit. A constantly
large answer can use offset 3. At arrows impose preservation under all
tape reindexings. In addition require pointwise definability with
successor and zero available, so arbitrary set functions cannot be
used as higher-order arguments. This requirement is closed under
application. For abstractions use definability of the pointwise
environment and the ordinary substitution lemma.

A fresh endpoint shows that a unary family either shifts its argument
by such an offset or is constant in the argument, modulo the cap.
A positive numeral iterates a shift by multiplying its cost and
iterates a constant by returning that constant. This proves the input
case. For each argument p supplied to B, consider p id.

1. If it ignores its input modulo the cap, the surrounding test gives
   this same value, independently of h. If it shifts by a positive
   amount the result is at least 3. This works also for extensions
   with extra endpoints.
2. Otherwise p id is identity modulo the cap. Pointwise p is a genuine
   iterator on **all** unary functions in this model. Indeed open
   p g x with a fresh unary g and endpoint x. The term has a word
   over g and successor applied to x, a fixed ground value or failure.
   This follows from the ordinary typed word property, or from long
   normal forms with successor and zero free. Setting g to identity
   rules out every successor and forces the endpoint x. The length
   is read at successor and a fresh endpoint, then setting this endpoint
   to zero. See [the saturation case](guard.md#why-the-fresh-endpoint-matters)
   if the result uses an older endpoint. By the family invariant it is either
   zero everywhere or positive with capped value given by a circuit.
3. At zero iterations the test returns its endpoint. At a positive
   number it passes the enclosed result unchanged. When all arguments
   pass, h therefore sees only actual positive numerals. A failed
   result of h becomes constant failure through clean. Iterate the
   supplied f by the numerical result otherwise.

This proves the wrapper case. At the end the term on closed inputs
is proper exactly if applying it to identity and zero gives zero.
For a failed closed C term the identity application gives constant
failure. The exact numeral follows from the successor test when
proper. Thus the cap need not distinguish a large proper result
from a failure at the successor test alone.

## Compiling control

An operation has a nonempty list of supplies for its continuation h.
Each supply is a pair of registers. They do not depend on user arguments. For instance, with
two possible supplies use

```text
write s t h k = h p₁ t₁ (λa₁. h p₂ t₂ (λa₂. k (B(combine s t a₁ a₂))))
```

Use the same nesting for longer lists. Stop has no callback and sends
B(combine s) to k. Each combine is a function at A defined on positive
inputs below. Before returning its value at x, check s on all ones,
the second input on all ones if present, and each aᵢ at 1. For
these preliminary checks only use

```text
pass(t,v) f y = t id (t (λ_. v f y) y)
```

nested in fixed order. A failed t gives failure, zero gives zero,
and a positive numeral passes v. This makes the three classes in the
circuit lemma uniform, including on unused branches. For operations with a callback,
include all required supplies in the nonempty list, even when some
are used only in these preliminary checks.

### What can an unrestricted term do?

Open a long normal candidate. Discard subtrees below rigid heads when
interpreting in the failure model. At r its only possible useful heads
are the four operations and the continuation variables. At data types
no useful head can use a control term. Normalize the control part
symbolically before evaluating any data.

Each answer body exits at one of its continuation variables with a
pure A expression, or fails. The exit is independent of the trial and
of data values. A call of h in the displayed code either exits at its
new k or escapes to an older continuation. In the first case every
supply returns to its local k. Form one operation node with h's answer
expression under the new registers. Then run the supplied final
continuation on this protected node. In the second case only the
first supply is used. Replace its bound registers by a single special
variable g. In every mode we choose the first supply to consist of
copies of the same value g. This includes the first supply to read.
In game modes g has colour \*. In calibration modes g varies as one
extra independent register.

In particular the expressions are finite. At any scope they are pure
data terms over the registers and finitely many *protected operation
nodes*. The arguments s and t of a node are also pure expressions at
that scope. Its continuation body is another expression under the new
registers. Earlier nodes used as data can be duplicated by substitution.
They never see the numerical input of an enclosing A lambda except as
an ordinary argument via the protected interface. The same description
works when a continuation is written as an arbitrary lambda at K.
At a rigid answer head the failure interpretation cannot match a
fresh observer.

Apply the circuit lemma from the smallest nodes up. The checks in
pass ensure that each node has a uniform class. An expression used
as a state or a label denotes a function of |D| numerical arguments.
Its form is a circuit as above whenever it is positive.

## The modes

Use the following probes, all with shared X. In positive modes require
both 1 ↦ 1 and 2 ↦ 2. In KILL require 2 ↦ 1. In negative modes require
1 ↦ 1. At every binding use the full Cartesian power of the allowed
supplies, in an order with the specified g first. Include all choices
for initial and g independently. Operations have the preliminary
checks above even when the display below ignores an argument.

* HIGH and LOW are positive. Supply respectively the full mask Ω
  everywhere or the empty mask everywhere. Stop returns identity.
  Writes and reads return the unique child answer unchanged on
  positive arguments.
* KILL is like HIGH except stop returns constant 1.
* MIX is positive. Use all singletons. Compose every child answer,
  and the function x ↦ s(x,...,x) for each direct register argument
  of the operation. The empty composition is identity.
* For each colour c, SAME(c) is negative. Use only singleton c.
  Multiply every child answer at x and each local test s(v), where
  v has 1 at c and 2 everywhere else.
* For each c, GROUP(c) is negative. Use singleton c and its
  complement. Multiply every child answer at x and each local test
  s_c(s_rest(2)), where s_I(y) gives y to positions in I and
  1 elsewhere. For a literal register the local factor is 1.
* Each GAME is positive. All supplied masks are singleton. Initial
  has the start-state colour. First supply and g are \*. Include
  all singleton tuples. The actual computation uses the following
  entries only. Stop s at x returns s applied to a vector with x at
  accepting states and 1 elsewhere. A write from s returns s applied
  to the vector whose entry at each state q composes at x the two child
  answers with the prescribed (label, successor) pairs for q. A read
  from s with label t similarly uses a vector of t applications,
  one per state. Each such application receives at each allowed label
  the child answer at x for the corresponding successor state.
  Unused positions in either vector receive 1.

All these combinations are simply typed using the Church product and
ordinary composition. A straight plan gives a literal candidate.
Every recursive answer is positive, including on unselected supplies.
The mode obligations hold by direct induction for a common winning plan.

## Soundness strategy

For a positive unary function, call 1 cold and larger values hot.
Say a gate is open if it maps 2 to a hot result. It can be hot already
at 1. A positive numeral circuit is monotone. A unary node or pure
expression with cold value at 1 is either constantly 1 or, on positive
numbers, a positive power. This follows from
[the polynomial theorem](calibration.md) on closed C → C terms.
A multivariate expression with unit value at the all-ones input is
a monomial there and on all positive inputs. We use this only with
other values closed.

A pure circuit's hot result can come from a hot input along an open
path, or from a source independent of that input. A product takes
either path. A sum is hot unconditionally. A mask checks one bit.
A unary node can propagate a hot input exactly when open, or be hot
unconditionally. An expression giving 1 on ones and 2 on twos has
exactly one open input path, counting occurrences. Two paths would
give at least 4 before capping. The argument for the first common
product on the way to the output uses that each open unary gate
on this path fixes 1 and has positive degree.

### Comparisons to check by induction

* Openness in LOW implies openness on every negative trial. In HIGH
  and LOW stop is identity and other nodes pass the child. A negative
  node multiplies all children and more factors. LOW masks are empty.
* A change from cold to hot in MIX or GAME implies openness in HIGH.
  All gates on a path transmitting a change have the same property.
  For a node transmitting a change some child must transmit one,
  unless it is stop. HIGH allows all mask bits and passes one copy
  of that same child expression. The same comparison holds for LOW.
* A change on a positive trial at a fixed singleton profile implies
  openness on a GROUP trial covering those colours. For each child
  used on the transmitting path the negative trial includes a child
  with covering masks. The negative aggregation is a product at the
  same x, so one hot child suffices. The analogous comparison to
  SAME(c) applies to MIX at a homogeneous c profile. MIX composes
  **all** children, so the child with all new colours c must itself
  transmit a change.

The last two comparisons for a pure circuit use the open path from
the changed input. They do not require biases at positive tests to
transfer. In the reverse direction an already hot negative value
detects a violation regardless of the other factors.

### Selecting an action

Start with an expression at A passing all the stated tests at its
scope. The game tests may use any specified family of concrete
singleton profiles. The other modes still range over every permitted
assignment in scope, with g one additional common register.

In HIGH find the unique input path. Every LOW, MIX and required GAME
run must use exactly that path, by comparison. LOW rules out mask
gates on the path and ensures every unary node there is open on every
negative trial. Hence every such node gets 1 at 1 in all negative
trials, since a violation propagates to the root. Every unary node
on the path must itself pass every positive trial under consideration.
If they were all open on KILL then 2 would propagate there too.
Choose one that is closed on KILL. In particular the path must
contain an operation.

### Selecting the earlier registers

At the chosen node, MIX requires each state and label expression s
to give 1 on ones and 2 on twos for every singleton profile. This
follows by [factorization](AdvFactor.lean) of the composition.
There is exactly one active coordinate at each profile.

SAME(c) forces the chosen coordinate to be c on a constant c profile.
Otherwise that activity reaches its local negative test by the third
comparison. GROUP(c) forces the decision for c to depend only on the
positions coloured c. If two profiles with identical c positions
disagreed, the same covering assignment would make both sides of
the local composed test open, so its value at 2 would be hot.
[The finite choice argument](AdvColours.lean) therefore gives one
register, for a palette of at least three colours. The existing Lean
proof specializes to three, and the same partition argument uses
any three distinct colours in a larger palette.

In GAME, any coordinate transmitting a change must agree with this
same choice. Otherwise the actual and MIX observations at the same
profile again give two open sides in GROUP. Thus a selected state
or label cannot be the extra g or a slot of the wrong kind. Those
positions have no live outgoing entry in the game table.

### Recursing into the child

In HIGH, LOW and KILL the node passes the child for the unique supply.
For the negative modes the product forces every child to be cold at 1.
For MIX each child fixes 1 and 2 by factorization. All extensions of
the old profiles occur. In GAME the output 1 at 1 and 2 at 2 forces
a live table entry for the selected state and, in a read, the selected
label. The corresponding child composition must fix 1 and 2. Thus
the child expression has precisely the tests needed to continue,
with both successors in a write. Stop forces acceptance. Recursing
over the finite expression gives a single graph with fixed references.
[Queue.graphs](AdvGraphRun.lean) would then supply an accepting run.

This is a candidate argument. The control extraction and path comparisons
are particular targets for independent checks.
