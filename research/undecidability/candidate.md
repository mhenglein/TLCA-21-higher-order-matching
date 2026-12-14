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

The [numerical step](guard.md) and [mode comparisons](gates.md) have
since been checked. The Lean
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
the second input on all ones if present, and one child aᵢ at 1. For
these preliminary checks only use

```text
pass(t,v) f y = t id (t (λ_. v f y) y)
```

nested in fixed order. A failed t gives failure, zero gives zero,
and a positive numeral passes v. The child has one class across all supplies, so a single check suffices. For operations with a callback,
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
1 ↦ 1. At each binding offer (g,g) first, then all colour pairs.
Use all choices for the initial register and g independently in MIX
and GROUP. In HIGH, LOW and KILL both start at the ghost colour.
In SAME(c) both start at c. Operations have the preliminary checks
above even when the display below ignores an argument.

* HIGH and LOW are positive. Supply the full mask Ω everywhere or
  the empty mask everywhere, respectively. Stop returns identity.
  Steps pass the child at the pair of ghost colours.
* KILL is like HIGH except stop returns constant 1.
* MIX is positive. Use all singletons. Compose the child answers
  for all pairs, and the function x ↦ s(x,...,x) for each direct
  register argument of the operation.
* For each colour c, SAME(c) is negative. Use only singleton c.
  Multiply **x**, the child at (c,c) on x if present, and each
  local test s(v), where v has 1 at c and 2 everywhere else.
* For each c, GROUP(c) is negative. Use singleton c and its
  complement. Multiply **x**, every child answer at x and each
  local test s_c(s_rest(2)), where s_I(y) gives y to positions in I
  and 1 elsewhere. For a literal register the local factor is 1.
* Each GAME is positive. All supplied masks are singleton. Initial
  has the start-state colour. The first supply and g use the ghost
  colour. Stop s at x returns s applied to a vector with x at accepting
  states and 1 elsewhere. In a step apply s to a vector of applications
  of t, one per state. Each such application receives at each label
  the composition of the two prescribed child answers at x, or 1 for
  an undefined entry. In a write the game ignores the label. In a read
  both successors coincide and their first register is a dummy.

The product factor x in negative modes corrects an error in
[the original proposal](https://github.com/mhenglein/TLCA-21-higher-order-matching/issues/2#issuecomment-7710638634).
See [the checked comparison and selection proofs](gates.md).

A winning plan gives a literal candidate. The additional name g can be
obtained from a dummy outer step. Use a callback that ignores its local
continuation and runs the plan with the first supplied register as g
and the original continuation. This is precisely the escape behaviour
allowed in the control argument.

The remaining objective is a uniform equation with a proof in both
directions. In particular the construction must realize these operations
with actual typed syntax and account for every unrestricted control term.
