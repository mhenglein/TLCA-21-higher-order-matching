# A width bound at arbitrary target height

[Decision](../formal/RelayDecision.lean) · [Examples](../formal/RelayExamples.lean) · [Earlier shallow case](profiles.md) · [Conventions](problem.md)

## What is decided

For an atom o put

```text
D        = o → o
K(0)     = o
K(k+1)   = D → K(k)
Relay(k) = K(k) → o.
```

Every direct parameter of each unknown may have order at most three or be
a relay. Choose the atom and the number of slots separately at each
parameter. There is no restriction on the target, sharing, reentry, rigid
types or the use of one unknown inside an argument to another. Atoms
have order one. Thus this adds a family at order five. For example an
unknown may have type `Relay(2) → Relay(7) → o`.

The computable test `Relay.guard P` checks these types.
[Relay.auto](../formal/RelayDecision.lean) proves, under this test,

```text
Relay.solve P (fun _ => 0) = true ↔ Solvable P.
```

More generally take one atom ranking r. Each ordinary parameter a must
satisfy [Visibility.allowed (countFunctions r) false a](../formal/Fourth.lean).
The relay alternative stays the same. Write M for the maximum of the
number of direct function parameters plus rank of the result atom over
the palette of P. Empty maxima are zero. A sufficient width is

```text
Q = max over unknown types A of
    (length of Positive.keys F A) × (max heads in the pool of F)
F = frame of the right side
width = (Q + 2Q + 1) × M.
```

[The bound](../formal/RelayCost.lean) uses every row of the finite
[key table](../formal/Probes.lean), including arbitrary raw functions
from values of A to the base set of the frame. We never have to decide
which rows are definable. This makes the bound exceedingly large. The
proof needs only actual syntactic arguments, one representative per
successful key. It bounds [expense](../formal/Width.lean), which
suffices for the [verified width search](../formal/Whole.lean).
The computed bound and search use only the input and r.

## One test

Start with a long answer for one unknown. A test applies it to an
arbitrary tuple of open terms and compares the resulting ground normal
form. The variables of these terms act as rigid names. Consider the
leading parameters in the answer. Number a use by the number of
argument edges above it, ignoring lambda and function edges. Only
leading parameters designated as relays will change. A mask keeps a set
of depths and makes this change at all other depths.

```text
y W   ↦   W I … I       where I = λx.x
```

If the result of the test has N heads, there is a list of fewer than
2N depths such that **every** mask keeping them gives the same result.
This is [Relay.trial](../formal/RelayTerms.lean). A test may visit a
single use many times. In particular the number of visits does not
appear in the bound.

To see why we sometimes have to keep a use, take
`y = λk.k (λx.k I)` and `W = λq.F (q a)`. The change would turn
`F (F a)` into `F a`. The [earlier limit](../formal/ProfileExamples.lean)
excludes replacing all such y by one default. Here we pay for keeping
this use with the two surviving copies of F.

### Counting heads and keeping the code

Evaluate in two interpretations in parallel. One prints a list of
labels, one per head. A ground blank anywhere in the output makes
the print fail. The other interpretation is ordinary normalization
with actual de Bruijn levels. A rigid application concatenates
prints. A lambda quotes its body on a fresh variable. The fresh
variable has the same label at every level, so the print is independent
of that choice. [Relay.total_count](../formal/RelayMeasure.lean) gives
exactly the number of heads at every level in the original run.
All comparisons at a tie include the entire ordinary interpretation.

The first pass replaces the free names and constants of a supplied y
by blanks at depths outside a mask. A blank at arrow type ignores its
arguments and returns a blank. Bound variables inside y are unchanged.
An application with a successful print must have two successful parts.
A visible head in y pays for keeping its depth. Thus at most N depths
suffice to preserve the print by [induction on evaluation](../formal/RelayProtect.lean).
Restoring more heads can only fill blanks. A successful print then
forces equality in both interpretations by [Relay.restore_body](../formal/RelayChange.lean).
Fix this first mask.

### The erased argument

The second pass can change a fully erased y to `λk.k I … I`. An
erased argument is represented, simultaneously for both interpretations
and every W, by a tree. The alternatives are a blank, an enclosing
ground variable, or a call to W with k unary functions. Each unary
body is another such tree with one additional ground variable.

[Relay.represents](../formal/RelayStrategy.lean) constructs the tree
by evaluation in an auxiliary interpretation of syntax. Its
[logical relation](../formal/RelayLink.lean) quantifies over extensions
of the assignment to all previously introduced variables. This
step works even when the term for y has internal redexes or higher
types. A tree can be traversed repeatedly.

For a fixed generated W, label each tree call by its path. Prefix that
path to each external head label of the copy of W at this node.
Removing the prefixes recovers the evaluation with the old labels. The central
[comparison](../formal/RelayExpand.lean) says that if the tree succeeds,
`z = W I … I` succeeds too. Either removing the prefixes gives z exactly
or z has strictly fewer heads and **two distinct labels in the tree
become identical** on removing the prefixes.

Here are the cases in the proof.

* A unary input succeeding on blank gives that same answer on every
  argument. Otherwise a successful application keeps the labels of
  its argument and cannot shrink it. A tie gives the argument itself.
  These facts follow by comparing the argument with blank using
  [two relations](../formal/RelayMonotone.lean) and [tracking labels](../formal/RelayRoot.lean).
* At an open subtree a surviving result is either an enclosing value
  or, when z succeeds, its first label comes from the first label of z
  with a path inside the subtree. [Induction](../formal/RelayCount.lean)
  uses the same comparison with identities for every invocation of W.
* At a closed call, a unary input succeeding on blank can supply an
  entire result. Apply induction to that child's value on blank.
  If the value occurs under a new head, its path is different from
  that of the enclosing call and from every branch that requires its
  input. If no such constant answer is used, a genuine change retains
  the original head and adds a head from a child. In each case
  [the two branches](../formal/RelaySeparate.lean) supply distinct
  labels with the same tail. [Relay.combine_step](../formal/RelayOpen.lean)
  performs the case split.

### One unit for a switch

W can itself vary with the mask. The invariant for a family of ground
results with full print c is as follows.

* Every mask gives a successful print of at most the original size.
  Equality of sizes implies exact equality of results.
* There are lists L of depths and B covering the labels of c, with
  `length L + length B ≤ size c`. Keeping L gives exact equality.

[Application and quotation](../formal/RelayMasks.lean) preserve this.
Allow arbitrary relabelling of external heads before a call. This is
why [the painted tree](../formal/RelaySplit.lean) also satisfies the
invariant when we give each copy of W a different prefix.

When the full results agree, use the support of the default. For a mask
keeping this support, the tree's size lies between the unchanged
default's size and the original size. Both bounds coincide. Otherwise
use the support of the painted tree. Dropping prefixes lets us delete
one redundant label from B and add the current depth to L.
[Relay.switch_good](../formal/RelaySwitch.lean) is the resulting
inequality. A successful print has at least one label, so fewer than N
depths suffice on this pass.

Finally take the union of the two lists. Any mask keeping the union
works for the second pass with the first mask fixed. At any additional
kept depth restore the actual argument in place of the erased one.
[Relay.support](../formal/RelayPositive.lean) proves that the result is
unchanged. Both switches now use the same mask, so the ordinary code
is exactly the one obtained by the syntactic change.

## From tests to a decision

Use the [rigid pruning theorem](../formal/Uniform.lean) first, at one
rigid depth at most Q for this component. Apply the preceding proof to
each test on the pruned term. The leading lambdas are still present.
Concatenate the supports for the suite. The mask is shared by all
tests on this unknown. The [cost lemma](../formal/ProfileBound.lean)
allows Q rigid layers, at most 2Q retained depths and the initial
binders. A deleted relay introduces identities whose contractions do
not copy any subterm. The replacement has a long representative using
the permitted alphabet. The [suite theorem](../formal/InterpolationBound.lean)
assembles the substitutions for all unknowns.

## Checks and limitation

* [Relay.growing](../formal/RelayExamples.lean) covers the fixed left
  side with minimum width n+1 and proves that the budget is at least
  n+1. The reentry example fails every original demand budget but
  receives a positive answer. A pair at `λx.F (F x)` receives opposite
  verdicts where `Profile.answer?` returns none. Guards reduce by
  computation. The verdicts follow by correctness and separate proofs
  of solvability or impossibility. The huge width search was not run.
* [A small independent calculation](relay_check.py) checks the size,
  tie and two-copy tests for 506 plans with at most three calls on
  182 first-order bodies with two unary slots. This is an illustration.
* A second callback or a binary slot can choose between different
  ground sources without increasing size. The tie argument then
  needs a replacement. The next question is how to retain that choice
  across all tests without retaining an unbounded chain of function
  binders. Unrestricted termination remains **open**.
