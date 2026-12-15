# One occurrence with arbitrary rigid inputs

**Decidable through order six.** [Rigid.solve_iff](RigidSix.lean#L61)
uses only two hypotheses. There is one unknown of order at most six,
and its count in the long normal form of the left side is exactly one.
The equation can contain any rigid constants, including constants whose
order is higher than six. Atoms have order one. The closed target and
the set of atoms can vary. Neither input subterm orders nor witness
subterm orders are bounded. The [open](RigidSix.lean#L70) and
[both-count](RigidSix.lean#L73) statements follow as corollaries.

## Algorithm

Let H be the number of variable and constant occurrences in the long
target. Let L be the largest arity of a subtype of the unknown or an
input constant. Use [the finite search](../../../formal/Search.lean#L76)
at the height [computed by Ground.limit](../../../formal/Refold.lean#L98)
with a budget of (2H + 1)L function binders per branch. This is a total
Boolean function of the typed syntax. Its correctness on the promise
does not require computing a cheapest solution or the support of a term.

The [ordinary proof](../six/argument.md) gives the argument and the
[initial plan](route.md) records the risks. These files extend the pure
proof without changing its statements.

1. [RigidMinimum](RigidMinimum.lean) preserves the finite input alphabet
   and ground spares. Given any successful body at a fixed tuple,
   minimize the price among all bodies with the same answer. This gives
   a beta-normal body whose parameter occurrences lie at no more than H argument depths.
   Closing a supplied term replaces only the external variables. Its
   rigid symbols and locally bound variables are kept.
2. [RigidEta](RigidEta.lean) expands that body to long form without
   losing the depth bound. Weakening and fresh variables preserve the
   level cutoff that distinguishes old parameters from new binders.
3. [RigidCut](RigidCut.lean) applies the existing [pruning
   lemma](../../../formal/Prune.lean) to the open body evaluated at
   its actual tuple. A suitable common cut k ≤ H preserves the answer.
   A surviving rigid head spends one rigid layer. An original parameter
   head can spend one retained depth. Any other nonrigid head has order
   at most three, hence adds only ground binders in its arguments.
4. [RigidPoint](RigidPoint.lean) adds up to L binders for closing the
   initial parameters. [RigidPath](RigidPath.lean) carries the resulting
   bound from the isolated experiment to the full equation. Each sibling
   of the occurrence is independent of the substitution, including
   siblings under high-order rigid heads.
5. [RigidSix](RigidSix.lean) starts with unrestricted solvability.
   The existing enumeration theorem supplies a long witness over the
   input symbols and ground spares. The preceding steps bound its
   expense, so [Ground.within](../../../formal/Expense.lean#L34)
   gives a bounded-height solution. Every search hit is checked by
   conversion. This proves both directions.

## Stronger occurrence lemma

[Sites.few_sites](RigidSites.lean#L152) also checks the stronger
claim from the [ordinary proof](../six/argument.md#2-a-small-number-of-parameter-occurrences).
For any typed tuple and body over the allowed signature there exists a
beta-normal body giving the same answer with at most as many **total
parameter occurrences** as there are heads of that long answer. There
is no order hypothesis. The statement is about a single observed tuple.
It does not bound all solutions or simultaneous tests.

Number the original parameter occurrences from left to right. Below
a lambda, fresh locals have level at least the size of the original
context. In an application, start the argument after all parameter
sites of the function. Simultaneous support permits a list of retained
indices of length at most the answer's head count. Every missing site
would lower the minimum price. Thus the list contains the whole interval
of indices, even though it need not be sorted or free of repetitions.
The solver itself uses only the depth version.

## Checks

[RigidChecks](RigidChecks.lean) tests an unknown of order six against
a target of type order three with a rigid constant of order eight.
One solution passes the supplied argument under the constructor.
Changing the input to ignore the outer function makes matching
impossible, as the target distinguishes two constant functions.
A third test puts the unknown below the constructor and a bound
variable of order six. The exact verdicts follow by proof. These
tests do not run the full enumeration.

See [the two independent build scopes](../boundary/README.md#checks)
for source hashes, axiom checks, fresh replay and second-kernel checks.
