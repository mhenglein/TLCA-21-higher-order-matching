# Closed registers computed from earlier registers

**One intact register per step suffices. It can change at every step.**
This extends the obstruction to a write that computes new closed codes
from the registers it receives. Forwarding an older register as a new one
does not repair the direct plan protocol.

For example, begin with the word `aa` and a second word `b`. Append
the second to the first at each step, keeping the two initial a's.
Count a's until the first b. Shortening the first word to `a` at any
step changes the score. The four required names in the
[example](../../experiments/queue_five/cuts.py) are 0, 2, 4 and 6 in
succession. They never need to be remembered together.

## Precise class

Use the [one-atom setting and fixed target](proof.md#statement).
For each input allow finitely many row interpretations, operations,
and answer types. Allow finitely many inhabited register types, each
of order at most three. All are effective finite syntax. A positive witness can be a finite plan
of unbounded size. At a node it uses an operation parameter on a list
of register variables in scope, followed by zero or more children.
Each child abstracts a list of fresh registers over its subplan.
All older names stay in scope. Any in-scope register of the right
type can be used, any number of times. The leading parameters provide
the initial registers and operations. The same plan is used on every
row. The order-seven grammar is a special case apart from register order.

An interpretation supplies closed pure initial registers and operation
terms. After binding the input registers r and children h, an operation
can be any pure typed expression using r and expressions of the form

```text
hᵢ (E₁ r) ... (Eₖ r)
```

Here k is the entire new register list at that child, possibly empty.
Each E is a closed pure typed term, possibly different at every call.
In particular it can return an input register, combine several, or
ignore them. It cannot rely on an answer of a child or a local open
variable. Occurrences can be copied, discarded, or absent. The child
**result** can have any type and be called on further arguments.
Those calls may use other results, earlier values or local variables.
The top-level score can be any pure term of type C built using the
results of finitely many such rows on the shared unknown. No condition
on the output at an individual row is imposed.

The conclusion is the same as in [the finite search](proof.md#statement).
For a computable controller translation, a pure solution of this form
on every yes instance and no pure solution on any no instance would
contradict the [local diagonal](proof.md#5-consequence-for-queue-compilers).

## Proof

Distinguish each binder of the original plan. Temporarily annotate
individual register **uses** as raw or shortened. Initially all are
raw. A shortened use of a register with closed value c stands for
the closed code c° from [§1](proof.md#1-read-only-the-first-visit-to-each-argument).
These annotations are part of the proof. The candidate gets no extra
operation. The syntax implementing them is given below.

### Expose a single subtree

Fix a plan node v. In each row expand the ancestors of v, stopping
before v. In a tree with siblings, the siblings outside v may be
expanded fully. Each path to v starts at closed initial values. At
an ancestor the direct arguments are closed values, possibly already
shortened. Each list of new values is computed from these alone.
Thus for **every** copy of v we have a fixed closed assignment to
all registers entering v. It is independent of how we annotate the
remaining uses inside v. This holds even if the final score erases
one call depending on another. We can expand before evaluating the
score. The expansion is finite by descent in the plan.

Allow the following operation on the incoming raw names. For each
name independently, shorten its raw uses in the whole subtree or keep
them. The resulting score is one typed context of independent closed
arguments, one argument per copy and per incoming raw name. To see
this, give each such name at that copy a fresh placeholder. Substitute
the chosen code for the placeholder at the end. Use sites already
shortened outside this choice have fixed closed inputs at the cut.
In the top-down order below a previously shortened incoming name has
**no** raw use in this subtree. Within the subtree, any new values
are computed by ordinary term application to the placeholders and
earlier results. Their dependency belongs to the context. No further
shortening of newly bound names inside the subtree has taken place yet.

### Process nodes from the root down

At v, group those placeholders by original incoming register name.
Apply [the one-site lemma](Closed.lean#L247) to the **entire score**.
If it gives two, we may shorten the incoming raw names, with at most
one exception across all copies of v. The score still gives two.
Record the changes at their uses. Move to the children. At each
later node the same argument applies with the new prefix. Sibling
subtrees already treated cannot use a register bound inside this one.
A past choice is never reversed. Earlier decisions affect all uses
of an incoming name within a descendant uniformly, as required above.

By induction, at the end **at most one free register name has any raw
use anywhere in each subplan**. A child might retain that same name
or a fresh one. In contrast, a single application of the lemma to
every register ever computed would be invalid. Some of those registers
depend on others.

### Compile and decide

At each register binder, including the initial ones, emit a finite
case distinction as in [§3](proof.md#3-compile-once-at-the-original-binders).
Use the corresponding closed representative at the shortened uses
in that branch. Leave raw uses as references to the bound variable.
Do this even for a register that has both kinds of uses. The resulting
term is finite, typed and pure. Given actual closed supplies, the tests
select exactly the specified representatives. Induction down the plan
now proves the instruction semantics by conversion. Each child is
needed only at the specified closed calls, so congruence suffices even
for arbitrary treatment of a functional answer. The compiled term
therefore solves the original equation.

The finite decisions can duplicate the rest of the plan but reference
only the current argument. Their branch choices are part of syntax.
At a compiled subplan the only old free registers left in its body
are the raw ones, at most one. In the surrounding block of new binders
we may additionally count all names in that block and its finite
decision templates. Count the fixed global operations separately.
A computable loose bound is the number of global parameters plus
one plus the largest total number of local binders in any single
node template, including its incoming register tests, representatives
and answer expansions. Treat child bodies as holes. Different children
cannot collectively need two old raw names entering the parent,
by the invariant on the whole parent subplan. At a hole the same
bound applies again. The initial block can be counted as an extra
node. All types are subtypes of the original plan types.

Apply [finite saturation](proof.md#finite-saturation) with that bound.
Equivalently, allow a finite grammar that chooses closed representatives
freely and passes at most one older raw name from a parent to a child.
The larger search need not verify the original decisions. Every term
found must still solve the actual equation, and the construction
proves that at least one is found on every promised positive input.

## Limit

The proof uses the ability to substitute a subtree into a fixed
context of closed inputs at its boundary. If the same child is used
to compute an input to another call of itself, those incoming
values can change when the subtree changes. If an input term refers
to a locally bound answer variable, it may not be a closed tree at
all. Neither situation is settled by the argument. A syntactic
occurrence of either is insufficient evidence of an escape if it
can be reduced away.
