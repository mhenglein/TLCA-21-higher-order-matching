# One term for every leaf test on a bounded list

**Lean result, 14 December 2026.** Suppose a column passes the row
search at budget k. On any list of at most k inside calls testing
individual leaves, one ordinary term gives **exactly** its answers.
Different rows can ask for different leaves. This holds at every type
order, with any number of base types. It leaves the general stopping
problem open.

## Statement

Work in one finite frame F with alphabet K. Fix budgets 3 ≤ d ≤ k.
Every assignment of the n original rows takes values inside at d.
There is a long [row derivation](../formal/RowKripke.lean) at k
of a column v of type A over those assignments. In particular n ≤ k.
Each of the m ≤ k tests chooses

* one of the n rows, with repetitions allowed,
* a full list of semantic arguments inside at d and a valid readback
  slot, and
* one code with no proper parts, hence a variable or constant.

[Group.leaf_tests](../formal/GroupLeaf.lean) gives a single K-term
of type A in the original context. On every test, its result at the
chosen slot equals the chosen code if and only if v's result does.
The term can depend on the entire list. A miss excludes just that
one code. There is no requirement for the supplied arguments to
have terms, or for the tests to use one group or one slot.

For example, include all the successful leaf calls at comparison
budget d, over all n rows. At most n times the length of the finite
[query list](../formal/CallCount.lean) will be needed. Enlarge k to
fit them if v passes at every budget. This works simultaneously
over any grouping of the calls. In particular every unserviceable
list for the permanent column of a [failure](../formal/CallChild.lean)
contains a code with a proper part. This is [Group.nonleaf](../formal/GroupLeaf.lean).
The same holds for the individual demands obtained by expanding a
finite list of failing groups in that situation.

## The proof

The starting point is the stretching argument of
[§§24–28](../paper/paper.pdf#page=24), following
[Padovani](https://arxiv.org/abs/1210.3599). There the input to
the argument is an ordinary term. Here it is only a derivation in
which different lambda premises can have unrelated proofs. We
need an application rule that can use any one of these premises.

**1. A single observation.** At each row x choose one slot and
one leaf at a common atom i. Compare inside values at i by
implication of hits and ignore the other ground types. Extend
to functions by testing on common inside inputs. The
[comparison lemma](../formal/Group.lean) gives monotonicity on
all related inputs, including inputs with no syntax. For now
assume the hit is possible. A blank always supplies a miss.

**2. What a ground input can do.** Apply a fixed inside head
to ordinary expressions with finitely many holes of type i.
On varying the holes at one row, the hit is constant or copies
the hit of one hole. Indeed the [three-row test](../formal/NeutralChoice.lean)
closes both the hits and the misses under coordinatewise mixing.
Any change between two tapes has a step changing one position.
Mixing with these two adjacent tapes and using monotonicity
forces that position to determine the answer on every tape.
See [Group.select](../formal/GroupTest.lean).

**3. A relation under new binders.** Take any set S of Boolean
columns on the rows. A template is one expression built from
closed alphabet terms, application and finitely many ground
holes whose hit columns lie in S. A local expression also has
access to new variables. A column is good at i if its hits
belong to S, at any other atom unconditionally, and at arrows
if it maps every template to a good result.

Extend the rows by every inside assignment e of the new
variables. For each row x let Φₓ be a monotone predicate on
sets of assignments. Require the column

    x ↦ Φₓ({e | u(x,e) hits})

to lie in S whenever it does for every local expression u
with the original holes. These implications, for all Φ,
define membership of the hits of u in the extended relation.

An old good column stays good there. Test it to ground against
new templates. For a fixed Φ replace every new hole by one
old hole whose bit at x is Φₓ of the set of assignments making
that hole hit. The new relation makes each replacement legal.
The old output then gives one legal ground hole, hence a local
expression. Step 2 makes the answer under Φ the same, since
for every monotone Φ and predicate p,

    Φ(e ↦ Φ(p)) = Φ(p).

This is [Group.lift](../formal/GroupLift.lean). Every new
variable is also good. In a test of that variable, allow each
hole to be a local expression. Replace them one at a time by
holes in the extended relation. The other inputs held fixed
give a monotone predicate at each step. See
[Group.many](../formal/GroupLocal.lean) and
[Group.generic](../formal/GroupMany.lean).

**4. Separation and application.** Let v be good at A. Suppose
each row has a monotone predicate on A and that the resulting
column belongs to S for every template of type A. It belongs
to S for v too. To see this, take all the direct arguments of
A as the new variables. Their orders are strictly smaller.
Using the application rule at those orders, apply the lifted
v to the new variables. To test the resulting body, extend
each original predicate upward from actual functions to sets
of assignments. A set passes if it contains all the hits of
some function that passes. This agrees on actual functions
by the comparison in step 1. Every local body abstracts to
a template by [ordinary combinators](../formal/GroupBind.lean).
Thus the extended predicate qualifies in step 3.
If the result atom differs from i, all values compare and a
spare suffices. See [Group.separate](../formal/GroupExtend.lean).

Apply separation to the predicate obtained by feeding an
argument to a good function and testing its result down to
ground on templates. The function accepts all templates by
definition. So it accepts all good arguments. This finishes
the induction on the order of A in [Group.applied](../formal/GroupApply.lean).

**5. The row proof.** Now take S to be the hit columns of
actual ground terms in the given context. A template has a
term equivalent in both directions of the comparison, by
substituting terms for its holes. Such columns are good
by induction on type. See [GroupTerms](../formal/GroupTerms.lean).
Induct on the bounded derivation, pulling back to the chosen
rows. Use step 4 at application. At a lambda, take just the
premise for the template being tested. The induction never
needs to hold the enlarged set of step 3 in the row budget.
This is [Group.cover](../formal/GroupCover.lean).

Finally, open the calls with their actual arguments as variables
and abstract the recovered term back. Tests for impossible leaves
can first be discarded and then restored as misses since both
outputs are inside. This handles even the empty list.

## What is left

Even for the test F a, a and a blank can both miss while
application of F distinguishes them. Tracking the hit only
at F a loses monotonicity. Adding the bit for a restores
information, but a hole may then have to meet different tests
under different local assignments. The stretching equality for
one predicate does not supply one term meeting both. In particular
a failure having a nonleaf member gives no descent until we know
how to retain the other calls while handling the proper part.
That simultaneous step is open.

## One fixed gap with all leaves in agreement

[GroupAll](../formal/GroupAll.lean) lists every row, every
query in the finite frame and every code in the pool. Filter to
valid queries and leaf codes. The length before filtering is an
explicit sufficient budget for the list, provided it is also at
least d and holds the original grid.

At a closed unknown A use one row. Take the maximum of 3 and the
unfiltered lengths for all unknowns. Write k for this number.
[Group.simultaneous](../formal/GroupSolve.lean) replaces every
tuple retained at k by one tuple of ordinary closed terms of the
allowed alphabet agreeing at **all** leaf tests at d = 3. The
same terms work for every d ≥ 3 because validity decreases.

Call a tuple stable if every tuple retained at k with these leaf
answers reads the target. If some tuple retained at k reads the
target, it suffices that some retained tuple is stable. This is
the hypothesis of [Group.exact_budget](../formal/GroupSolve.lean)
and of the conditional decision using the search of §152.
For example a retained tuple reading the target is stable if every
one of its successful calls selected by [RootBit.Down](../formal/RootBit.lean)
at d = 3 returns a leaf. This gives a logical sufficient condition.
The code does not compute the stability hypothesis.

More generally, suppose [the stopping condition](../formal/LimitTest.lean)
fails. [Group.residual](../formal/GroupResidual.lean) fixes an
unnamed component v, **one closed term** with the same leaves as
v, a valid call and a tester. The latter two work at every d ≥ 2.
The tester turns the call's success into the original target test.
The call succeeds on v and loses on the term. Its code must have
a proper part. The choice of call can depend on the term. The
tester is semantic and need not have a term.

## Why stability alone cannot suffice in general

Let o be a ground type, a a rigid constant at o of serial 1,
I the identity at any type A, and X the only unknown, of type
(A → A) → (o → o) → o. Consider

    λf. X I f  =  λf. f a

The answer λx f. f a works. At **every** k ≥ 3, each retained
function v has a retained partner

    w = λx f. v x (λy. f (f y)).

The partners agree on every leaf at d = 3. An inside unary
function acts monotonically on each such bit, so its second
iterate gives the same bit as its first. This argument includes
variable leaves. See [GroupRepeat](../formal/GroupRepeat.lean).

Yet w always fails the displayed equation. At its test the argument
f is the reflected variable. Two applications give the blank on
every input, because no double application occurs in the target's
pool. This blank function also has the closed term λy. spare.
So v applied to I and that function is a retained closed ground
value. The alphabet has only ground constants. Its derivation
can only return such a constant, which cannot print f a. See
[Group.spoiled and Group.not_enough](../formal/GroupReject.lean).
The extra parameter only changes the order. This example defeats
stability even on a solvable problem. It leaves open the choice
of a better term among the ones with the right leaves.
