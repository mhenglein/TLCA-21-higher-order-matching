# Typed operations and their observations

[Code.valid](AdvValid.lean) proves that the typed operations meet
the [control interface](AdvProtocol.lean) and preserve the
[numerical invariant](guard.md). [win_accepted](AdvAcceptancePlan.lean)
checks that any common plan gives a closed lambda term with the desired
numerical answers. [accept_win](AdvAcceptancePlan.lean) recovers a
common plan provided the candidate satisfies the specified control
classification. [Control extraction](control.md) establishes it for
every closed candidate.

## The implementation

1. A [recipe](AdvRecipe.lean) is a finite arithmetic expression.
   Its leaves are the input, one and two. It can multiply, call either
   register on a vector of expressions and call a child at a colour
   pair. The same recipe has three interpretations. On [three levels](AdvRecipeLevels.lean)
   it gives precisely the [tested gates](gates.md). On
   [Church counters](AdvRecipeCounts.lean) it realizes those levels on
   positive inputs. On [terms](AdvSyntaxRecipe.lean) it evaluates to
   the counter interpretation.
2. The [answer](AdvAnswer.lean) tests both registers at all ones and
   the child at one pair on input one. The child's failure, zero or
   positive class is uniform over all its supplies, including pairs
   unused in the game. [step_view](AdvAnswerView.lean) checks that this
   sample suffices. The [register term](AdvSyntaxRecipe.lean) computes
   a masked product. Both types of values use [the wrapper](AdvSyntaxBox.lean).
3. A [step](AdvSyntaxWalk.lean) starts its nested calls at (g,g).
   It then visits every colour pair. An answer saved at a pair is
   available to the final recipe. The [engine](AdvEngine.lean) proves
   the two required equations. If the callback always sends a value
   to the supplied observer, every pair is filled. If the first call
   returns a fixed result independent of its observer, that result
   is already the result of the operation.
4. [Basis](AdvBasis.lean) and [valid](AdvValid.lean) check the
   assumptions on these values after every slot renaming. This
   includes mapping two slots to the extra name g.

## The literal witness

A plan can mention g even though the unknown has no direct parameter
for g. The [witness](AdvPlanExit.lean) starts with a dummy read.
Its callback keeps the first register, discards the second register
and the local observer, and runs the plan using the original observer.
Thus both the witness construction and the classification
allow a nonlocal exit.

The [plan term](AdvPlanTerm.lean) then uses only the stated registers
and instructions. On [all rows](AdvPlanWire.lean), even unused game
profiles, its answer represents a positive number when given a positive
number. The [literal probes](AdvPlanPass.lean) and
[trial enumeration](AdvTrials.lean) check all initial assignments.

The [counter equivalence](AdvAcceptance.lean) uses the KILL observation to
exclude uniform zero or failure. For the remaining positive case every
target is 1 or 2, so capping at 3 loses no information needed to compare
that numeral. [The observer proof](equation.md) recognizes precisely
the corresponding βη target.
