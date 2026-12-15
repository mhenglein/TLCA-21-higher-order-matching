# Typed operations and their observations

[Code.valid](AdvAcceptance.lean#L296) proves that the typed operations meet
the [control interface](AdvControl.lean#L44) and preserve the
[numerical invariant](guard.md). [win_accepted](AdvAcceptance.lean#L382)
checks that any common plan gives a closed lambda term with the desired
numerical answers. [accept_win](AdvAcceptance.lean#L396) recovers a
common plan provided the candidate satisfies the specified control
classification. [Control extraction](control.md) establishes it for
every closed candidate.

## The implementation

1. A [recipe](AdvRecipe.lean#L5) is a finite arithmetic expression.
   Its leaves are the input, one and two. It can multiply, call either
   register on a vector of expressions and call a child at a colour
   pair. The same recipe has three interpretations. On [three levels](AdvRecipe.lean#L100)
   it gives precisely the [tested gates](gates.md). On
   [Church counters](AdvRecipe.lean#L198) it realizes those levels on
   positive inputs. On [terms](AdvCode.lean#L133) it evaluates to
   the counter interpretation.
2. The [answer](AdvSyntaxWalk.lean#L30) tests both registers at all ones and
   the child at one pair on input one. The child's failure, zero or
   positive class is uniform over all its supplies, including pairs
   unused in the game. [step_view](AdvSyntaxWalk.lean#L149) checks that this
   sample suffices. The [register term](AdvCode.lean#L133) computes
   a masked product. Both types of values use [the wrapper](AdvCode.lean#L66).
3. A [step](AdvSyntaxWalk.lean#L287) starts its nested calls at (g,g).
   It then visits every colour pair. An answer saved at a pair is
   available to the final recipe. The [engine](AdvSyntaxWalk.lean#L274) proves
   the two required equations. If the callback always sends a value
   to the supplied observer, every pair is filled. If the first call
   returns a fixed result independent of its observer, that result
   is already the result of the operation.
4. [Basis](AdvAcceptance.lean#L181) and [valid](AdvAcceptance.lean#L296) check the
   assumptions on these values after every slot renaming. This
   includes mapping two slots to the extra name g.

## The literal witness

A plan can mention g even though the unknown has no direct parameter
for g. The [witness](AdvAcceptance.lean#L125) starts with a dummy read.
Its callback keeps the first register, discards the second register
and the local observer, and runs the plan using the original observer.
Thus both the witness construction and the classification
allow a nonlocal exit.

The [plan term](AdvAcceptance.lean#L36) then uses only the stated registers
and instructions. On [all rows](AdvAcceptance.lean#L6), even unused game
profiles, its answer represents a positive number when given a positive
number. The [literal probes](AdvScore.lean#L52) and
[trial enumeration](AdvScore.lean#L116) check all initial assignments.

The [counter equivalence](AdvAcceptance.lean#L305) uses the KILL observation to
exclude uniform zero or failure. For the remaining positive case every
target is 1 or 2, so capping at 3 loses no information needed to compare
that numeral. [The observer proof](equation.md) recognizes precisely
the corresponding βη target.
