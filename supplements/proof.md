# When pairwise answers do not combine

[Source](CloudPilot21.lean) · [Project](../README.md)

From the repository root run `python3 -I supplements/replay.py` with Python 3.11 or newer and the project’s pinned Lean toolchain on PATH. This independent check compiles the imported sources in a temporary directory, runs a fresh kernel replay and checks the dependencies of every declaration in the supplement. It leaves the main import list unchanged.

## Original research note

The original checks below describe the development layout. Use the command above for this edition.

Cloud trial 01, issue #1, base f036ab054d800bef9fb1f3ffcf64fff07b458dcb.
The checked statement is Matching.CloudPilot21.separation in
[CloudPilot21.lean](CloudPilot21.lean).

## Instance

Use the signature of Syntax.lean throughout, with a rigid constant for
every type and natural serial. Only these symbols occur in the instance
and witnesses, at one atom o.

    a = 0 : o
    F₁, F₂, F₃ = 1, 2, 3 : D = o → o
    B = 4 : o → o → o

The sets of symbols appearing in individual pairs vary. The allowed
signature stays fixed. Even restricting answers to the displayed symbols
gives the same decisions by the witnesses and the lower bound for the full signature.

Put R = D → o, H = R → o. The only unknown U has type Y = H → o
(order five with atom order one). All calls and packed equations have
result o. Use I = λv:o.v and K = λv:o.a.

    1    U (λk:R.F₁ (k I))   =   F₁ (F₁ a)
    2    U (λk:R.F₂ (k I))   =   F₂ (F₂ a)
    3    U (λk:R.F₃ (k K))   =   F₃ a

Pack two calls under B and three under B with a right nested B.
Rigid readback makes this conjunction. Live.narrow n on a closed long
answer requires every subterm, including partial applications, to have
at most n distinct free arrow variables. Count a surrounding binder
when used in that subterm. Ignore ground variables and constants.
Check the answer before applying it to the inputs.

## Witnesses and failure

    calls   width    U
    1,2       1      λx.x (λy.x (λz.a))
    1,3       1      λx.x (λy.y (F₁ a))
    2,3       1      λx.x (λy.y (F₂ a))
    1,2,3     2      λx.x (λy.y (x (λz.a)))

Here x:H and y,z:D. The first witness uses x twice at the same binder level.
In the middle two, x is absent below λy. For the triple, I passes
the second x call through and K discards it. These reductions and
the width upper bounds are checked by witnesses and accept.

Take groups {1,3} and {2,3} at n = 1. Both local answers have the
same syntax except for one rigid label and agree on call 3. Even the
remaining pair {1,2} passes. Thus pairwise feasibility and this
agreement do not imply feasibility of the union at the same width.
For a disjoint split take {1,2} and {3}, restricting the second
witness to call 3. Each two-call group requires varying outputs.

Why no alternative works at one (conflict and reject). A closed long
answer starts λx. Its ground body must be x (λy.t), since a rigid
head has a fixed root and the first two outputs have different roots.
Remove the outer unary constructors. On calls 1 and 2 the inner t
must return F₁ a and F₂ a with y = I in both. Hence x occurs free
in t by Recall.ignore. Call 3 needs a. An x head would return an
F₃ application. A rigid head yielding a would force t itself to be
a by Counting.const_only, contradicting call 1. Thus y heads t.
Both levels are free together in t, violating width one.

Live.exact_width transfers the argument to the Boolean decisions.
This is a proof for all closed long answers with arbitrary typed
constants. No depth cap, random seeds, finite enumeration or disputed
size estimate is involved. The minimum joint width is two. The instance
is solvable and says nothing about a general stopping bound.

## Prior checks and next question

The paper's “Two calls on different branches” includes outright
incompatibility. Its two-atom example in “Which negative certificates
are still missing?” varies a row budget. The cut examples with k I
show why inserting a whole answer can fail. E002 in research/INDEX.md
varies independent coordinates. E004 (Two.lean) already separates
widths one and two on two calls, and E007 (Family.lean) forces growing
width. Here each call has one higher-order argument and every
pair passes. The proof reuses their spine and dependence machinery.

Keeping only the first two tags fails as a counterexample because
the first witness ignores the supplied functions. Keeping a single
tag and the reset allows hard-coding the inner label. A next test for
a proposed merge rule is whether it checks the residual demands below
the shared y head. Here erasure on the overlap hides incompatible
rigid labels, and consulting x again costs the extra level.

## Replay scope

Use Lean 4.33.1 with warnings as errors. Build the transitive imports
of Depend in dependency order, Depend, then CloudPilot21, with objects
in a fresh LEAN_PATH. Run leanchecker --fresh -v CloudPilot21 there
with the pinned bin directory on PATH. Import CloudPilot21 and use
#check and #print axioms on Matching.CloudPilot21.{witnesses, accept,
conflict, reject, separation} individually. The first uses propext
and Quot.sound. The other four also use Classical.choice. The reviewer
read the construction and manually reduced the witnesses. The build
and kernel checks were run by the authoring session. Shared inventories
and production imports remain unchanged.
