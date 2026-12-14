# One callback with several operations

**Lean result.** [Loft.auto](../formal/LoftDecision.lean) decides positive matching at any target height under the following type check. Use order one for atoms. In long answers every variable head of order above three must take **one** argument, as in `y W`. For some atom o its type is

```text
y : K → o
K = S₁ → … → Sₘ → o
Sᵢ = any atom, or (a₁ → … → aᵣ → o) → o
```

Every aⱼ is an atom. The sorts and lengths can differ between operations. Zero lengths are allowed. The [check](../formal/LoftRankTypes.lean) starts at the parameters of each unknown and under each constant's arguments in the problem alphabet. It checks newly bound variables recursively. Constants need no head test. The [order consequences](../formal/LoftRange.lean) are at most six for unknowns and seven for constants. The dispatcher also retains [the earlier decisions](../formal/SideDecision.lean). [General termination is impossible](scans/README.md).

## How to remove layers

Work first with arbitrary long terms of ground result. On one path select n applications of the indicated shape whose variable heads were in scope at the start. They may have different types and different suppliers. There is no restriction on the gaps, on how many times each call runs or on the syntax in its callback. For a list of open substitutions, write hᵢ for the number of heads of the i-th normal output, including leaves. [Loft.replace](../formal/LoftCap.lean) preserves every output with one term over the same allowed alphabet, saving at least

```text
n − Σᵢ (3hᵢ − 1)
```

heads. Thus n is bounded by that sum in a minimum.

**Erase the suppliers' rigid heads.** Label selected occurrences by their argument depth. Fix one trial. Choose a marker d fresh for the output. At disabled labels replace each supplied term's free variables and constants by functions returning d, retaining internally bound variables. [Protect at most h labels](../formal/LoftProtect.lean) to preserve the full output. The proof lifts preservation for all masks containing one list of labels through renamings and applications. A surviving rigid head can pay for one extra label.

**Reduce the erased suppliers to unary operations.** Every erased term is [shaded](../formal/LoftVoid.lean). At ground type this means that the normal form contains d. At arrows it means taking shaded arguments to shaded results, also after renaming. If applying an erased supplier to W gives a clean result, W cannot be shaded. This last fact permits an exact [round trip](../formal/LoftRoundTrip.lean) through a callback taking only unary operations.

For one operation a receiving f, the outward conversion uses `λf. p (f d … d)` with p unary. It also fills ordinary ground slots with d. The return conversion supplies `λx. a (λu₁ … uᵣ. x)` for p and ignores the original ground slots. Thus a receives a function with **no dependence on its private inputs**.

Why is that legitimate? Non-shading witnesses one assignment of shaded inputs giving a clean result, possibly after extending the context. In a long normal form, a rigid head in this evaluation requires every argument to be clean. A shaded ground input cannot be at the head. At a shaded operation a the operand f cannot itself be shaded. Enter its lambdas with further shaded ground inputs and repeat. [The comparison](../formal/LoftTested.lean) follows that one test alongside the original and converted terms. The ground-input restriction is used at this step. The comparison holds for all ordinary arguments of the two terms, beyond the one test.

[Below](../formal/LoftBelow.lean) means preserving a clean result from left to right and lifts through arrows. Conversion and erasure are always below the originals. On shaded suppliers the converted supplier also lies [above](../formal/LoftProxy.lean) the original. So the first pass can use converted suppliers at the erased sites without changing the clean output.

**Disable the unary suppliers.** The new [host variables](../formal/LoftBoard.lean) have the types of [unary relays](relay.md). They occur at the original argument depths. [Fewer than 2h further labels](../formal/LoftSupport.lean) suffice. Turning an unprotected host off supplies the identity for every p, which [amounts to running](../formal/LoftPlug.lean) W on `λf. f d … d` and ground markers. Restore the original suppliers wherever the final mask is on and replace the markers by legal ground spares elsewhere. The one-way comparison suffices here because the output is clean.

Take the union over trials. The selected applications have distinct depths. Running W on these defaults [costs no more heads than W](../formal/LoftSmall.lean), even if operand types are arbitrary. [Counting the savings](../formal/LoftPlan.lean) also handles nested calls disappearing inside an erased subterm. This gives the stated estimate.

## From one path to one solution

[Choose a minimum](../formal/LoftRankBound.lean) for the successful observations in a finite frame, breaking ties by the number of variable and nonzero constant heads. Follow a path of maximum cost in enclosing function binders. Each head of order above three encountered before stopping contributes its order to a list. For each suffix starting at a ground subterm with z function variables in scope, count the entries of rank r up to the first entry greater than r. Every variable counted here was [in scope at the start](../formal/LoftRankSplit.lean). A smaller or equal rank cannot have introduced a binder of rank r.

Use [one sample per needed function assignment](visits.md) at that subterm. With M the [type scale](../formal/SideScale.lean) and H the largest pool head count, the sum of sample output sizes is at most `(M+1)^z H`. The path bound charges at most three times this amount for variable heads. The [literal edits](sides.md) charge one more copy for constants. Each high step adds at most M function binders. Thus use

```text
P(z) = 4 (M+1)^z H
B(z) = z + M
width per component = z₀ + M · rankBound(P, B, R, z₀)
```

Here z₀ counts function parameters, R bounds the ranks in the palette and [rankBound](../formal/SideRank.lean) recurses on R, splitting at maximum entries. [Loft.whole](../formal/LoftDecision.lean) uses the largest component allowance. [Loft.every](../formal/LoftSuite.lean) also supplies one replacement for all probes below the context limit giving target subterms, using the expanded frame to accommodate the last binders.

## Tests and limit

* [Both verdicts at order six](../formal/LoftPair.lean) use two operations taking binary functions over different sorts and a ground slot. One supplier calls its callback again within its first operation. The witness passes a private input of the first operation through the second. In the negative case the second output must depend on an unavailable variable. Lean proves both verdicts by correctness, without evaluating the large width search. Both equations fail the six indicated earlier guards.
* [Growing width and reentry](../formal/LoftExamples.lean) pass. The bound is at least n+1 on the n-th growing example. The actual unknown types of both numerical audit examples fail this guard.
* [The order-seven control](../formal/LoftLimit.lean) takes `D = o → o`, `J = D → o`, `K = (J → o) → o`. For `y = λw. w (λf. f (λx. x))` and `W = λa. a (λg. g c)`, y W returns c while the converted supplier returns the marker. The shaded operation can pass a function that acts on its input. The proof above cannot discard it.

**Next question.** Can a minimum be shortened by changing a whole segment when several such operations act on a private function? A bound for arbitrary masks would be stronger than necessary.
