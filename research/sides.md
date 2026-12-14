# Separating arguments by result atom

[Guard](../formal/SideBudget.lean) · [Decision](../formal/SideDecision.lean) · [All tests at once](../formal/SideSuite.lean) · [Order seven](../formal/SidePair.lean)

**Checked fragment at unbounded order.** Suppose the following condition holds on variable heads in candidate long answers. For each head of order greater than three returning atom o, at most one argument returns o. If present, that argument has type

```text
K = (o → o)ᵏ → o       k ≥ 0
```

The exponent denotes a list of k inputs. The other arguments can have arbitrarily high order and can depend on locally bound variables. They return other atoms. The condition applies recursively to the variables introduced in arguments. It does not constrain the number of atoms, reentry, the order of the target, or the number of unknowns.

[Side.guard](../formal/SideBudget.lean) checks the types alone. Open each unknown as a long term. Check each resulting parameter as a possible head, then open its arguments as long terms and repeat. The [recursive check](../formal/SideTypes.lean) also checks suffixes of head types. Rigid constants in **both** input terms are available for use as heads. [Check their arguments](../formal/SideClass.lean) in the same way, skipping the condition on the constants themselves. Ground spares are allowed.

Under this guard Lean proves the following results.

* [Side.solve_iff](../formal/SideDecision.lean) gives a total Boolean decision on the fragment, by a computable bound on the number of restarts in the [visit argument](visits.md). The combined partial procedure `answer?` retains all answers from [StretchOps](stretch-operations.md). The bounds grow very quickly.
* [Side.simultaneous](../formal/SideUniform.lean) works for an open ground term and any frame, with explicit scope, alphabet and table size hypotheses. It produces one long replacement preserving all positive observations on all syntactic assignments. [Side.whole](../formal/SideWhole.lean) gives the corresponding positive relation for a closed component at its full type.
* [Side.every](../formal/SideSuite.lean) gives one replacement of bounded function-binder depth for **every** probe of the original closed component whose context length is below the target frame limit and whose normal result is a target subterm. It does not require a list of bounded length, or any agreement on first visits. Thus `Positive.SuiteBound` holds. By [the earlier reduction](../formal/InterpolationBound.lean) every solvable input passing the guard has a long solution within the computed function-binder depth.

## Why a change of result atom helps

Minimize the number of variable and constant occurrences. Break ties by minimizing the number of variables plus the number of constants with nonzero serial. This second measure [strictly decreases](../formal/SideSpare.lean) when an argument different from its canonical spare is replaced by the spare at equal head count. A spare abstracts all arguments and returns constant zero at the result atom. For a successful list, minimize among bodies matching the outputs by conversion. At every subterm, a [strict decrease preserving all positive observations](../formal/SideLeast.lean) would contradict the choice.

Consider a ground call to a variable returning o. Keep the argument returning o if present, and [replace the other arguments](../formal/SideShrink.lean) by spares. A single such edit can change the result. The point is to count how many individual edits can do so, including edits at nested calls.

Use one family of evaluations with an original mode and one mode per proposed edit. At ground type the safety property bounds the number of modes giving a changed readback by the number of heads in the original readback. At arrows it quantifies over safe families of arguments. For the new edit at index n, [compare](../formal/SideCompare.lean) a safe family to a proposed value at n. At atom o require safety also after the change. At another atom require nothing further. At an arrow require related results on related inputs.

1. If the result atom differs from o, any replacement value is admissible by induction down the result type.
2. At a type built entirely from o, [comparison is equivalent](../formal/SidePure.lean) to safety before and after the change. In particular an arbitrary safe family can be kept unchanged. This covers K, including when its value depends on varying local functions.
3. A fixed syntactic supply for the head respects comparison by induction on its term. This uses the spare unit in the readback estimate at a rigid head. Thus the [patched call](../formal/SideTrace.lean) adds one possible edit to those already proposed inside its arguments. For a rigid constant head, [cut the whole call](../formal/SideAlter.lean) to a spare instead.

For each trial the [exception list](../formal/SideCharge.lean) has length at most the output head count. This is a family of **individual** changes. No argument here assumes that making all the changes together is safe.

## How many times to start again

Take a path attaining the maximum number of nested function binders. Let M bound every leading block of function binders and the frame table sizes at all needed types. Stop recording when the remaining depth is at most M. [At each ground call](../formal/SidePath.lean) choose an argument attaining the maximum.

* With a head of order at most three, entering the argument introduces only ground binders.
* At a higher-order variable with all its other arguments already spares, only K can attain depth greater than M. The head is still in scope from the beginning of this stretch. Only variables of order at most two can have been introduced along it. The fixed part including all the spares [lifts to the earlier context](../formal/SideSlot.lean). The call therefore pays for entry into K by a visit mark.
* Charge every remaining high call. It admits one strict edit as above. Record the order of its head and [start again](../formal/SidePhase.lean) after crossing the leading lambdas of the selected argument, at its ground body, with the new variables in scope.

Fix r > 3. Stop before the first charge of order greater than r. Up to that point newly bound variables have order less than r. The supplies for heads of order r remain fixed, even though many intervening values vary. This gives [one edit per charge of order r](../formal/SideWalk.lean) within that prefix. Use the [local sample](../formal/VisitKeep.lean) that leaves ground variables formal. With z function variables in scope and H the largest head count in the frame pool, a strictly cheaper change outside all exception lists would contradict minimality. Hence the [prefix count](../formal/SideLocal.lean) is at most P(z) below. By the visit estimate, the next starting context after one charge has at most B(z) function variables.

```text
P(z) = (M+1)^z H
B(z) = z + M + M (M+1)^z max(0, 2H−1)
```

[The same rule holds at each restart](../formal/SideRoute.lean). Let L(r,z) bound the list length when all recorded orders are at most r. Split at the highest order. There are at most P(z) occurrences of that order, separated by lower-order lists. [A computable overestimate](../formal/SideRank.lean) is

```text
L(0,z)      = P(z)
L(r+1,z)    = D(r,P(z),z)
D(r,0,z)    = L(r,z)
D(r,n+1,z)  = j + D(r,n,B^j(z))     where j = L(r,z)+1
```

Here B^j means j iterations. Take R to bound all orders in the type palette, at least one. [This gives L(R,z) restarts](../formal/SideBound.lean). The existing [visit estimate](../formal/VisitRestart.lean) then bounds z plus the remaining function-binder depth by B iterated L(R,z)+1 times on z. This counts unused functions too.

The [decision](../formal/SideDecision.lean) uses the maximum restart allowance over unknowns in the existing search. For the [direct simultaneous theorem](../formal/SideUniform.lean), minimize among all terms preserving the original positive theory, using transitivity. That argument needs no ordered groups. [Scale the bound](../formal/SideScale.lean) for the chosen frame and put the leading lambdas back. To include every target-subterm probe, increase the frame limit by the binder depth of the target. This leaves room to read a result that itself contains lambdas even at the last allowed starting level.

## Checks and limit

Use atoms A and B, D = A → A, R = D → A and H = R → A. Define

```text
T₀     = H
Tₙ₊₁   = R → (Tₙ → B) → A
Xₙ     = Tₙ → (A → B) → A → A
```

[Lean checks](../formal/SideExamples.lean) the type condition on Xₙ of order 2n+5. At X₁ consider three calls to the same unknown X. Abstract F : B → A, G : A → B and x,w : A over both sides. Package the three outputs with a rigid binary constant. With I the identity, the [two equations](../formal/SidePair.lean) ask for

```text
                                       yes          no
X (λk s. k (λu. F (s (λ_. w)))) G x    F (G w)      F (G w)
X (λk s. k I)                   G x    x            x
X (λk s. k (λz. k I))           G x    x            w
```

The positive witness is λy g z. y (λh. h z) (λp. g (p (λ_. z))). The negative equation is impossible by interpreting the package as right projection over Booleans. The final call is independent of w. Both examples fail the listed earlier guards, including flat common completion and the one-operation guard. This compares guards only. Lean proves the verdicts without evaluating the enormous searches.

The guard also passes the [growing-width and reentry checks](../formal/SideExamples.lean). It rejects the two audited types of orders seven and nine and the one-atom type with two callbacks each receiving two unary operations. At one atom its high variable heads are already single relays.

**Open.** With two arguments returning the same atom, the other argument can depend on an intervening function. Keeping it may prevent a mark, and erasing it need not be a safe change. Can one count such dependencies in a minimum, or change the enclosing calls together? Unrestricted termination remains open.
