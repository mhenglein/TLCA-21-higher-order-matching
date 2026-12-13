# What the matching proofs require from base types

See the [source register](sources.md) for editions. This is a partial proof audit. The Lean development checks the syntax, exercises a size-bound boundary case, and proves a different finite search theorem under an explicit condition. It has no formal theorem for Stirling's unrestricted unfolding.

## Equations and witnesses

**LMCS §§2-3.** Countably many typed variables and rigid constants. Each name has a unique type. Order counts atoms as 1. An input has one closed target and only term unknowns on the left. Its order is the maximum order of an unknown. We can also allow several equations with a shared substitution by using a new rigid head applied to the left terms on one side and to the right terms on the other. Its arguments may have different types. Rigidity and injectivity on long forms give the converse. If a new head can appear inside proposed solutions and the initial language forbids it, replace it there by a constant function returning a spare of its result sort, using the equality after decomposition.

Opening an arrow result is a separate operation. For f,g : A → B, apply both to a fresh c : A unavailable to solutions. If f c and g c agree, abstract over c and contract eta on each side. Conversely apply congruence. Iterate down the right spine. Freshness is essential. The Lean checker keeps arrow targets intact.

In LMCS Definition 2.3 the unknown heads all interpolation constraints. Padovani's reduction allows disequalities, while Schubert uses positive interpolation with an order increase. The later manuscript's Proposition 5 takes another route. For a ground equation v[x₁,...,xₖ] = u, use X (λx₁ ... xₖ.v) = u and restrict witnesses to λz.z t₁ ... tₖ with every tᵢ closed and independent of z. One outer beta step followed by the k applications gives the original simultaneous substitution. [Interpolation.lean](../formal/Interpolation.lean) proves the two directions and also leaves arrow results intact. Dropping that restriction would admit λz.u, which ignores the left term. This is why a bound on unrestricted interpolation witnesses by itself cannot finish that version of the reduction.

## Where a sort can matter

| Source step | Required check for many atoms | Evidence here |
| --- | --- | --- |
| LMCS §§2-3, long forms, ground closure, left subterms and forbidden constants | Keep the full type of a binder when introducing a test symbol. A spine ends at a named atom. Width and order still depend only on the arrows. The syntax and input-generated subtype sets are finite. | Typed syntax, normalizer, `finish`, `palette_closed`. No Lean implementation of game closures. |
| §§4-5, play and right-invariant intervals | Compare a candidate head to a right head at the same atom. A binding jump goes to the actual argument of that type. An ordinary lambda enters its body at its result atom. Descending past a rigid constructor can select an argument with a different result atom. With bound targets, the fresh tests representing such heads count as rigid. | The long manuscript §6.5 states this invariant and Figure 16 handles bound targets. The correspondence between arbitrary plays and beta reduction is still unformalized here. |
| Remark 5.1, T1 in §7, extraction after Definition 9.9 | A dead ground subtree must receive a spare at its own atom. For dual constraints the spare must be fresh relative to all right terms. | `small_alphabet` proves the positive-equation variant, preserving input constants on both sides. Serial 0 is harmless there. No disequality claim. |
| §§6-8, T2 and omitting a path | The inserted body must have the atom expected at the old root. It must not depend on removed binders. Equality of unlabelled shapes cannot imply either fact. An invariant right term fixes the atom along the relevant successful interval. | The long manuscript imposes a common result atom. The local model proof checks typing via indices rather than implementing T2. |
| §9, copying and extracting | Preserve each copied binder, argument type and result atom. Shared leaves require compatible rooted subterms. Count discarded and excluded families and prove a bound after the last permitted unfolding. | Still a mathematical verification obligation for the game route. |
| Long manuscript Theorem 37 and §6.5 | The restricted proof uses one base type and a binder-free goal. It counts changes of atom along a play by the goal depth, requires same-result paths in deletion and unfolding, and proposes replacing the goal size by its square. | A play bound is not yet a proved bound on all paths after merging and unfolding. The transfer, including the canonical witness restriction, remains to be checked. |

The word *atoms* in LMCS Definition 3.8 and Remark 9.8 refers to ground constants as targets or an extension of that game case. It does not establish generality in the number of base sorts.

## Boundary test for the 2009 numerical formula

Take a single atom o, an unknown X : (o → o) → o and the **closed-target** equation

    λz:o. X (λ_:o. z) = λz:o. z.

The witness λg. g d works for any spare d : o. Opening the goal with a new forbidden c : o gives X (λ_.c) = c. There is one right branch and one play. The right size δ from Definition 3.7 is 0. The order is 3. In Theorem 9.11 on p. 49, the multiplier of g(n) is p² δ N(n) + p − 1. At p = 1 and δ = 0 this gives zero, independent of N.

The size convention matters. Definition 7.9 counts simple tiles having atomic leaves along a longest branch. The witness has one, the head g with its dummy lambda over the argument. A long term λg.v with zero such tiles has no application in v. Its ground body can only be a constant, since g has function type. No legal constant is c. Thus the displayed zero cannot be used **unchanged for this opened problem with the external freshness restriction**. In Lean, `probe_yes`, `no_tiny` and `first_hit` prove the equivalent closed-target facts. Lean counts the initial lambda and terminal leaf too, so here its depths are 3 and 2. The tile-count comparison is on paper.

This is not a counterexample to ordinary Definition 2.3 with an available c. In that case λg.c is legal. The forbidden set of Definition 3.6 comes from binders of right terms and the external test from p. 3 needs separate handling. It is also not a refutation of decidability or of Theorem 37. Fact 7.10 already gives a positive allowance in this example. The prose on p. 50 counts a term involving (δ + p)N(n). We do not silently substitute that expression for the printed bound. It would need a proof.

## Retractions and #17

For simple types ρ, τ, use two unknowns of types ρ → τ and τ → ρ and the equation λx.G (F x) = λx.x at ρ → ρ. The ambient finite parameter context is shared and existential. In one direction substitute the coder and decoder. In the other read them from the simultaneous substitution. Constants in the two witnesses can be regarded as extra free parameters of their declared types. Formally the Lean reduction `retract_iff` allows rigid constants and an ambient context. The additional pencil-and-paper translation to pure syntax replaces the finitely many rigid names used throughout the witnesses and a conversion derivation by distinct fresh variables in an extended context. Choose names avoiding all binders. Renaming, application, abstraction, beta and eta then remain valid, including freshness in eta. This does not produce closed combinators in the empty pure language.

Regnier and Urzyczyn prove an affine result for many atoms and prove mutual simple retraction implies isomorphism. Stirling's 2013 tableau handles the simple, non-affine decision problem separately. These are distinct from mutual polymorphic retraction in System F. In Regnier and Urzyczyn §1, an embedding of ∀b.(b → τ) into τ would combine with the reverse embedding, obtained by constant abstraction and instantiation at an inhabited type, to force an isomorphism under Conjecture 1.1. Their proposed obstruction concerns the recursive type μa.∀b.(b → a). Section 5 gives the more general Conjecture 5.4. TLCA #17 asks about defining recursive types in System F with beta-eta conversion. Simple matching supplies no quantifier rules, no resolution of that conjecture and no answer to #17.
