# What the matching proofs require from base types

[Read the audit (PDF)](../paper/audit.pdf) · [Edit the LaTeX](../paper/audit.tex)

See the [source register](sources.md) for editions. This is a partial proof audit. Lean checks two numerical counterexamples, a size-bound boundary case and a separate finite search theorem under an explicit condition. It has no formal theorem for Stirling’s unrestricted unfolding.

## The size bound itself

[The counterexample, §§9–12](../paper/audit.pdf#page=9) is independent of the arithmetic check below. Use one atom, two ordinary equations, two ground constants and an order-seven unknown. The unknown must give different answers on two functions that differ at one leaf of a finite decision tree. Choose that leaf outside every choice string obtainable from short terms. The proof counts short arguments with their outer values supplied. It allows calls back to the function being distinguished.

For five input bits the maximum subtype arity is seven. Theorem 9.11 allows 2^24 applied heads on a branch. The proof rules out every solution up to 2^28. All the terms exist as finite trees, although constructing the full input is impractical. The [small test](table_check.py) checks the lookup calculation and the parameter arithmetic. It does not check the full theorem. The [same construction under canonical packing](../paper/audit.pdf#page=12) rules out a fixed-order polynomial bound in arity as in Theorem 37. Without the canonical restriction one may return the entire fixed goal.

The number 3 × 2^24 is also too small for this example. [Page 48 of the article](https://lmcs.episciences.org/757/pdf#page=48) uses a separate restriction. It assumes that no nonconstant tile is x-special. The two plays for the first pair follow the same choices up to the differing input leaf. They cannot terminate at one common rigid head of the answer, since the goals differ. In moves A3 and C4 the lookups agree up to that leaf, where C1 ends play on a variable tile. By Definitions 8.13(4) and 9.1(2) the final stage then makes a nonconstant tile x-special. Footnote 3 discusses unfoldability even in the presence of such tiles. The comparison with the restricted estimate is numerical. The unrestricted Theorem 9.11 on page 49 is the claim tested here.

[A second family member](../paper/audit.pdf#page=13) has order nine at the same arity. Wrap every outer leaf and goal with a unary rigid symbol interpreted as the identity in the separating test. With p = δ = 2 the arithmetic in the two estimates agrees. The common number still fails, so one needs a different structural estimate.

## The formal counterexamples

[The final statements](../formal/StirlingBound.lean) use the source’s interpolation convention in Definition 2.3. There are two equations, one common unknown, closed long arguments and closed long goals. `SourceSolution` requires a closed long one-atom answer and β equality for both equations. The [forward reductions](../formal/StirlingBoundBeta.lean) prove existence in this sense. The [lower bounds](../formal/StirlingBoundLower.lean) cover the larger class using βη conversion and even permit additional typed rigid heads. Size is measured after taking long form. The proof gives no lower bound on a compressed or unnormalized expression.

[Definitions 3.6–3.8](https://lmcs.episciences.org/757/pdf#page=5) use the subtypes of the unknown and of goal subterms for arity. Right size counts each applied head once. There are no binders in the goals. The [parameter checks](../formal/StirlingBoundParameters.lean) give orders seven and nine, arity seven and right sizes zero and two. [The path measure](../formal/StirlingBoundSyntax.lean) counts one per descent into an argument. [Theorem `arena_size`](../formal/StirlingBoundGame.lean) proves that this agrees with the longest path of argument edges on the tree of saturated heads. In long form this is exactly the count of simple tiles with at least one atomic leaf in Definition 7.9, including dummy lambdas above ground arguments.

The [specialized game](../formal/StirlingBoundGame.lean) treats a finite play as a trace from either initial equation to a final state, in the sense of [Definition 4.3 and Figure 3](https://lmcs.episciences.org/757/pdf#page=9). It proves there are at most two such plays. [Termination for these two shapes](../formal/StirlingBoundTermination.lean) gives exactly two for every closed long candidate. A ground value supplied by C3 adds no new binding, even if the candidate variable has arguments. For the comparison with the article it is enough to read the rules directly. After choosing an equation, all moves are forced because every right subterm has at most one child, no forbidden constants occur and each lookup is single-valued. Thus the same upper bound holds regardless of termination. The [numerical proof](../formal/StirlingBoundArithmetic.lean) uses monotonicity for every play count at most two. At zero, natural subtraction can only enlarge an expression with a negative last factor. The final theorems `seven_any_count` and `nine_any_count` apply to every such count on the tree itself. Neither lower bound needs an exact play count.

The [audit](../paper/audit.pdf#page=14) explains the comparison with the paper and the extra labels allowed in the formal count. The source comparison is a mathematical argument. The formal proof does not establish a general game semantics, the witness width or the growing canonical family used for Theorem 37.

## Equations and witnesses

**LMCS §§2-3.** Countably many typed variables and rigid constants. Each name has a unique type. Order counts atoms as 1. An input has one closed target and only term unknowns on the left. Its order is the maximum order of an unknown. We can also allow several equations with a shared substitution by using a new rigid head applied to the left terms on one side and to the right terms on the other. Its arguments may have different types. Rigidity and injectivity on long forms give the converse. If a new head can appear inside proposed solutions and the initial language forbids it, replace it there by a constant function returning a spare of its result sort, using the equality after decomposition.

Opening an arrow result is a separate operation. For f,g : A → B, apply both to a fresh c : A unavailable to solutions. If f c and g c agree, abstract over c and contract eta on each side. Conversely apply congruence. Iterate down the right spine. Freshness is essential. The Lean checker keeps arrow targets intact.

In LMCS Definition 2.3 the unknown heads all interpolation constraints. Padovani's reduction allows disequalities, while Schubert uses positive interpolation with an order increase. The later manuscript's Proposition 5 takes another route. For a ground equation v[x₁,...,xₖ] = u, use X (λx₁ ... xₖ.v) = u and restrict witnesses to λz.z t₁ ... tₖ with every tᵢ closed and independent of z. One outer beta step followed by the k applications gives the original simultaneous substitution. [Interpolation.lean](../formal/Interpolation.lean) proves the two directions and also leaves arrow results intact. Dropping that restriction would admit λz.u, which ignores the left term. This is why a bound on unrestricted interpolation witnesses by itself cannot finish that version of the reduction.

## Where a sort can matter

| Source step | Required check for many atoms | Evidence here |
| --- | --- | --- |
| LMCS §§2-3, long forms, ground closure, left subterms and forbidden constants | Keep the full type of a binder when introducing a test symbol. A spine ends at a named atom. Width and order still depend only on the arrows. The syntax and input-generated subtype sets are finite. | Typed syntax, normalizer, `finish`, `palette_closed`. No Lean implementation of game closures. |
| §§4-5, play and right-invariant intervals | Compare a candidate head to a right head at the same atom. A binding jump goes to the actual argument of that type. An ordinary lambda enters its body at its result atom. Descending past a rigid constructor can select an argument with a different result atom. With bound targets, the fresh tests representing such heads count as rigid. | The long manuscript §6.5 states this invariant and Figure 16 handles bound targets. The correspondence between arbitrary plays and beta reduction is still unformalized here. |
| Remark 5.1, T1 in §7, extraction after Definition 9.9 | A dead ground subtree must receive a spare at its own atom. For dual constraints the spare must be fresh relative to all right terms. | `small_alphabet` proves the positive-equation variant, preserving input constants on both sides. Serial 0 is harmless there. [The fresh marker proof](../formal/TargetAlphabet.lean) restricts answers to symbols from the long target and a fresh serial at each atom. It can also replace the other symbols in the left term. [Remark 5.1](https://lmcs.episciences.org/757/pdf#page=18) credits Padovani. No disequality claim here. |
| §§6-8, T2 and omitting a path | The inserted body must have the atom expected at the old root. It must not depend on removed binders. Equality of unlabelled shapes cannot imply either fact. An invariant right term fixes the atom along the relevant successful interval. | The long manuscript imposes a common result atom. The local model proof checks typing via indices rather than implementing T2. |
| §9, copying and extracting | Preserve each copied binder, argument type and result atom. Shared leaves require compatible rooted subterms. Count discarded and excluded families and prove a bound after the last permitted unfolding. | Still a mathematical verification obligation for the game route. |
| Long manuscript Theorem 37 and §6.5 | The restricted proof uses one base type and a binder-free goal. It counts changes of atom along a play by the goal depth, requires same-result paths in deletion and unfolding, and proposes replacing the goal size by its square. | A play bound is not yet a proved bound on all paths after merging and unfolding. [A different proof](atoms.md) bounds changes on original simultaneous witnesses. Transfer through unfolding, including the canonical restriction, remains to be checked. |

The word *atoms* in LMCS Definition 3.8 and Remark 9.8 refers to ground constants as targets or an extension of that game case. It does not establish generality in the number of base sorts.

## A terminal change of atom in a canonical solution

In §6.5 the long manuscript relates changes in a play to changes on paths in a smallest solution. For the literal bound by goal depth, test a path ending in an unused argument. Let a and b be distinct, X : b → a and Y : b. Match X Y = c at atom a. Both unknowns occur in the left normal form. The associated interpolation equation is V (λx y. x y) = c, with canonical answer λz. z (λw. c) d where d : b. In any canonical answer λz. z s t, the path from z to the argument t crosses from a to b. This applies even to every smallest canonical answer. The goal depth is zero under Definition 11. The successful play of the displayed answer never needs t. With arbitrary interpolants the constant answer λz.c also works.

[Boundary.lean](../formal/Boundary.lean) checks the leaf comparison. [Tight.lean](../formal/Tight.lean) extends it to every depth, matching the upper bound of one plus goal depth for smallest canonical answers. [Proof details](atoms.md#sharpness-on-canonical-answers). The formal size counts occurrences of variable and constant heads. In the manuscript’s §3.1 tree of a ground-result canonical answer there is one lambda block for each head, including dummy blocks on ground arguments and the outer block above z. Thus the total size of that tree is twice the head count. This correspondence of definitions is on paper.

Section 6.5 says the bound on changes in a play constrains paths in a smallest solution. Counting all edges of the canonical syntax tree requires an extra unit. The examples do not concern just the positions visited during a play. They leave the proposed overall size bound undecided.

## Boundary test for the 2009 numerical formula

Take a single atom o, an unknown X : (o → o) → o and the **closed-target** equation

    λz:o. X (λ_:o. z) = λz:o. z.

The witness λg. g d works for any spare d : o. Opening the goal with a new forbidden c : o gives X (λ_.c) = c. There is one right branch and one play. The right size δ from Definition 3.7 is 0. The order is 3. In Theorem 9.11 on p. 49, the multiplier of g(n) is p² δ N(n) + p − 1. At p = 1 and δ = 0 this gives zero, independent of N.

The size convention matters. Definition 7.9 counts simple tiles having atomic leaves along a longest branch. The witness has one, the head g with its dummy lambda over the argument. A long term λg.v with zero such tiles has no application in v. Its ground body can only be a constant, since g has function type. No legal constant is c. Thus the displayed zero cannot be used **unchanged for this opened problem with the external freshness restriction**. In Lean, `probe_yes`, `no_tiny` and `first_hit` prove the equivalent closed-target facts. Lean counts the initial lambda and terminal leaf too, so here its depths are 3 and 2. The tile-count comparison is on paper.

This is not a counterexample to ordinary Definition 2.3 with an available c. In that case λg.c is legal. The forbidden set of Definition 3.6 comes from binders of right terms and the external test from p. 3 needs separate handling. It is also not a refutation of decidability or of Theorem 37. Fact 7.10 already gives a positive allowance in this example. The prose on p. 50 counts a term involving (δ + p)N(n). We do not silently substitute that expression for the printed bound. It would need a proof.

## Adding the tile counts

[Stirling, Theorem 9.11 and proof, pp. 49–50](https://lmcs.episciences.org/757/pdf#page=49) · [Proof audit, §2](../paper/audit.pdf#page=2)

This is a separate numerical check with ordinary interpolation inputs. Use p for plays and δ for total right size. In the branch with exclusions the proof allows A = (δ + p)N(n) tiles in its first group, up to p − 1 further special tiles and up to p − 1 extra separators per tile of the first group. The sum before multiplying by g(n) is

    A + p − 1 + (p − 1)A = p(δ + p)N(n) + p − 1.

The printed estimate uses p²δN(n) + p − 1. For positive p and N(n), it covers this sum if and only if (p − 1)δ ≥ p. For a numerical check take X : (o → o) → o, a unary f, ground d and I the identity. Here n = 1, α = 1, g(1) = 1 and N(1) = p.

| Equations | p | δ | Printed | Sum | Witness |
| --- | ---: | ---: | ---: | ---: | --- |
| X I = f d | 1 | 1 | 1 | 2 | λh. f d |
| X I = f d and X (λx. d) = d | 2 | 1 | 9 | 13 | λh. h (f d) |

Each right term has one branch. In both cases the displayed witness fits the printed number. The table compares estimates. It gives no example requiring the maximum number of exclusions or separators. An additional argument might sharpen the count. For termination alone a valid larger bound would suffice. The separate order-nine example in §13 rules out taking the allowances here as a complete set of valid estimates. Consistent extraction after unfolding remains unverified in this project.

## Counting variable occurrences on a path

The [long manuscript](https://citeseerx.ist.psu.edu/document?doi=2b815ce02774409b8acb5f09e136ad0e6d0902ab&repid=rep1&type=pdf#page=52) uses a count in the proof of Theorem 37 after Definition 47. A literal reading takes at least (k + 1)mʲ level-j occurrences on any single original path to guarantee at least k embedded occurrences labelled by the same variable. Test this for a *smallest canonical* solution. Definitions 2, 8 and 9 use the maximum recursive arity of the unknown types. It is independent of the size of the goal.

Use one atom o, types D = o → o, R = D → o, X = R → o, Y = X → o, binary constants P, C₁, C₂, unary constants F, G and a ground d. Choose the symbols distinct. For s = 1,2 use

    xₛ = λk:R. Cₛ (k F) (k G)
    w  = λu:Y. P (u x₁) (u x₂)
    Bₛ(0)   = d
    Bₛ(n+1) = Cₛ (F Bₛ(n)) (G Bₛ(n))
    V w = P (B₁(n)) (B₂(n))

Pass F and G in eta-long form. This is the associated interpolation of the matching equation with u free in the body of w. The single interpolation unknown V has type (Y → o) → o, order 7 and arity 1. The goal is binder-free. The canonical answer is λz.z Uₙ, with

    Uₙ = λx:X. Tₙ
    T₀ = d
    Tᵢ₊₁ = x (λy. y Tᵢ)

Use a new y at each step. Substitution proves success by induction. To see uniqueness, keep both inputs and allow any older y variables already assigned F. At positive depth the two required outputs start with different binary constants. A rigid constant head gives the same head in both cases. An older y would give F. Thus x must be the head. Its argument is λy.N. At the first input, two sibling calls have the same older assignments but differ on the newest y and require the distinct heads F and G. Only this y can work. Now keep the left child at each input, adding F to the older assignments. Recurse on the argument of y. At zero only d can give the required leaf. This forces the entire component, including in the presence of other typed constants. The unrestricted interpolant λz.P (B₁(n)) (B₂(n)) is legal outside the canonical restriction.

By Definition 34, z is level 1, each x is level 2 and every y is level 3. Though each x refers to the same binder, each occurrence introduces a different y. No y is embedded under Definition 35. For n = k + 1 and k positive the number of y occurrences is (k + 1)m³. This disproves the literal count on the original path. This path example alone does not disprove the final bound. The table argument in §12 is separate. Each of these calls makes visible output. A version counting only noncontributing stages requires a separate proof. [A separate count](width.md) charges descents for each binder. It needs an explicit bound. In this family the least bound is n, while two free function variables per subterm suffice for all n.

[Spines](../formal/Spines.lean) and [Forced](../formal/Forced.lean) prove the head analysis. [Counting.unique](../formal/Counting.lean) gives uniqueness with exactly the stated canonical predicate. [Levels](../formal/Levels.lean) checks order, arity and the list of distinct binder identifiers in this unary path. The comparison to Definitions 34 and 35 is on paper. The code does not interpret arbitrary partition trees or their unfoldings.

## Termination of a single unfolding run

[Audit §6](../paper/audit.pdf#page=6). In the typed basic tiles of [Definitions 6.1–6.4](https://lmcs.episciences.org/757/pdf#page=22), an immediate dependent's head is bound inside a tile. Each real binder is a domain of a domain of the head that introduces it. Its type order is therefore at least two lower. Every head strictly inside a basic tile is bound on the path within the tile, since the root already uses its sole free occurrence or constant. Inducting down the tile and through dependencies shows that the dependent head order drops by at least two from the root order.

[Definition 9.6](https://lmcs.episciences.org/757/pdf#page=46) keeps the same nodes of the tree of tiles. It replaces one dependent tile by a composite with the copied higher head. Count a shared node once. For M the largest initial head order, sum floor((M − root order)/2) over the nodes. The sum drops at every step. Redirections cannot affect it. In particular the short termination assertion in [Theorem 9.11](https://lmcs.episciences.org/757/pdf#page=49) admits this direct proof for one run. It needs the fixed nodes and well-typed basic compositions. The sum depends on an existing solution. It cannot serve as a stopping bound on the search for one.

The [companion construction and restarts](../paper/audit.pdf#page=7) need different arguments. A return to a copied binder must recover the right continuation and saved environment through later jumps. An extraction conflict must lead to a previously eligible exclusion within the claimed count. We have no general proof of either implication.

## What compatible paths can certify

This is a paper argument about one part of [Stirling's extraction step](https://lmcs.episciences.org/757/pdf#page=49), Definition 9.9 and Fact 9.10. It separates two ways to combine finite information. The comparison below has no Lean proof in this project.

**Finite paths with known binders.** Expand a record to a finite partial long term. Use an address consisting of argument numbers from the root, after crossing each leading lambda block. At each specified address give the full lambda block, a typed rigid head or a de Bruijn index into the actual stack of binders, and the list of argument types. Give each occurrence one address. An edge extends it by one argument number. Distinguish occurrences even if they came from the same source tile. Include every prefix of a specified address and require that each record type checks in the common root context. After the argument’s leading lambdas, a hole is an unspecified ground body at its expected atom. It imposes no requirement that the completed term stop there. An actual terminal must be a specified head of arity zero. These records express only positive requirements on paths. They do not encode forbidden continuations.

Suppose all labels agree at every address shared by two records. Then one long term extends all the specified paths. Take the union by address. It is finite and contains all prefixes. The root has its original type. At each subsequent address the parent fixes the expected argument type, and the common ancestral labels determine the same binder stack for all records specifying that child. Thus each union entry still type checks. At each remaining hole use a spare of its own result atom under the prescribed lambdas. The same rule covers an empty union. Induction from the leaves gives the required term. No bound on the total number of atoms is needed.

For any branch of this completion, its last specified head belongs to one original record. All its ancestors lie in that same record. Thus the number of heads along the branch exceeds the largest recorded path length by at most one. The number of changes of result atom also exceeds the maximum on one recorded path by at most one. For no specified heads take the maxima as zero. A bound just on visited game positions would first have to cover all heads in the expanded records.

**Identification by equivalence class is stronger.** Definition 9.9 starts with a common root and forces children of equivalent tiles at the same atomic leaf to be equivalent when both edges exist. Induction on a common sequence of numbered leaves gives equal tile labels. Turning this into the typed address hypothesis above also requires alignment of the binding occurrences after each copy.

As a check on the abstract graph condition alone, take three nodes r, p, q in this order. Give r one unary head F and both p and q the same unary head G. All can use one atom. From the sole argument of r give edges to p and to q. From the sole argument of p give an edge to q. The generated relation identifies p with q. There is no second outgoing edge to compare at q. The input graph is acyclic, but its graph of classes has an edge from the class of p to itself. Equal **complete** subterms per class would require a finite term t with t = G(t) for rigid unary G. This is impossible by size. If omitted successors are unconstrained, the finite path observations alone are compatible with F(G(G(d))) for a spare d. Requiring agreement of complete successor sets, even at missing edges, would instead rule out the identification of p and q.

One sufficient condition for identification is a depth on tile occurrences that increases by one on every edge. Intersect a witnessing equivalence from Definition 9.9 with equality of depth. The intersection still obeys both conditions. Indeed if two parents have the same depth, any children have the same successor depth. The least relation therefore only merges equal depths, and its finite graph of classes is acyclic. If the class labels and environments transport consistently, one may fill the classes in decreasing depth. This sufficient condition is stronger than necessary. In the case where all tiles are top or constant, stage numbers supply such a depth if each slot has one stage and the edges are exactly the successive continuations in Definition 9.4(3). This still requires agreement of the labels. A general redirection need not advance by exactly one stage.

We have not constructed a play with the three-node graph. The example tests an abstraction that forgets the play conditions. In particular it says nothing about which edges are possible under Definition 9.4 or after Definition 9.6. To finish the game proof by the first construction, one still has to obtain consistent typed addresses for the copied tiles, prove that the completed term reproduces all required plays including binding jumps, and bound the expanded paths after the exclusion process. A proof using literal identification of whole subterms would also need to justify a well-founded order on those classes.

## Splitting records after redirection

[Audit §16](../paper/audit.pdf#page=16) uses [the stage histories on page 43](https://lmcs.episciences.org/757/pdf#page=43). A slot here is an occurrence with a fixed stage. Repeated visits to the same simple tile at different stages count separately. Use one specified earlier parent and leaf for each noninitial stage in each final record. The depth counts the resulting edges, as in [Definition 8.15](https://lmcs.episciences.org/757/pdf#page=41). Recompute it after the final redirection. It does not measure the number of syntax nodes inside a composite.

Split each shared slot into the depths at which its records use it. If the original graph has an equivalence as in Definition 9.9, the copies have one too. Project to that relation and require equal depth. Each corresponding child pair has equal depth one greater than the parents. This proves acyclicity after taking the least equivalence on copies. The count of at most p copies is per stage slot, with p records. It gives no bound per syntactic tile across repeated visits. A different redirection could require recomputing the copies.

The [finite test](edge_check.py) enumerates two records using the same slots and two leaf numbers. All tile labels agree. At three, four and five slots there are 64, 2,304 and 147,456 ordered pairs respectively. After the original forced identifications, 24, 1,392 and 111,024 pairs respectively have a self-loop. All refined graphs pass the depth and projection checks. These abstract records do not witness a game failure. We do not know that the needed parent and binding information is consistent in every play or that a completed term preserves those plays.

## Comparing cut outputs and right terms

[Stirling, Definition 5.4](https://lmcs.episciences.org/757/pdf#page=18) compares the right terms of game states in one play. [Definition 7.1 and T1](https://lmcs.episciences.org/757/pdf#page=29) use avoidance by every play to justify a replacement. T2 has additional hypotheses on a tile. The [output comparison](../formal/OutputCut.lean) in §§57–61 of our paper instead evaluates two modified substitutions, at all shared occurrences together. A constant cut output by itself supplies neither avoidance nor the conditions of T2.

The [delayed example](../formal/Stalled.lean) needs n simultaneously live function variables on a path where the cut output stays fixed. The [inner trial](../formal/InnerTest.lean) distinguishes each step. This checks a limit of our count. It makes no claim against a bound on Stirling’s game or his extraction procedure.

## Retractions and #17

For simple types ρ, τ, use two unknowns of types ρ → τ and τ → ρ and the equation λx.G (F x) = λx.x at ρ → ρ. The ambient finite parameter context is shared and existential. In one direction substitute the coder and decoder. In the other read them from the simultaneous substitution. Constants in the two witnesses can be regarded as extra free parameters of their declared types. Formally the Lean reduction `retract_iff` allows rigid constants and an ambient context. The additional pencil-and-paper translation to pure syntax replaces the finitely many rigid names used throughout the witnesses and a conversion derivation by distinct fresh variables in an extended context. Choose names avoiding all binders. Renaming, application, abstraction, beta and eta then remain valid, including freshness in eta. This does not produce closed combinators in the empty pure language.

Our [Lean verification of the head condition](../formal/LastAtom.lean) recovers Regnier and Urzyczyn’s Lemma 3.3(2). The two types must end at the same atom. For a source atom this suffices, since the coder can ignore all arguments and the decoder can supply spares. The [factor criterion](observations.md#reducing-a-map-to-identity) applies this characterization when the target differs from the identity and the criterion passes.

[Proposition 4.5 of Regnier and Urzyczyn](https://arxiv.org/pdf/cs/0212005#page=13) gives a necessary path condition. A path word in the source must have an expansion in the receiving type, allowing a letter to be replaced by three copies of itself repeatedly. The [verified equivalence](../formal/PathFactor.lean) uses the words of the long identity on the source to trim the receiving type. Retraction into this smaller type is necessary and sufficient for retraction into the old one. This says nothing by itself about how to decide the remaining instance. In particular, [at one atom](../formal/PathLimits.lean) all those type arguments are retained.

Regnier and Urzyczyn prove an affine result for many atoms and prove mutual simple retraction implies isomorphism. Stirling's 2013 tableau handles the simple, non-affine decision problem separately. These are distinct from mutual polymorphic retraction in System F. In Regnier and Urzyczyn §1, an embedding of ∀b.(b → τ) into τ would combine with the reverse embedding, obtained by constant abstraction and instantiation at an inhabited type, to force an isomorphism under Conjecture 1.1. Their proposed obstruction concerns the recursive type μa.∀b.(b → a). Section 5 gives the more general Conjecture 5.4. TLCA #17 asks about defining recursive types in System F with beta-eta conversion. Simple matching supplies no quantifier rules, no resolution of that conjecture and no answer to #17.
