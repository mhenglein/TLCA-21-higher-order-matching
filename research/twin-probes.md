# A local function is necessary at a call

[Two tests](../formal/ChoicePair.lean) · [Ground probes](../formal/TwinAccess.lean) · [Occurrence theorem](../formal/TwinNeed.lean) · [Repeated obstruction](twins.md)

**Lean result.** In a solvable order-five pair, every long solution applies its first child k to some unary argument which cannot be built from any number of ground samples of the local context, even with all three original parameters freely available. The same result applies inside every closed site replacement in the [reentry tests](twins.md).

## Two tests

Let D = o → o, R = D → o. The unknown receives y of type R → R → o, then k,l of type R, and returns o. Write I for identity, K_z for the constant function returning z, and d for the spare. Use distinct rigid f,g of type D and x of type o.

```text
Y k l = k (λz. l K_z)          k₁ u = f (u x)       l r = g (r d)
Z k l = k (λz. l K_(k I))      k₂ u = u (u x)       l r = g (r d)

t Y k₁ l = f (g x)
t Z k₂ l = g x
```

One solution is λy k l. y k l. The point is the η-long syntax of **any** solution.

### Which dependence is forced

Open the three leading lambdas. At a given occurrence of k u, [Factors](../formal/TwinFactor.lean) permits any template of type D with slots filled from the current context. Each slot may be either

* an arbitrary ground term, including one depending on newly bound functions in any way, or
* a term of arbitrary type whose free functions all belong to y,k,l.

The template can have redexes. Substitution avoids capture, so a ground sample cannot use the input bound inside u. Recovery up to βη conversion suffices. [GroundProbe.pair](../formal/TwinNeed.lean) proves that **some literal occurrence** fails this test. [Capture](../formal/TwinCapture.lean) also records a free function of u at a level at least three, counting from zero. All constants are allowed.

[An asymmetric solution](../formal/TwinInstances.lean) passes λx. h x to k for the fresh h supplied by y. The argument of l can instead be λx. r d for the fresh r supplied at the other child. The first fails the factorization, the second passes. This explains why the choice of child matters.

## A separate restriction on postprocessing

Allow a program arbitrary use of y,l and any finite number of [probes](../formal/TwinProbe.lean)

```text
B(z₁,…,zₘ) = k (χ y k l z₁ … zₘ).
```

The z's are ground, at arbitrary atoms. Inside χ the original k is unrestricted. The program may call the probes under binders and pass ground samples as arguments. The **root** of each probe is k. Allowing an unrestricted ground observation of all three inputs would already allow y k l itself.

[GroundProbe.separation](../formal/TwinThreshold.lean) rules out this interface even when the program needs to match only the following two word readings. This result and the [independent gate obstruction](choices.md) restrict different interfaces. The program here retains y but has only probes of k.

## Two logical relations

Use [words](../formal/TwinWord.lean) over letters p,q ending in a bit. Interpret x by e, the empty word with the bit on. The spare and all constant results give the empty word with the bit off. Interpret f,g by prepending p,q respectively. The desired pair is A = pq e, B = q e. The two ordinary open tests imply these readings by interpretation of conversion.

Put P(s) iff s = qⁿ e for some n. Use the relation

```text
R(s,t) = ¬P(s) and (s = A implies t ≠ B).
```

Lift relations by application at arrows. [The two signals](../formal/TwinPair.lean) Y,Z respect R. Take related k,k′ and l,l′. Write H(z) = l K_z and c = l′ K_(k′ I). For related z,z′, applying l,l′ to K_z,K_z′ gives ¬P(H(z)). If c ≠ B, then H relates to K_c and the result follows. If c = B, H(z) = A forces z = A, since otherwise z relates to k′ I, giving a contradiction on l,l′. Thus H relates to I and k H relates to k′ I. If k H differs from A, the first conjunct already suffices. Otherwise k′ I differs from B. Now every z in the left domain of R also relates to k′ I, so H relates to K_c as required.

Why does any allowed probe also respect R? For any b use the ternary relation

```text
P(s) implies there exists n with t = qⁿ e and v = qⁿ b.
```

[The three signals](../formal/TwinTriple.lean) Y,Z,Z preserve this relation. The first callback triple k₁,k₂,k₂ preserves it vacuously because p comes first. The sibling triple preserves it by prepending q. Ground parameters related by R satisfy the ternary relation with the second component repeated. Apply the relation to χ, giving unary values u,v,v. Only u(e) = q e needs consideration. Choose b = v(e). Apply at e,e,b. Then [v(e) = qⁿ e and v(v(e)) = q²ⁿ e](../formal/TwinRead.lean). In particular the second answer cannot be B. This proves the claim for the probes. The postprocessor now preserves R, excluding the desired pair.

## Locating the occurrence

The [syntax induction](../formal/TwinLocate.lean) carries both interpretations. On a path to a failure of R a rigid constant head is impossible because its interpretation is always dark. Every remaining head has order at most four. Thus any new variable needed on the path has order at most two. Related inputs at these types [preserve the complement of P](../formal/TwinClean.lean) on the left. The original inputs also preserve it, including k₁.

Consequently every ground slot in a proposed factorization satisfies the ternary relation vacuously. For higher slots, [only free functions that actually occur](../formal/TwinEarly.lean) need to satisfy it. The old variables do so. Thus every factored u satisfies the ternary test, and k u preserves R. The remaining way for R to fail is a literal k u with no such factorization.

[Every successful list](../formal/TwinNeed.lean) of closed replacements in the three active reentry tests has the indicated occurrence at every site where the replacement is long. A convertible long form exists for arbitrary replacements. For individual edits by probes, [the sum of three exception counts](../formal/TwinPost.lean) is at least the number of sites. Access to other parameters from the enclosing calls falls outside this statement. The original fixed suite admits a short answer.

**Open.** What allows a change to the enclosing calls when this local dependence is forced? Neither result is a lower bound on minimum width for arbitrary matching inputs.
