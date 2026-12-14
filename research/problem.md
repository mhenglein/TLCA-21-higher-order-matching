# TLCA 21. Higher-order matching with many atoms

[Paweł Urzyczyn's question](https://tlca.di.unito.it/opltlca/opltlcasu28.html), submitted in 2007, asks whether there is a uniform decision algorithm. The list's status is a historical statement. Colin Stirling expressly claims generality in [LMCS 5(3:2), 2009, p. 3](https://lmcs.episciences.org/757/pdf#page=3) and discusses the extension in [An introduction to decidability of higher-order matching, §6.5](https://citeseerx.ist.psu.edu/document?doi=2b815ce02774409b8acb5f09e136ad0e6d0902ab&repid=rep1&type=pdf#page=53). The latter reference is to the longer manuscript. Credit these results separately from this verification.

**The answer is negative.** See the [independent proof by queues](undecidability/diagonal.md) and the [transfer of Takeshi Tsukada's order-five proof](scans/README.md). The latter also reaches just one ground equation with one base type.

## Decision problem

A type is an atom (natural number, rigid) or an arrow. An input is finite. There is no global bound on the number of atoms, the order, or the arity. Order starts at 1 for atoms. Use Church-style simple types, no type substitution. A finite context Δ of unknowns types a left term v : A and the target u : A is closed. Rigid constants have unique types. A solution supplies one term of its declared type per unknown, used simultaneously and without capture, making v equal to u modulo alpha, beta and eta. Repeated occurrences share one term. The closed target may contain bound variables and constants. Function types are legal result types.

Separate these conventions.

* With any ambient free parameters allowed, quantify over a common finite environment Γ for witnesses. This covers the environment convention for simple retractions.
* For the closed convention, witnesses can use only the available constants. The default signature for the formalization has an unlimited supply at each type, encoded by (type, serial). Replacing free parameters with rigid constants, or a fresh ground parameter per result sort and constant functions returning it, preserves equality in the forward direction. Closed terms already qualify in the open convention. When constants are restricted or absent it is necessary to justify inhabitation separately.
* Any probes used to open a goal binder are fresh and excluded from solutions. A typed rigid parameter shared by both sides is different from an unknown. The literal free variables of v can be listed in Δ. With unlimited constants unused declarations are harmless.

Stirling Definition 2.2 specifies simultaneous terms. Definition 2.3 requires closed long solutions for interpolation. Atomic **output terms** in Padovani's sense are different from a restriction to one base type. Matching with beta alone, unification with unknowns on both sides, and polymorphic instantiation are separate problems.

## Earlier route and success criteria

This was the plan for a positive proof before the negative results. Its general stopping step cannot hold.

1. Define typed syntax, renaming, substitution and the inductive beta-eta theory. Compute long normal codes by evaluation. Prove exactly that code equality decides this theory.
2. Lift to simultaneous candidates. Give a finite enumeration with soundness, an explicit coverage theorem, and a proof that every positive instance appears at some finite stage. Verify a many-sort example, including what goes wrong if labels are erased.
3. Audit Stirling's two routes to a computable stopping point. Prove a bound or equivalent finite saturation for arbitrary order and observations. Check every use of result sorts. Then discharge the global coverage condition and compose the actual decision theorem. A bounded miss is inconclusive until this step is proved.
4. Verify the simple retraction reduction with its context quantifier, distinguish the System F question, and review the proof and code independently. Record exact axioms and fresh kernel replay.

See [STATE](../STATE.md) for the current scope.
