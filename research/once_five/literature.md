# What the occurrence restriction changes

**Search dated 15 December 2026.** I found no prior proof of the exact
six versus seven threshold with one occurrence, unrestricted witnesses
and Church one as a fixed pure target. This is a limited literature
check. It does not establish priority. Credit Tsukada's hardness proof,
the local transformations and the existing decidability methods
separately.

## What is being counted

In `λf x. X a = λf x. f x`, the input has one occurrence of X. The
argument a can call a callback twice, and a solution for X can copy or
ignore both the argument and its callbacks. A family of rows
`X aᵢ = bᵢ` uses the same unknown in several experiments. Placing all
rows under one head still leaves several occurrences.

[Stirling, definitions 2.2 and 2.3](https://lmcs.episciences.org/757/pdf#page=3)
distinguishes matching, individual interpolation equations and systems
over a common unknown. The isolated call here resembles one interpolation
equation. Fresh parameters from the path to the call are unavailable to
the solution. If every symbol on a closed right side were freely available,
a constant function returning that right side would immediately solve a
single interpolation equation.

## Closest comparisons

* [Padovani, TLCA 1995, abstract](https://link.springer.com/chapter/10.1007/BFb0014063)
  groups interpolation equations by equality of their solution sets.
  His finiteness theorem fixes the entire type of the unknown and the
  target term. Here only the order is fixed. In the hard family the
  number of parameters inside the type grows with the alphabet of the
  Post instance. Finiteness for each type alone supplies no uniform
  stopping rule for this family.
* [Padovani, revised note, pages 1 and 2](https://arxiv.org/pdf/1210.3599#page=1)
  studies minimal models and atomic matching. The targets for atomic
  matching are ground constants. Opening Church one gives the
  application `f x` with two names unavailable to a substitution.
  Using a single atom does not make that target a ground constant.
* [Schubert, 1997, abstract](https://link.springer.com/chapter/10.1007/BFb0030617)
  treats collections of equations and a special fifth-order case. In
  each supplied term the arguments of the leading variables may not
  themselves contain variables from the leading abstraction. This
  condition rules out the nesting in
  `λk. k (λu. k (λv. u (v x)))`. For instance take k of type
  `((o → o) → o) → o`. For a fifth-order example take k of type
  `(o → o) → o` and the supplied term `λk. k (λu. k (λv. u))`.
  The [new decision procedure](six/OnceSix.lean) permits both forms.
  This comparison uses the publisher's statement of the restriction.
  [Stirling, page 4](https://arxiv.org/pdf/0907.3804#page=4) also cites
  Schubert's order n + 2 bound for reducing matching to interpolation.
  Interpolation there means a collection of equations with a shared
  unknown. The increase by two orders alone does not imply one total
  occurrence or a fixed target.
* [Schubert, FCT 2005, abstract](https://link.springer.com/chapter/10.1007/11537311_31)
  restricts self-dependency in dual interpolation, including during
  reduction. A variable may not receive an argument that contains that
  same variable. In [the order-six test](six/SixChecks.lean#L16) the
  bound variable `k` occurs in an argument of `k` already on input.
  The witness also uses `h` inside an argument to `h`.
* [Comon and Jurski, sections 5 and 8](https://lsv.ens-paris-saclay.fr/Publis/PAPERS/PDF/CJ-csl97.pdf#page=19)
  study fourth-order matching by automata and discuss the failure of
  their variable bound at fifth order. The [minimum argument](six/argument.md#2-a-small-number-of-parameter-occurrences)
  bounds selected positions in **one** suitable witness. It allows other
  solutions to use arbitrarily many names.
* [Padovani, 2000](https://doi.org/10.1017/S0960129500003108)
  proves decidability for systems through order four, even with
  disequations. The Lean proof here uses the repository's separate
  [ground support and finite tables](../fourth.md) for positive
  problems. It supplies a new hypothesis giving a function-binder bound.
* [Salvati and de Groote, introduction and definitions 3 and 4](https://members.loria.fr/PdeGroote/papers/rta03.pdf#page=2)
  distinguish unknowns occurring once from linear use of lambda-bound
  variables. Their complexity result imposes both and works at second
  order. [Dougherty and Wierzbicki, 2002](https://web.cs.wpi.edu/~dd/Publications/publications.html)
  constrain the number of occurrences bound by each abstraction of
  a solution. No such input promise or witness restriction is imposed
  here. An inner local may be used many times.
* [Dudenhefner, FSCD 2025](https://drops.dagstuhl.de/storage/00lipics/lipics-vol337-fscd2025/html/LIPIcs.FSCD.2025.17/LIPIcs.FSCD.2025.17.html)
  treats β-matching. Equivalence here includes η.
* [Stirling, 2009, section 9](https://lmcs.episciences.org/757/pdf)
  claims a general stopping theorem. [Tsukada, section 6](https://hexagonmath.org/pdf/2612.02069v1#page=47)
  discusses the contradiction and re-entry. Neither positive proof
  in this directory uses Stirling's unfolding step. Specialization
  leaves all callbacks of the supplied term intact and replaces only
  external path names.
* The numerical proof uses a Gandy-style decreasing interpretation.
  See [Barenbaum and Sottile, pages 2–3](https://drops.dagstuhl.de/storage/00lipics/lipics-vol260-fscd2023/LIPIcs.FSCD.2023.11/LIPIcs.FSCD.2023.11.pdf#page=2)
  for pointers to Gandy and de Vrijer. The step specific to this
  problem prices each parameter above its own closed alternative.

## The order-seven side

[Takeshi Tsukada, version 1, 14 December 2026](https://hexagonmath.org/2612.02069v1)
proves fifth-order βη undecidability. His [Theorem 1.6 and Corollary 1.7](https://hexagonmath.org/pdf/2612.02069v1#page=4)
allow simultaneous tests. The single argument in part (i) occurs
across a system. In [section 5.1](https://hexagonmath.org/pdf/2612.02069v1#page=45)
the single equations in parts (ii) and (iii) pack the row left sides
under one variable or binary constructor. The row occurrences remain.
Proposition 1.8(i) treats one ground equation over a unary signature.
Church one is a functional target with fresh binders.

The [repository's product](../fixed_target/README.md) removes input
constants and fixes the target. [C208](../fixed_target/FixedOnce.lean)
uses a single occurrence by passing a checker to the new unknown.
The new positive result shows that the order-seven bound for that
family is sharp. The upper and lower bounds were proved separately.

## Coverage

I checked the above sources and their references for higher-order
matching, single or linear occurrences, one interpolation equation,
restricted fifth-order interpolation, sixth-order matching, bounded
duplication and the recent βη undecidability result. Searches also
covered the terms “linear matching”, “single argument” and “one
unknown”. They conflate different restrictions. The initial arXiv title and
abstract query returned irrelevant matches. A subsequent full-text
query returned Stirling and earlier low-order results. Older results and work
published under other terminology or still unindexed may have been
missed. Do not claim a first publication from this search.
