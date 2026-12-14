# Ground targets over a, c and p

Fix the signature with a nullary symbol a, a unary symbol c and a binary symbol p. The terms have one base type. The left sides share one unknown X of any simple type. They may use X more than once. The right sides are fixed ground constructor trees. We use βη-conversion and permit arbitrary additional symbols and types in the substitution.

## Classification

The shape of the fixed right sides completely determines decidability under these hypotheses.

| Number of equations | Decidable at all orders | Undecidable with one order-five unknown |
| --- | --- | --- |
| Zero | Always | Never |
| One | A chain of zero or more c nodes ending at a or at `p a a` | Some p node has at least one child that is not a leaf |
| Two or more | Every target is a | At least one target is different from a |

For example `c (p a a)` is decidable and `p a (c a)` is undecidable. The two targets use exactly the same symbols and have the same size. Only their branching positions differ.

[FixedSingle](FixedSingle.lean) proves `Matching.Fixed.Forest.classify_single` for the ordinary one-equation syntax. [FixedDichotomy](FixedDichotomy.lean) proves `Matching.Fixed.Forest.classify` for any fixed list of constructor trees. The positive branch gives a total Lean algorithm and its correctness theorem. The negative branch rules out any tape machine even on order-five instances where each left side only uses rigid symbols found in its own right side. Thus each result also holds for the subsignatures obtained by omitting c or p whenever the fixed targets permit this.

## Decidable targets at every order

* An empty system is solvable.
* For a single target, [the executable test](FixedReplacement.lean) handles every unary chain ending at a or at `p a a`. The chain may have length zero.
* For two or more targets, [the list version](FixedDecide.lean) handles the case where every target is a.

For a single target, try replacing X by a constant function that returns one subtree of the target. Test each replacement by the repository's normal form checker. For example, the candidates for `c (p a a)` are the whole tree, `p a a` and a. Repeating a duplicate leaf in the list does no harm.

Why is this complete? [FixedInherit](FixedInherit.lean) relates an arbitrary old replacement to the family of candidate constant functions. At ground type, if the old replacement produces a target in the easy class, some candidate indexed by one of its subtrees produces that same target. A unary head passes the property through from its child. At a binary head the only easy target with that head is `p a a`. Both children must produce a, so the candidate returning a works for both simultaneously. The same fact handles any list of targets that are all a.

At function types, apply the two sides to arbitrary related arguments. [FixedReplacement](FixedReplacement.lean) proves the property by induction on terms under binders. This avoids any assumption about the normal form or signature of the original solution. For each nonempty list all successful candidates use only symbols already in the targets.

The single unary case is [Tsukada's Proposition 1.8(i)](https://hexagonmath.org/pdf/2612.02069v1#page=46). The subtree argument also covers binary symbols on the left and the additional terminal target `p a a`. See [the common verification instructions](README.md#reproduction-and-scope).

## Why all the other lists are hard

Recall the [two tests](README.md#three-more-fixed-targets). The first needs a single leaf a. The second needs either `c a` or `p a a`. Both share the same product Q. If these two tests can occupy disjoint positions in the right sides, leave the other symbols in place on both sides. Injectivity of rigid heads makes the new equations equivalent to passing both tests.

For a single hard tree, select a binary node with a non-leaf child. A deepest non-leaf inside that child has the shape `c a` or `p a a`. The other child contains a leaf. In a list of two or more trees, take a deepest non-leaf in any nontrivial tree and a leaf in a different tree.

[FixedSlots](FixedSlots.lean) proves that the placements exist. [FixedPattern](FixedPattern.lean) proves the test properties, and [FixedHard](FixedHard.lean) proves equivalence to binary PCP with exact control of the symbols. All the hard cases have pure witnesses whenever they have any solutions. [FixedForestBits](FixedForestBits.lean) verifies decoding. The printer in [FixedDichotomy](FixedDichotomy.lean) only has to fill the two selected positions in each fixed list.

This classification uses [Tsukada's theorem](https://hexagonmath.org/pdf/2612.02069v1#page=4) through the [new fixed-target constructions](README.md). It concerns ordinary positive equations with repeated use of one shared unknown. The more restrictive closed-argument problem is treated [separately](interpolation.md).
