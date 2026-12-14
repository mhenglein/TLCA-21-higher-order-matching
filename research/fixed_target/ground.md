# Ground targets over a, c and p

Fix the signature with a nullary symbol a, a unary symbol c and a binary symbol p. The terms have one base type. The left sides share one unknown X of any simple type. They may use X more than once. The right sides are fixed ground constructor trees. We use βη-conversion and permit arbitrary additional symbols and types in the substitution.

## Decidable targets at every order

* An empty system is solvable.
* For a single target, [the executable test](FixedReplacement.lean) handles every unary chain ending at a or at `p a a`. The chain may have length zero.
* For two or more targets, [the list version](FixedDecide.lean) handles the case where every target is a.

For a single target, try replacing X by a constant function that returns one subtree of the target. Test each replacement by the repository's normal form checker. For example, the candidates for `c (p a a)` are the whole tree, `p a a` and a. Repeating a duplicate leaf in the list does no harm.

Why is this complete? [FixedInherit](FixedInherit.lean) relates an arbitrary old replacement to the family of candidate constant functions. At ground type, if the old replacement produces a target in the easy class, some candidate indexed by one of its subtrees produces that same target. A unary head passes the property through from its child. At a binary head the only easy target with that head is `p a a`. Both children must produce a, so the candidate returning a works for both simultaneously. The same fact handles any list of targets that are all a.

At function types, apply the two sides to arbitrary related arguments. [FixedReplacement](FixedReplacement.lean) proves the property by induction on terms under binders. This avoids any assumption about the normal form or signature of the original solution. For each nonempty list all successful candidates use only symbols already in the targets.

The single unary case is [Tsukada's Proposition 1.8(i)](https://hexagonmath.org/pdf/2612.02069v1#page=46). The subtree argument also covers binary symbols on the left and the additional terminal target `p a a`. See [the common verification instructions](README.md#reproduction-and-scope).
