# Arbitrary rigid inputs

15 December 2026. Start at `4fceb6f`. Try to prove in Lean the extension
in [the ordinary argument](../six/argument.md#5-rigid-symbols-of-arbitrary-order).
Keep the two reviewed pure proofs unchanged. Same problem, one unknown
through order six, no bound on the order of the input constants.

1. Keep all symbols from the input alphabet when closing path variables
   of a supplied argument. Repeat minimality with that alphabet. Include
   spares even when the input has none.
2. Expand the beta-normal minimum to long form, preserving the zero
   bill at the original levels. Every new eta variable has a fresh level.
3. Cut one rigid layer of this open long term using the old rigid
   argument evaluated at the actual tuple. A surviving rigid head
   charges one layer and an original parameter charges one marked depth.
   No other head can introduce a function binder.
4. Prove an expense bound of (2H+1)L and invoke the existing long-term
   search. Lift the pointwise statement to the normalized equation by a
   neutral path, preserving both directions for arbitrary substitutions.
5. Test high-order constants and nested rigid binders. Repeat serial
   elaboration, axiom audit, fresh replay and Nanoda before handoff.
