import SelectorUseApply

namespace Matching.SelectorUse

open Profile (Mask Keeps full)
open Visit (size positive both_sizes)

/-- The test is by order of the entire variable, not the
remaining suffix at a partial application. -/
def atHead (s : Seen Γ) (x : Var Γ a) : Track Γ a :=
  if a.order = 2 ∧ (s x).isNone then .start x id else .plain

def track : {Γ : Ctx} → {a : Ty} → Tm Γ a → Seen Γ → Track Γ a
  | _, _, .var x, s => atHead s x
  | _, _, .app f _, s => next (track f s)
  | _, _, _, _ => .plain

def repeats (s : Seen Γ) (x : Var Γ a) : Nat :=
  if a.order = 2 ∧ (s x).isSome then 1 else 0

/-- Count once at every occurrence of an order-two variable
inside an argument of an earlier application of that binder. -/
def tally : {Γ : Ctx} → {a : Ty} → Tm Γ a → Seen Γ → Nat
  | _, _, .var x, s => repeats s x
  | _, _, .con _, _ => 0
  | _, _, .lam t, s => tally t (lift s)
  | _, _, .app f t, s => tally f s + tally t (within s (track f s))

def count (t : Tm Γ a) := tally t clear

end Matching.SelectorUse
