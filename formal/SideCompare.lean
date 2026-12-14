import VisitFork

namespace Matching.Side

open Visibility
open CompleteHead (altered exception)

/-- Only the result atom i is protected at the exceptional index.
The original family is safe at every atom. -/
def Compare (i n : Nat) : (a : Ty) → Family a → Obj a → Prop
  | .atom j, v, u =>
    Safe (.atom j) v ∧ (j = i → Safe (.atom j) (altered v n u))
  | a ⇒ b, f, g => Safe (a ⇒ b) f ∧
    ∀ x y, Compare i n a x y → Compare i n b (fun k => f k (x k)) (g y)

variable {Γ : Ctx} {a : Ty} {i n : Nat} {v : Family a} {u : Obj a}

theorem Compare.safe (p : Compare i n a v u) : Safe a v := by
  cases a <;> exact p.1

theorem base (p : Bare a v) (u : Obj a) : Compare i n a v u := by
  induction a with
  | atom => exact ⟨(safe_reads_bare _).2 _ p,fun _ => exception p n u⟩
  | arr a b _ ih =>
    exact ⟨(safe_reads_bare _).2 _ p,fun _ _ h =>
      ih (bare_app p ((safe_reads_bare _).1 _ h.safe)) _⟩

theorem term (t : Tm Γ a) (e : Envs Γ) (f : Assignment Tree Γ)
    (p : ∀ {a} (j : Var Γ a), Compare i n a (fun k => e k j) (f j)) :
    Compare i n a (Interpreted t e) (eval rigid f t) := by
  induction t with
  | var j => exact p j
  | con j => exact base (bare_const _ j) _
  | app f t l r => exact (l e _ p).2 _ _ (r e _ p)
  | lam t ih =>
    refine ⟨safe_term _ _ (fun j => (p j).safe),?_⟩
    intro x y h
    apply ih (fun k => extend (x k) (e k)) (extend y f)
    intro _ j
    cases j with
    | vz => exact h
    | vs j => exact p j

theorem away (d : a.result ≠ i) (p : Safe a v) (u : Obj a) : Compare i n a v u := by
  induction a with
  | atom => exact ⟨p,fun h => False.elim (d h)⟩
  | arr a b _ ih => exact ⟨p,fun _ _ h => ih d (p _ h.safe) _⟩

end Matching.Side
