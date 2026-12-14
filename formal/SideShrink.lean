import SideSpare

namespace Matching.Side

open Visit (size positive both_sizes)
open Ground (expense)
open Matching.Callback (blockFee)

/-- Replacing sides never looks inside a retained argument. -/
def patch : {Γ : Ctx} → {a : Ty} → Tm Γ a → Tm Γ a
  | _, b, .app (a := a) f t =>
    .app (patch f) (if a.result = b.result then t else spare _ _)
  | _, _, t => t

def initial : {Γ : Ctx} → {a : Ty} → Tm Γ a → Ty
  | _, _, .app f _ => initial f
  | _, a, _ => a

def literal : {Γ : Ctx} → {a : Ty} → Tm Γ a → Bool
  | _, _, .app f _ => literal f
  | _, _, .con _ => true
  | _, _, _ => false

variable {Γ : Ctx} {a b : Ty} {f : Tm Γ (a ⇒ b)} {t : Tm Γ a} {A : Sig}

theorem patch_app (f : Tm Γ (a ⇒ b)) (t : Tm Γ a) :
    patch (.app f t) = .app (patch f) (if a.result = b.result then t else spare _ _) := rfl

theorem smaller (l : Head t) (u : Uses A t) :
    Head (patch t) ∧ Uses A (patch t) ∧ (patch t = t ∨ Drops t (patch t)) := by
  induction t with
  | lam => cases l
  | var j => exact ⟨.var _,u,.inl rfl⟩
  | con j => exact ⟨.con _,u,.inl rfl⟩
  | @app Γ a b f t ih _ =>
    obtain ⟨y,h⟩ := Visit.parts (q := false) l
    obtain ⟨p,q,r⟩ := ih y u.1
    let v := if a.result = b.result then t else spare _ _
    have c : Long v ∧ Uses A v ∧ (v = t ∨ Drops t v) := by
      dsimp only [v]
      split
      · exact ⟨h,u.2,.inl rfl⟩
      · refine ⟨(AtomPath.spare_code (K := A) _ _).2.1,(AtomPath.spare_code _ _).2.2,?_⟩
        by_cases e : t = spare Γ a
        · exact .inl e.symm
        · exact .inr (lower h e)
    rw [patch_app]
    refine ⟨.app p c.1,⟨q,c.2.1⟩,?_⟩
    change Tm.app (patch f) v = _ ∨ Drops _ (.app (patch f) v)
    rcases r with e|d <;> rcases c.2.2 with k|g
    · rw [e,k]; exact .inl rfl
    · rw [e]; exact .inr (g.right f)
    · rw [k]; exact .inr (d.left t)
    · exact .inr (d.both g)

end Matching.Side
