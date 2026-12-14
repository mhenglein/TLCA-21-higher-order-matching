import RepeatHeadProblem

namespace Matching.SelectorUse

open Profile (Mask Keeps full)
open Visit (size positive both_sizes)

abbrev Family (Γ : Ctx) (a : Ty) := Mask → Tm Γ a
abbrev Env (Γ Δ : Ctx) := Mask → Sub Γ Δ

/-- In a term with n units to spare, one list protects the
normal form for all settings keeping its indices. -/
def Pays (form : Tm Γ a → Prop) (n : Nat) (v : Family Γ a) :=
  ∃ t L, form t ∧ L.length + n ≤ size t ∧ ∀ m, Keeps m L → Conv (v m) t

def Safe (n : Nat) : (a : Ty) → {Γ : Ctx} → Family Γ a → Prop
  | .atom _, _, v => Pays Long n v
  | a ⇒ b, Γ, f => ∀ {Δ : Ctx} (ρ : Ren Γ Δ) (v : Family Δ a), Safe 1 a v →
      Safe n b (fun m => .app (ren ρ (f m)) (v m))

variable {Γ Δ : Ctx} {a b : Ty} {n k : Nat} {v w : Family Γ a}
  {f : Family Γ (a ⇒ b)}

theorem all_on (L : List Nat) : Keeps full L := fun _ _ => rfl

theorem length_ren (ρ : Ren Γ Δ) (t : Tm Γ a) : size (ren ρ t) = size t := by
  induction t generalizing Δ with
  | var | con => rfl
  | app _ _ l r => rw [ren,both_sizes,both_sizes,l,r]
  | lam _ ih => exact ih (rlift ρ)

theorem Pays.weaken {q : Bool} (h : Pays (fun t => Saturation.Form t q) n v)
    (ρ : Ren Γ Δ) : Pays (fun t => Saturation.Form t q) n (fun m => ren ρ (v m)) := by
  obtain ⟨t,L,p,b,w⟩ := h
  refine ⟨_,L,?_,by rw [length_ren]; exact b,fun m z => Conv.rename ρ (w m z)⟩
  cases q
  · exact (Cellular.keeps _ _).2 p
  · exact (Cellular.keeps _ _).1 p

theorem Safe.weaken (h : Safe n a v) (ρ : Ren Γ Δ) : Safe n a (fun m => ren ρ (v m)) := by
  cases a with
  | atom => exact Pays.weaken (q := true) h ρ
  | arr =>
    intro _ τ t p
    simp only [ren_ren]
    exact h _ t p

theorem Safe.app (p : Safe n (a ⇒ b) f) (q : Safe 1 a v) :
    Safe n b (fun m => .app (f m) (v m)) := by
  have e := p (fun x => x) _ q
  simp only [ren_id] at e
  exact e

end Matching.SelectorUse
