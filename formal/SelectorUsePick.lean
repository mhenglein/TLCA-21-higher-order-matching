import SelectorUseGround

namespace Matching.SelectorUse

open Profile (Mask Keeps full)
open Visit (size positive both_sizes)

/-- Typed coordinate, recording only the positions with the
required result atom. Other positions use a spare. -/
inductive Pick : Ty → Type
  | here {b} : Pick (.atom b.result ⇒ b)
  | there {a b} : Pick b → Pick (a ⇒ b)

def head (a b : Ty) : Option (Pick (a ⇒ b)) :=
  if g : a = .atom b.result then g.symm ▸ some (Pick.here (b := b)) else none

def hold (Γ : Ctx) : (a : Ty) → Tm Γ (.atom a.result) → Tm Γ a
  | .atom _, u => u
  | a ⇒ b, u => .lam (hold (a :: Γ) b (ren shift u))

def Pick.term (Γ : Ctx) : {a : Ty} → Pick a → Tm Γ a
  | _, .here (b := b) => .lam (hold _ b (.var .vz))
  | _, .there (a := a) i => .lam (i.term (a :: Γ))

def value (Γ : Ctx) {a : Ty} (p : Option (Pick a)) :=
  match p with
  | none => hold Γ a (.con 0)
  | some r => r.term Γ

variable {Γ Δ : Ctx} {a b : Ty} {x : Tm Γ (.atom a.result)} {p : Pick a}

theorem sub_hold (σ : Sub Γ Δ) (a : Ty) (x : Tm Γ (.atom a.result)) :
    sub σ (hold Γ a x) = hold Δ a (sub σ x) := by
  induction a generalizing Γ Δ with
  | atom => rfl
  | arr u a _ ih =>
    erw [hold,hold,sub,ih,sub_ren,ren_sub]
    rfl

theorem sub_term (σ : Sub Γ Δ) (p : Pick a) : sub σ (p.term Γ) = p.term Δ := by
  induction p generalizing Γ Δ with
  | here => rw [Pick.term,Pick.term,sub,sub_hold]; rfl
  | there q ih => rw [Pick.term,Pick.term,sub,ih]

theorem sub_value (σ : Sub Γ Δ) (p : Option (Pick a)) : sub σ (value Γ p) = value Δ p := by
  cases p with
  | none => exact sub_hold _ _ _
  | some p => exact sub_term _ _

theorem ren_value (ρ : Ren Γ Δ) (p : Option (Pick a)) : ren ρ (value Γ p) = value Δ p := by
  have e := sub_value (fun i => Tm.var (ρ i)) p
  exact (sub_id _).symm.trans ((sub_ren _ ρ _).trans e)

end Matching.SelectorUse
