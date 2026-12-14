import SelectorUseSafe

namespace Matching.SelectorUse

open Profile (Mask Keeps full)
open Visit (size positive both_sizes)

def Lead (n : Nat) (v : Family Γ a) :=
  match a with
  | .atom _ => Pays Long n v
  | .arr _ _ => Pays Head n v

def Static (e : Env Γ Δ) := ∀ {a} (i : Var Γ a), Lead 1 (fun m => e m i)

variable {Γ Δ Ξ : Ctx} {a b : Ty} {n : Nat} {v : Family Γ a} {e : Env Γ Δ}

theorem Pays.lead (h : Pays Head n v) : Lead n v := by
  cases a with
  | atom => exact h.safe.read
  | arr => exact h

theorem Lead.renamed (h : Lead n v) (ρ : Ren Γ Δ) : Lead n (fun m => ren ρ (v m)) := by
  cases a with
  | atom => exact Pays.weaken (q := true) h ρ
  | arr => exact Pays.weaken (q := false) h ρ

theorem Static.lift (h : Static e) (a : Ty) :
    Static (Γ := a :: Γ) (Δ := a :: Δ) (fun m => slift (e m)) := by
  intro b j
  cases j with
  | vz => exact (Pays.fixed (t := (.var .vz : Tm (a :: Δ) a)) (Head.var _)).lead
  | vs j => exact (h j).renamed shift

theorem Static.enter (h : Static e) {i : Nat} (ρ : Ren Δ Ξ) {u : Family Ξ (.atom i)}
    (p : Safe 1 (.atom i) u) :
    Static (Γ := .atom i :: Γ) (Δ := Ξ)
      (fun m => push (u m) (fun x => ren ρ (e m x))) := by
  intro b j
  cases j with
  | vz => exact p
  | vs j => exact (h j).renamed ρ

theorem Pays.lam {u : Family (a :: Γ) b} (h : Pays Long n u) :
    Pays Long n (fun m => .lam (u m)) := by
  obtain ⟨_,L,g,w,e⟩ := h
  exact ⟨_,L,.lam g,w,fun m f => .lam (e m f)⟩

end Matching.SelectorUse
