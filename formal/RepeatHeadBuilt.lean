import RepeatHeadRead

/-! A family of denotations is built when the same auxiliary term
works on every mask and on arbitrary local inputs. -/
namespace Matching.RepeatHead

open Profile (Mask Callback)
open Star (U)

abbrev Inputs (Γ : Ctx) := Assignment Tree Γ
abbrev Exp (Γ : Ctx) (a : Ty) := Mask → Inputs Γ → Obj a

def Built {Γ : Ctx} {a : Ty} (f : Exp Γ a) :=
  ∃ t : Tm Γ a, ∀ m e, eval (codes m) e t = f m e

variable {Γ Δ Ω : Ctx} {a b : Ty} {i : Nat}

def pull (ρ : Ren Γ Δ) (e : Inputs Δ) : Inputs Γ :=
  fun x => e (ρ x)

theorem Built.ren {f : Exp Γ a} (h : Built f) (ρ : Ren Γ Δ) :
    Built (a := a) (fun m e => f m (pull ρ e)) := by
  obtain ⟨t,b⟩ := h
  exact ⟨Matching.ren ρ t,fun m e => (eval_ren _ _ _ _).trans (b _ _)⟩

theorem Built.var (x : Var Γ a) : Built (a := a) (Γ := Γ) (fun _ e => e x) :=
  ⟨.var x,fun _ _ => rfl⟩

theorem Built.con (Γ : Ctx) (a : Ty) (j : Nat) :
    Built (a := a) (Γ := Γ) (fun _ _ => rigid a j) :=
  ⟨.con (2*j),by intro m e; rw [eval,codes_lit]⟩

theorem Built.same (Γ : Ctx) (i : Nat) :
    Built (Γ := Γ) (a := U i) (fun _ _ => id) :=
  ⟨.lam (.var .vz),fun _ _ => rfl⟩

theorem Built.app {f : Exp Γ (a ⇒ b)} {g : Exp Γ a} (h : Built f) (q : Built g) :
    Built (a := b) (Γ := Γ) (fun m e => f m e (g m e)) := by
  obtain ⟨s,w⟩ := h
  obtain ⟨t,v⟩ := q
  refine ⟨.app s t,?_⟩
  intro m e
  rw [eval,w,v]

theorem Built.close {f : Exp Γ (a ⇒ b)}
    (h : Built (Γ := a :: Γ) (a := b) (fun m e => f m (pull shift e) (e .vz))) :
    Built f := by
  obtain ⟨t,p⟩ := h
  exact ⟨.lam t,fun m e => funext fun x => p m (extend x e)⟩

theorem Built.call (j : Nat) {f : Exp Γ (Callback i 2)} (h : Built f) :
    Built (Γ := Γ) (a := .atom i)
      (fun m e => f m e id (if m j then fun z => f m e (fun _ => z) id else id)) := by
  obtain ⟨t,p⟩ := h
  refine ⟨.app (.con (2*j+1) : Tm Γ (R i)) t,?_⟩
  intro m e
  rw [eval,eval,p,codes_echo]

end Matching.RepeatHead
