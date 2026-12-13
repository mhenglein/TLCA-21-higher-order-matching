import Assign

/-! Remove any selection of unknowns for which we have suitable closed
    outputs. Other unknowns retain their order and their sharing. -/
namespace Matching.Focus
variable {Γ Δ Ξ : Ctx} {a b : Ty} {t : Tm [] b}

structure Removal (t : Tm [] b) (Γ : Ctx) where
  rest : Ctx
  replace : Sub Γ rest
  move : ∀ σ : Sub Γ [], ∃ τ : Sub rest [], ∀ v : Tm Γ b, Conv (sub σ v) t →
    Conv (sub τ (sub replace v)) t

theorem sub_closed (x : Tm [] a) (σ : Sub Γ []) : sub σ (sub empty x) = x := by
  rw [sub_sub,empty_unique (fun j => sub σ (empty j)) vars,sub_id]

theorem extend_tail (v : Tm (a :: Γ) b) (x : Tm [] a) (τ : Sub Γ []) :
    sub τ (sub (single (sub empty x)) v) = sub (push x τ) v := by
  rw [sub_sub]
  congr 1
  funext _ j
  cases j with
  | vz => exact sub_closed _ _
  | vs => rfl

theorem drop_eq (v : Tm (a :: Γ) b) (x : Tm [] a) (r : Sub Γ Δ) (τ : Sub Δ []) :
    sub τ (sub (push (sub empty x) r) v) =
      sub τ (sub r (sub (single (sub empty x)) v)) := by
  rw [sub_sub,sub_sub _ _ τ,extend_tail]
  congr 1
  funext _ j
  cases j with
  | vz => exact sub_closed _ _
  | vs => rfl

theorem leave_eq (v : Tm (a :: Γ) b) (x : Tm [] a) (r : Sub Γ Δ) (τ : Sub Δ []) :
    sub (push x τ) (sub (slift r) v) =
      sub τ (sub r (sub (single (sub empty x)) v)) := by
  rw [sub_sub,sub_sub _ _ τ,extend_tail]
  congr 1
  funext _ j
  cases j with
  | vz => rfl
  | vs j =>
    change sub (push x τ) (ren shift (r j)) = sub τ (r j)
    rw [sub_ren]
    rfl

def start (t : Tm [] b) : Removal t [] where
  rest := []
  replace := vars
  move σ := ⟨σ,fun v h => by rw [sub_id]; exact h⟩

def dropOne (p : Removal t Γ) (x : Tm [] (.atom a.result))
    (h : usable t x = true) : Removal t (a :: Γ) where
  rest := p.rest
  replace := push (sub empty (fixed [] a x)) p.replace
  move := by
    intro σ
    obtain ⟨τ,l⟩ := p.move (fun j => σ (.vs j))
    refine ⟨τ,fun v m => ?_⟩
    rw [drop_eq]
    apply l
    rw [extend_tail]
    exact fix_first v t x h σ m

def leaveOne (a : Ty) (p : Removal t Γ) : Removal t (a :: Γ) where
  rest := a :: p.rest
  replace := slift p.replace
  move := by
    intro σ
    obtain ⟨τ,l⟩ := p.move (fun j => σ (.vs j))
    refine ⟨push (σ .vz) τ,fun v m => ?_⟩
    rw [leave_eq]
    apply l
    rw [extend_tail]
    have e : @push _ _ _ (σ .vz) (fun j => σ (.vs j)) = @σ := by
      funext _ j; cases j <;> rfl
    rw [e]
    exact m

theorem remove_iff (p : Removal t Γ) (v : Tm Γ b) :
    Solvable (problem (sub p.replace v) t) ↔ Solvable (problem v t) := by
  constructor
  · rintro ⟨τ,l⟩
    change Conv (sub τ (sub p.replace v)) t at l
    erw [sub_sub] at l
    exact ⟨fun j => sub τ (p.replace j),l⟩
  · rintro ⟨σ,h⟩
    obtain ⟨τ,l⟩ := p.move σ
    exact ⟨τ,l v h⟩

end Matching.Focus
