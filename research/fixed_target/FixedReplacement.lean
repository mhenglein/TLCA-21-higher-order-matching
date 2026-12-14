import FixedInherit

/-! Substitution principle for the positive side of the classification. -/
namespace Matching.Fixed.Forest

open Scan (O D P One)
open Adversary.Trim (C one)
open HOM.PCP (Input Solution)
variable {Γ Δ : Ctx} {S T : Ty}

theorem push_app (σ : Sub Γ []) (t : Tm (S :: Γ) T) (x : Tm [] S) :
    Conv (.app (sub σ (.lam t)) x) (sub (push x σ) t) := by
  have k : @push _ _ S x σ = fun b (i : Var (S :: Γ) b) =>
      sub (Matching.single x) (slift σ i) := by
    funext _ i
    cases i with
    | vz => rfl
    | vs i =>
      rw [slift,sub_ren]
      exact (sub_id (σ i)).symm
  apply Conv.trans (Conv.beta _ _)
  rw [sub_sub,k]
  exact .refl _

theorem preservation (t : Tm Γ S) (m : Uses alphabet t) (σ : Sub Γ [])
    (τ : Goal → Sub Γ [])
    (h : ∀ {b} (j : Var Γ b), Pass b (fun v => τ v j) (σ j)) :
    Pass S (fun v => sub (τ v) t) (sub σ t) := by
  induction t with
  | var i => exact h i
  | con i => exact pass_symbol _ _ m.2
  | app f x l r => exact l m.1 σ τ h _ _ (r m.2 σ τ h)
  | lam t ih =>
    intro x y p
    have a := ih m.2 (push y σ) (fun v => push (x v) (τ v)) (by
      intro _ j
      cases j with
      | vz => exact p
      | vs j => exact h j)
    exact convert a (fun v => push_app (τ v) t (x v)) (push_app σ t y)

def attempt (s : Ty) (v : Goal) : Sub [s] [] := push (constant s v) empty

theorem replace (l : Tm [S] O) (k : Uses alphabet l) (σ : Sub [S] [])
    (t : Goal) (s : Small t) (e : Conv (sub σ l) (ground t)) :
    ∃ v ∈ subs t, Conv (sub (attempt S v) l) (ground t) := by
  apply preservation l k σ (attempt S) _ t s e
  intro _ j
  cases j with
  | vz => exact pass_constant _
  | vs j => cases j

theorem replace_leaf (l : Tm [S] O) (k : Uses alphabet l) (σ : Sub [S] [])
    (e : Conv (sub σ l) base) : Conv (sub (attempt S .a) l) base := by
  obtain ⟨v,h,a⟩ := replace l k σ .a trivial e
  have k : v = .a := List.mem_singleton.mp h
  exact k ▸ a

def guess (l : Tm [S] O) (t : Goal) : Bool :=
  (subs t).any fun v => check (sub (attempt S v) l) (ground t)

theorem guess_iff (l : Tm [S] O) (k : Uses alphabet l) (t : Goal) (h : Small t) :
    guess l t = true ↔ Solvable ⟨[S],O,l,ground t⟩ := by
  simp only [guess,List.any_eq_true,check_iff]
  exact ⟨fun ⟨v,_,e⟩ => ⟨attempt S v,e⟩,fun ⟨σ,e⟩ => replace l k σ t h e⟩

end Matching.Fixed.Forest
