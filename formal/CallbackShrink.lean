import CallbackTerm

namespace Matching.Callback

def Kind (a : Ty) := a.order ≤ 3 ∨ ∃ i m, a = H i (m+1)

def Covers (σ : Sub Γ Δ) := ∀ {a} (x : Var Δ a), ∃ y : Var Γ a, σ y = .var x

variable {Γ Δ Θ : Ctx} {M i m : Nat} {σ : Sub Γ Δ} {a : Ty}

theorem initial_setup (M : Nat) : Setup M (empty : Sub [] []) := by
  let B : Labels [] := fun x => nomatch x
  let r : CompleteHead.Rates [] := fun x => nomatch x
  refine ⟨(by intro _ x; cases x),(by intro _ x; cases x),B,r,?_,?_⟩
  · constructor <;> intro _ x <;> cases x
  · intro p
    constructor <;> intro _ x <;> cases x

theorem Covers.extend {τ : Sub Θ (a :: Δ)} (h : Covers σ)
    (p : Keeps (fun x => ren shift (σ x)) τ) : Covers (push (.var .vz) τ) := by
  intro b x
  cases x with
  | vz => exact ⟨.vz,rfl⟩
  | vs x =>
    obtain ⟨y,f⟩ := h x
    obtain ⟨z,g⟩ := p y
    exact ⟨.vs z,g.trans (congrArg (ren shift) f)⟩

theorem available (l : InRange M Δ) (h : ∀ a ∈ Δ, Kind a) :
    ∃ Γ : Ctx, ∃ σ : Sub Γ Δ, Setup M σ ∧ Covers σ := by
  induction Δ with
  | nil => exact ⟨[],empty,initial_setup _,by intro _ x; cases x⟩
  | cons a Δ ih =>
    obtain ⟨Γ,σ,p,c⟩ := ih (fun b t => l b (List.mem_cons_of_mem _ t))
      (fun b t => h b (List.mem_cons_of_mem _ t))
    have u := p.renamed (shift (a := a))
    have d := l _ List.mem_cons_self
    rcases h _ List.mem_cons_self with sm | ⟨i,m,rfl⟩
    · exact ⟨_,_,u.low (.direct .vz) sm d,c.extend (fun j => ⟨j,rfl⟩)⟩
    · obtain ⟨Θ,τ,v,w,g,e⟩ := add_panel (i := i) (m := m+1) .vz u
      exact ⟨_,_,v.bank e d,c.extend w⟩

theorem Covers.sectionOf (p : Covers σ) :
    ∃ ρ : Ren Δ Γ, ∀ {a} (t : Tm Δ a), sub σ (ren ρ t) = t := by
  let ρ : Ren Δ Γ := fun x => Classical.choose (p x)
  have e : (fun b (x : Var Δ b) => σ (ρ x)) = @vars Δ := by
    funext _ x
    exact Classical.choose_spec (p x)
  exact ⟨ρ,fun t => by rw [sub_ren,e,sub_id]⟩

end Matching.Callback
