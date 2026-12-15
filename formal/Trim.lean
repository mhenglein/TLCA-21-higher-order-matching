import Moves

namespace Matching.Live
open Ground Saturation

variable {Γ Δ Θ : Ctx} {S T : List Nat} {a b : Ty} {ρ : Ren Δ Γ}

def Covers (ρ : Ren Δ Γ) (S : List Nat) :=
  ∀ {a} (x : Var Γ a), charge a = 0 ∨ x.level ∈ S → ∃ i, ρ i = x

def Range (ρ : Ren Δ Γ) (S : List Nat) :=
  ∀ {a} (i : Var Δ a), charge a = 1 → (ρ i).level ∈ S

def Recover (ρ : Ren Δ Γ) (ψ : Nat → Nat) :=
  ∀ {a} (i : Var Δ a), ψ (ρ i).level = i.level

def Pick (ρ : Ren Δ Γ) (S : List Nat) :=
  Covers ρ S ∧ Range ρ S ∧ ∃ ψ, Recover ρ ψ

theorem cons_pick (a : Ty) (p : Pick ρ T)
    (h : charge a = 1 → Γ.length ∈ S)
    (q : ∀ j < Γ.length, j ∈ S ↔ j ∈ T) : Pick (rlift (b := a) ρ) S := by
  obtain ⟨c,m,ψ,g⟩ := p
  refine ⟨?_,?_,up Γ Δ ψ,?_⟩
  · intro b i k
    cases i with
    | vz => exact ⟨.vz,rfl⟩
    | vs i =>
      obtain ⟨x,e⟩ := c i (k.imp_right (q _ i.lt).mp)
      exact ⟨.vs x,congrArg Var.vs e⟩
  · intro b i k
    cases i with
    | vz => exact h k
    | vs i => exact (q _ (ρ i).lt).mpr (m i k)
  · intro b i
    cases i with
    | vz => simp [rlift,up,Var.level]
    | vs i =>
      change up Γ Δ ψ (ρ i).level = i.level
      rw [up,ite_eq_right (Nat.ne_of_lt (ρ i).lt)]
      exact g i

theorem select (Γ : Ctx) (S : List Nat) :
    ∃ Δ : Ctx, Δ ⊆ Γ ∧ (higher Δ).length ≤ S.length ∧ ∃ ρ : Ren Δ Γ, Pick ρ S := by
  induction Γ generalizing S with
  | nil =>
    refine ⟨[],by simp,Nat.zero_le _,fun i => i,?_,?_,id,?_⟩ <;> intro a i <;> cases i
  | cons a Γ ih =>
    cases a with
    | atom i =>
      obtain ⟨Δ,m,h,ρ,p⟩ := ih S
      exact ⟨.atom i :: Δ,List.cons_subset_cons _ m,h,_,cons_pick _ p (by intro e; cases e)
        (fun _ _ => Iff.rfl)⟩
    | arr a b =>
      by_cases e : Γ.length ∈ S
      · obtain ⟨Δ,m,h,ρ,p⟩ := ih (S.erase Γ.length)
        refine ⟨(a ⇒ b) :: Δ,List.cons_subset_cons _ m,?_,_,
          cons_pick _ p (fun _ => e) (fun j l => (List.mem_erase_of_ne (Nat.ne_of_lt l)).symm)⟩
        rw [List.length_erase_of_mem e] at h
        have l := List.length_pos_of_mem e
        simp only [higher,List.length_cons]
        omega
      · obtain ⟨Δ,m,h,ρ,c,u,ψ,g⟩ := ih S
        refine ⟨Δ,List.subset_cons_of_subset _ m,h,fun i => .vs (ρ i),?_,u,ψ,g⟩
        intro t i w
        cases i with
        | vz => rcases w with k | k; cases k; exact False.elim (e k)
        | vs i =>
          obtain ⟨x,p⟩ := c i w
          exact ⟨x,congrArg Var.vs p⟩

theorem pull (t : Tm Γ a) (c : Covers ρ (refs t)) : ∃ v, ren ρ v = t := by
  induction t generalizing Δ with
  | @var Γ a i =>
    have p : charge a = 0 ∨ i.level ∈ refs (.var i) := by
      cases a with
      | atom => exact Or.inl rfl
      | arr => exact Or.inr List.mem_cons_self
    obtain ⟨j,e⟩ := c _ p
    exact ⟨.var j,congrArg Tm.var e⟩
  | con i => exact ⟨.con i,rfl⟩
  | app f t l r =>
    rw [refs] at c
    obtain ⟨v,p⟩ := l (ρ := ρ) (fun i h => c i (h.imp_right (List.mem_append_left _)))
    obtain ⟨u,q⟩ := r (ρ := ρ) (fun i h => c i (h.imp_right (List.mem_append_right _)))
    exact ⟨.app v u,by rw [ren,p,q]⟩
  | @lam a Γ b t ih =>
    have h : Covers (rlift (b := a) ρ) (refs t) := by
      intro u i f
      cases i with
      | vz => exact ⟨.vz,rfl⟩
      | vs i =>
        obtain ⟨j,e⟩ := c i (f.imp_right (fun x => List.mem_filter.mpr ⟨x,decide_eq_true i.lt⟩))
        exact ⟨.vs j,congrArg Var.vs e⟩
    obtain ⟨v,e⟩ := ih h
    exact ⟨.lam v,congrArg Tm.lam e⟩

theorem inside (t : Tm Δ a) (h : Range ρ S) : refs (ren ρ t) ⊆ S := by
  rw [← as_ren]
  intro j p
  obtain ⟨i,q,rfl⟩ := (change_refs t (simple_ren ρ) (moves (simple_ren ρ))).mp p
  obtain ⟨_,_,x,rfl⟩ := owner q
  rw [maps]
  exact h x rfl

theorem recovered {ψ : Nat → Nat} (p : Recover ρ ψ) : Back (asSub ρ) ψ :=
  fun i => ⟨ρ i,rfl,p i⟩

end Matching.Live
