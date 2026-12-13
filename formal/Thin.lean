import Positions

namespace Matching.Ground

variable {Γ Δ Θ : Ctx} {a b : Ty} {S T : List Nat} {F : Frame}

def Simple (σ : Sub Γ Δ) := ∀ {a} (x : Var Γ a),
  (∃ y, σ x = .var y) ∨ (∃ i, a = .atom i ∧ σ x = .con 0)

def Kept (S : List Nat) (σ : Sub Γ Δ) (ρ : Ren Δ Γ) :=
  ∀ {a} (x : Var Γ a), (∃ y, σ x = .var y ∧ ρ y = x) ∨
    (∃ i, a = .atom i ∧ σ x = .con 0 ∧ x.level ∉ S)

theorem keep_cons {σ : Sub Γ Δ} {ρ : Ren Δ Γ} (a : Ty) (h : Kept T σ ρ)
    (p : ∀ n < Γ.length, n ∈ S → n ∈ T) :
    Kept S (slift (b := a) σ) (rlift ρ) := by
  intro b x
  cases x with
  | vz => exact Or.inl ⟨.vz,rfl,rfl⟩
  | vs x =>
    rcases h x with ⟨y,m,q⟩ | ⟨i,e,m,q⟩
    · exact Or.inl ⟨.vs y,congrArg (ren shift) m,congrArg Var.vs q⟩
    · exact Or.inr ⟨i,e,congrArg (ren shift) m,fun j => q (p _ x.lt j)⟩

theorem thin (Γ : Ctx) (S : List Nat) :
    ∃ Δ : Ctx, Δ ⊆ Γ ∧ (higher Δ).length ≤ (higher Γ).length ∧
      Δ.length ≤ (higher Γ).length + S.length ∧
      ∃ (σ : Sub Γ Δ) (ρ : Ren Δ Γ), Kept S σ ρ := by
  induction Γ generalizing S with
  | nil => exact ⟨[],by simp,Nat.le_refl _,Nat.zero_le _,empty,(fun x => x),by intro _ x; cases x⟩
  | cons a Γ ih =>
    cases a with
    | arr a b =>
      obtain ⟨Δ,m,h,d,σ,ρ,q⟩ := ih S
      refine ⟨(a ⇒ b) :: Δ,List.cons_subset_cons _ m,Nat.succ_le_succ h,?_,_,_,
        keep_cons _ q (fun _ _ z => z)⟩
      simp only [higher,List.length_cons]
      omega
    | atom i =>
      by_cases p : Γ.length ∈ S
      · obtain ⟨Δ,m,h,d,σ,ρ,q⟩ := ih (S.erase Γ.length)
        refine ⟨.atom i :: Δ,List.cons_subset_cons _ m,h,?_,_,_,
          keep_cons _ q (fun _ lt z => (List.mem_erase_of_ne (Nat.ne_of_lt lt)).mpr z)⟩
        rw [List.length_erase_of_mem p] at d
        have z := List.length_pos_of_mem p
        simp only [higher,List.length_cons]
        omega
      · obtain ⟨Δ,m,h,d,σ,ρ,q⟩ := ih S
        refine ⟨Δ,List.subset_cons_of_subset _ m,h,d,push (.con 0) σ,(fun x => .vs (ρ x)),?_⟩
        intro b x
        cases x with
        | vz => exact Or.inr ⟨i,rfl,rfl,p⟩
        | vs x =>
          rcases q x with ⟨y,e,z⟩ | other
          · exact Or.inl ⟨y,e,congrArg Var.vs z⟩
          · exact Or.inr other

theorem simple {σ : Sub Γ Δ} {ρ : Ren Δ Γ} (h : Kept S σ ρ) : Simple σ := by
  intro t i
  rcases h i with ⟨y,e,_⟩ | ⟨j,q,e,_⟩
  · exact Or.inl ⟨y,e⟩
  · exact Or.inr ⟨j,q,e⟩

theorem simple_lift {σ : Sub Γ Δ} (h : Simple σ) (b : Ty) :
    Simple (slift (b := b) σ) := by
  intro t i
  cases i with
  | vz => exact Or.inl ⟨.vz,rfl⟩
  | vs i =>
    rcases h i with ⟨y,e⟩ | ⟨j,q,e⟩
    · exact Or.inl ⟨.vs y,congrArg (ren shift) e⟩
    · exact Or.inr ⟨j,q,congrArg (ren shift) e⟩

theorem simple_comp {σ : Sub Γ Δ} {δ : Sub Δ Θ} (h : Simple σ) (k : Simple δ) :
    Simple (fun x => sub δ (σ x)) := by
  intro t x
  dsimp only
  rcases h x with ⟨y,e⟩ | ⟨j,q,e⟩
  · change σ x = Tm.var y at e
    rw [e]; exact k y
  · exact Or.inr ⟨j,q,congrArg (sub δ) e⟩

theorem reduce_context (F : Frame) (t : Tm Γ a) :
    ∃ Δ : Ctx, Δ ⊆ Γ ∧ (higher Δ).length ≤ (higher Γ).length ∧
      Δ.length ≤ (higher Γ).length + slots F Γ a ∧
      ∃ (σ : Sub Γ Δ) (ρ : Ren Δ Γ), Simple σ ∧ Agree F t (ren ρ (sub σ t)) := by
  obtain ⟨S,d,p⟩ := coordinates F t
  obtain ⟨Δ,m,h,l,σ,ρ,q⟩ := thin Γ S
  refine ⟨Δ,m,h,Nat.le_trans l (Nat.add_le_add_left d _),σ,ρ,simple q,?_⟩
  intro e f k
  rw [eval_ren,eval_sub]
  apply compose (itself F t e f k)
  refine p _ _ (fun i => compose (symmetric (k i)) (k i)) ?_ ?_
  · intro b c i
    rcases q i with ⟨y,r,z⟩ | ⟨_,impossible,_⟩
    · dsimp only at r z
      rw [r,eval,z]
    · cases impossible
  · intro j i u
    rcases q i with ⟨y,r,z⟩ | ⟨_,_,_,ne⟩
    · dsimp only at r z
      rw [r,eval,z]
    · exact False.elim (ne u)

end Matching.Ground
