import Live
namespace Matching.Live
open Ground Saturation

variable {Γ Δ : Ctx} {a b : Ty} {n j : Nat} {σ : Sub Γ Δ} {φ : Nat → Nat}

theorem width_le (t : Tm Γ a) (s : Simple σ) : width (sub σ t) ≤ width t := by
  have subl : active (sub σ t) ⊆ (active t).map (mapping σ) := by
    intro x h
    obtain ⟨i,k,q⟩ := (change_refs t s (moves s)).mp (mem.mp h)
    exact List.mem_map.mpr ⟨i,mem.mpr k,q⟩
  exact Nat.le_trans ((unique _).length_le_of_subset subl) (Nat.le_of_eq (List.length_map _))

theorem subs (t : Tm Γ a) (s : Simple σ) (h : narrow n t = true) :
    narrow n (sub σ t) = true := by
  induction t generalizing Δ with
  | var i =>
    have p := Nat.le_trans (width_le _ s) (root h)
    rcases s i with ⟨y,e⟩ | ⟨_,_,e⟩ <;> dsimp only at e <;> rw [sub,e] at p ⊢
    · exact decide_eq_true p
    · exact rfl
  | con => rfl
  | app f t ihf iht =>
    have p := Nat.le_trans (width_le _ s) (root h)
    simp only [narrow,Bool.and_eq_true] at h
    exact (Bool.and_eq_true _ _).mpr ⟨decide_eq_true p,(Bool.and_eq_true _ _).mpr
      ⟨ihf s h.2.1,iht s h.2.2⟩⟩
  | lam t ih =>
    have p := Nat.le_trans (width_le _ s) (root h)
    exact (Bool.and_eq_true _ _).mpr
      ⟨decide_eq_true p,ih (simple_lift s _) ((Bool.and_eq_true _ _).mp h).2⟩

def Back (σ : Sub Γ Δ) (ψ : Nat → Nat) :=
  ∀ {b c} (i : Var Γ (b ⇒ c)), ∃ j, σ i = .var j ∧ ψ j.level = i.level

theorem back_lift (h : Back σ φ) : Back (slift (b := a) σ) (up Δ Γ φ) := by
  intro b c x
  cases x with
  | vz => exact ⟨.vz,rfl,by simp [up,Var.level]⟩
  | vs x =>
    obtain ⟨y,e,l⟩ := h x
    exact ⟨.vs y,congrArg (ren shift) e,by rw [Var.level,up,ite_eq_right (Nat.ne_of_lt y.lt)]; exact l⟩

theorem width_ge (t : Tm Γ a) (s : Simple σ) (b : Back σ φ) :
    width t ≤ width (sub σ t) := by
  have subl : active t ⊆ (active (sub σ t)).map φ := by
    intro x h
    have p := mem.mp h
    obtain ⟨_,_,i,rfl⟩ := owner p
    obtain ⟨v,e,q⟩ := b i
    refine List.mem_map.mpr ⟨v.level,mem.mpr ((change_refs t s (moves s)).mpr
      ⟨_,p,?_⟩),q⟩
    dsimp only at e
    rw [maps,e,index]
  exact Nat.le_trans ((unique _).length_le_of_subset subl) (Nat.le_of_eq (List.length_map _))

theorem reflect (t : Tm Γ a) (s : Simple σ) (b : Back σ φ) (h : narrow n (sub σ t) = true) :
    narrow n t = true := by
  induction t generalizing Δ φ with
  | var i => exact decide_eq_true (Nat.le_trans (width_ge _ s b) (root h))
  | con => rfl
  | app f t ihf iht =>
    have p := Nat.le_trans (width_ge _ s b) (root h)
    simp only [sub,narrow,Bool.and_eq_true] at h
    exact (Bool.and_eq_true _ _).mpr ⟨decide_eq_true p,(Bool.and_eq_true _ _).mpr
      ⟨ihf s b h.2.1,iht s b h.2.2⟩⟩
  | lam t ih =>
    have p := Nat.le_trans (width_ge _ s b) (root h)
    exact (Bool.and_eq_true _ _).mpr
      ⟨decide_eq_true p,ih (simple_lift s _) (back_lift b) ((Bool.and_eq_true _ _).mp h).2⟩

def asSub (ρ : Ren Γ Δ) : Sub Γ Δ := fun i => .var (ρ i)
theorem simple_ren (ρ : Ren Γ Δ) : Simple (asSub ρ) := fun i => Or.inl ⟨ρ i,rfl⟩
theorem as_ren (t : Tm Γ a) (ρ : Ren Γ Δ) : sub (asSub ρ) t = ren ρ t := by
  have e := sub_ren t ρ vars
  rw [sub_id] at e
  exact e.symm

theorem ren_narrow (t : Tm Γ a) (ρ : Ren Γ Δ) (p : narrow n t = true) :
    narrow n (ren ρ t) = true := by
  rw [← as_ren]
  exact subs t (simple_ren ρ) p

theorem width_mono {t v : Tm Γ a} (s : refs v ⊆ refs t) : width v ≤ width t :=
  (unique v).length_le_of_subset (fun _ h => mem.mpr (s (mem.mp h)))

end Matching.Live
