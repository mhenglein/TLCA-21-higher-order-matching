import Colors

/-! Restore the serials of the ground constants. They do not affect
    the set of free function variables. -/
namespace Matching.Cellular
open Live Ground

variable {Γ Δ : Ctx} {a b : Ty} {n : Nat}

def Paired (σ τ : Sub Γ Δ) :=
  ∀ {a} (x : Var Γ a), (∃ y, σ x = .var y ∧ τ x = .var y) ∨
    ∃ i r, a = .atom i ∧ σ x = .con r ∧ τ x = .con 0

theorem up {σ τ : Sub Γ Δ} (p : Paired σ τ) (b : Ty) :
    Paired (slift (b := b) σ) (slift τ) := by
  intro a x
  cases x with
  | vz => exact Or.inl ⟨_,rfl,rfl⟩
  | vs x =>
    rcases p x with ⟨y,h,e⟩ | ⟨i,r,j,h,e⟩
    · exact Or.inl ⟨.vs y,congrArg (ren shift) h,congrArg (ren shift) e⟩
    · exact Or.inr ⟨i,r,j,congrArg (ren shift) h,congrArg (ren shift) e⟩

theorem agree (t : Tm Γ a) {σ τ : Sub Γ Δ} (p : Paired σ τ) :
    refs (sub σ t) = refs (sub τ t) ∧
    (Long t → Long (sub σ t)) ∧ (Head t → Head (sub σ t)) := by
  induction t generalizing Δ with
  | var x =>
    rcases p x with ⟨y,h,e⟩ | ⟨i,r,j,h,e⟩
    · dsimp only at h e; rw [sub,sub,h,e]
      exact ⟨rfl,by intro k; cases k; exact .base (.var _),fun _ => .var _⟩
    · subst j
      dsimp only at h e; rw [sub,sub,h,e]
      exact ⟨rfl,fun _ => .base (.con _),fun _ => .con _⟩
  | con => exact ⟨rfl,by intro h; cases h; exact .base (.con _),fun _ => .con _⟩
  | lam t ih =>
    obtain ⟨eq,l,_⟩ := ih (up p _)
    refine ⟨by rw [sub,sub,refs,refs,eq],?_,by intro h; cases h⟩
    intro h
    cases h with | lam k => exact .lam (l k)
  | app f u l r =>
    obtain ⟨e,_,h⟩ := l p
    obtain ⟨d,t,_⟩ := r p
    have z : Head (.app f u) → Head (sub σ (.app f u)) := by
      intro q; cases q with | app m j => exact .app (h m) (t j)
    refine ⟨by rw [sub,sub,refs,refs,e,d],?_,z⟩
    intro q
    cases q with | base y => exact .base (z y)

theorem equal_width (t : Tm Γ a) {σ τ : Sub Γ Δ} (p : Paired σ τ) :
    width (sub σ t) = width (sub τ t) := by
  simp only [width,active,(agree t p).1]

theorem equal_narrow (t : Tm Γ a) {σ τ : Sub Γ Δ} (p : Paired σ τ) :
    narrow n (sub σ t) = narrow n (sub τ t) := by
  induction t generalizing Δ with
  | var x =>
    rcases p x with ⟨y,h,e⟩ | ⟨_,_,_,h,e⟩ <;> dsimp only at h e <;> rw [sub,sub,h,e] <;> rfl
  | con => rfl
  | app f u l r =>
    have h := equal_width (.app f u) p
    rw [sub,sub] at h
    rw [sub,sub,narrow,narrow,h,l p,r p]
  | lam t ih =>
    have h := equal_width (.lam t) p
    rw [sub,sub] at h
    rw [sub,sub,narrow,narrow,h,ih (up p _)]

theorem close_plain {σ : Sub Γ []} (p : Plain Γ σ)
    (t : Tm Γ a) (l : Long t) (q : narrow n t = true) :
    Long (sub σ t) ∧ narrow n (sub σ t) = true := by
  let τ : Sub Γ [] := fun _ => .con 0
  have h : Paired σ τ := by
    intro a x
    obtain ⟨i,r,j,y⟩ := p x
    exact Or.inr ⟨i,r,j,y,rfl⟩
  refine ⟨(agree t h).2.1 l,?_⟩
  rw [equal_narrow t h]
  exact subs t (fun x => Or.inr ⟨_,(p x).choose_spec.choose_spec.1,rfl⟩) q

def Improves (t u : Tm [] a) :=
  ∀ (i : Nat) (c : Color), Le i a (value c t nil) (value c u nil)

/-- One bounded term simultaneously preserves every positive bit test
    for every coloring and every distinguished atom. -/
theorem uniform (t : Tm [] a) (d : cap a ≤ n) :
    ∃ u : Tm [] a, Long u ∧ narrow n u = true ∧ Improves t u := by
  obtain ⟨Γ,σ,s,p,l,h,z⟩ := supply (symbols t)
  obtain ⟨v,e⟩ := expose t s h (fun x => nomatch x) (fun x => x)
  obtain ⟨w,q,r,_⟩ := normal_exists v
  have all (b : Ty) (x : Var Γ b) : cap b = 0 := by
    obtain ⟨_,_,eq,_⟩ := p x
    rw [eq]; rfl
  have le : a.arity ≤ cap a := by
    induction a with
    | atom => exact Nat.le_refl _
    | arr a b _ ih => rw [Ty.arity,cap]; omega
  have room : space Γ a n := by
    rw [space,l]
    exact ⟨by simpa using d,fun x => by simpa [all _ x] using Nat.le_trans le d⟩
  obtain ⟨u,m,thin,k⟩ := make a _ ((ready (i := a.result) w).1 r) room
  obtain ⟨ll,ww⟩ := close_plain p u m thin
  refine ⟨sub σ u,ll,ww,fun i c => ?_⟩
  by_cases ha : a.result = i
  · subst i
    have y : run w (s c) = value c t nil := (q.symm.semantic off (raw (s c))).trans
      (e c (raw nil) (raw (s c)) (fun x => nomatch x) (fun _ => rfl))
    have y' : value c (sub σ u) nil = value c u (s c) := by
      rw [value,eval_sub,value]
      congr 1
      funext _ x
      exact (z c x).symm
    rw [← y,y']
    exact chain (k (s c)) (brighter c a.result u (s c))
  · exact ignored ha

end Matching.Cellular
