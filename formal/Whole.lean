import LiveDecision

/-! Permit arbitrary typed constants in a width-constrained solution.
    Replacing an entire neutral subtree by a ground spare only removes
    references. The width is measured on long normal components. -/
namespace Matching.Live
open Ground

variable {Γ : Ctx} {a b : Ty} {n : Nat} {P : Problem}

def Reduced (K : Sig) (n : Nat) (t : Tm Γ a) (F : Tm Γ a → Prop) :=
  ∃ v, Conv (trim K t) v ∧ F v ∧ Uses K v ∧ narrow n v = true ∧ refs v ⊆ refs t

theorem reduce (K : Sig) (t : Tm Γ a) (w : narrow n t = true) :
    (Long t → Reduced K n t Long) ∧
    (Head t → Reduced K n t Head ∨ Conv (trim K t) (spare Γ a)) := by
  induction t with
  | var x =>
    refine ⟨?_,fun h => Or.inl ⟨_,.refl _,h,trivial,w,fun _ p => p⟩⟩
    exact fun h => ⟨_,.refl _,h,trivial,w,fun _ p => p⟩
  | @con Γ a i =>
    by_cases e : (a,i) ∈ K
    · have q : Conv (trim K (.con i : Tm Γ a)) (.con i) := by
        rw [trim,ite_eq_left e]; exact .refl _
      exact ⟨fun h => ⟨_,q,h,Or.inl e,w,fun _ p => p⟩,
        fun h => Or.inl ⟨_,q,h,Or.inl e,w,fun _ p => p⟩⟩
    · have q : Conv (trim K (.con i : Tm Γ a)) (spare Γ a) := by
        rw [trim,ite_eq_right e]; exact .refl _
      refine ⟨?_,fun _ => Or.inr q⟩
      intro h
      cases h
      exact ⟨.con 0,q,.base (.con _),Or.inr ⟨_,rfl,rfl⟩,rfl,fun _ p => p⟩
  | @lam a Γ b t ih =>
    refine ⟨?_,by intro h; cases h⟩
    intro h
    cases h with
    | lam l =>
      obtain ⟨u,e,m,g,p,k⟩ := (ih ((Bool.and_eq_true _ _).mp w).2).1 l
      have s : refs (.lam u) ⊆ refs (.lam t) := by
        intro i y
        obtain ⟨x,z⟩ := List.mem_filter.mp y
        exact List.mem_filter.mpr ⟨k x,z⟩
      exact ⟨.lam u,.lam e,.lam m,g,(Bool.and_eq_true _ _).mpr
        ⟨decide_eq_true (Nat.le_trans (width_mono s) (root w)),p⟩,s⟩
  | @app Γ a b f t ihf iht =>
    have step : Head (.app f t) →
        Reduced K n (.app f t) Head ∨ Conv (trim K (.app f t)) (spare Γ b) := by
      intro h
      cases h with
      | app hf ht =>
        have p := root w
        simp only [narrow,Bool.and_eq_true] at w
        obtain ⟨v,q,l,g,d,m⟩ := (iht w.2.2).1 ht
        rcases (ihf w.2.1).2 hf with ⟨u,e,c,r,s,j⟩ | e
        · have a : refs (.app u v) ⊆ refs (.app f t) := by
            rw [refs,refs]
            intro i z
            exact List.mem_append.mpr ((List.mem_append.mp z).imp (fun h => j h) (fun h => m h))
          exact Or.inl ⟨.app u v,.app e q,.app c l,⟨r,g⟩,(Bool.and_eq_true _ _).mpr
            ⟨decide_eq_true (Nat.le_trans (width_mono a) p),(Bool.and_eq_true _ _).mpr ⟨s,d⟩⟩,a⟩
        · exact Or.inr ((Conv.app e q).trans (app_spare v))
    refine ⟨?_,step⟩
    intro h
    cases h with
    | base l =>
      rcases step l with ⟨v,q,m,g,d,k⟩ | e
      · exact ⟨_,q,.base m,g,d,k⟩
      · exact ⟨.con 0,e,.base (.con _),Or.inr ⟨_,rfl,rfl⟩,rfl,List.nil_subset _⟩

def AllLong (σ : Sub Γ []) (n : Nat) :=
  ∀ {a} (i : Var Γ a), Long (σ i) ∧ narrow n (σ i) = true

theorem reduce_all (P : Problem) (σ : Sub Γ []) (h : AllLong σ n) :
    ∃ τ : Sub Γ [], Available P n τ ∧
      ∀ {a} (x : Var Γ a), Conv (trim P.alphabet (σ x)) (τ x) := by
  induction Γ with
  | nil => refine ⟨empty,?_,?_⟩ <;> intro a i <;> cases i
  | cons a Γ ih =>
    obtain ⟨τ,k,m⟩ := ih (fun i => σ (.vs i)) (fun i => h (.vs i))
    obtain ⟨u,e,l,g,p,_⟩ := (reduce P.alphabet (σ .vz) (h .vz).2).1 (h .vz).1
    refine ⟨push u τ,?_,?_⟩
    · intro b i
      cases i with
      | vz => exact ⟨l,g,p⟩
      | vs i => exact k i
    · intro b i
      cases i with
      | vz => exact e
      | vs i => exact m i

def ExistsWidth (P : Problem) (n : Nat) := ∃ σ, Solves P σ ∧ AllLong σ n

theorem exact_width (P : Problem) (n : Nat) : solve P n = true ↔ ExistsWidth P n := by
  rw [solve_iff]
  constructor
  · rintro ⟨σ,e,h⟩
    exact ⟨σ,e,fun i => ⟨(h i).1,(h i).2.2⟩⟩
  · rintro ⟨σ,e,h⟩
    obtain ⟨τ,g,q⟩ := reduce_all P σ h
    have s := Conv.trimmed e P.alphabet
    have vl : symbols P.lhs ⊆ P.alphabet := fun _ r => List.mem_append_left _ r
    have vr : symbols P.rhs ⊆ P.alphabet := fun _ r => List.mem_append_right _ r
    rw [trim_sub,trim_fix vl,trim_fix vr] at s
    have z := sub_congr P.lhs (fun x => trim P.alphabet (σ x)) τ q
    exact ⟨τ,z.symm.trans s,g⟩

theorem width_decision (bound : Problem → Nat)
    (h : ∀ P, Solvable P → ExistsWidth P (bound P)) (P : Problem) :
    solve P (bound P) = true ↔ Solvable P := by
  rw [exact_width]
  exact ⟨fun ⟨σ,s,_⟩ => ⟨σ,s⟩,h P⟩

def functions : Ctx → List Nat
  | [] => []
  | .atom _ :: Γ => functions Γ
  | .arr _ _ :: Γ => Γ.length :: functions Γ

theorem in_functions (i : Var Γ (a ⇒ b)) : i.level ∈ functions Γ := by
  induction Γ with
  | nil => cases i
  | cons t Γ ih =>
    cases i with
    | vz => exact List.mem_cons_self
    | vs x =>
      cases t with
      | atom => exact ih x
      | arr => exact List.mem_cons_of_mem _ (ih x)

theorem functions_length (Γ : Ctx) : (functions Γ).length = (higher Γ).length := by
  induction Γ with
  | nil => rfl
  | cons t Γ ih => cases t <;> simp only [functions,higher,List.length_cons,ih]

theorem by_context (t : Tm Γ a) : width t ≤ (higher Γ).length := by
  rw [← functions_length]
  apply (unique t).length_le_of_subset
  intro j p
  obtain ⟨_,_,x,rfl⟩ := owner (mem.mp p)
  exact in_functions x

theorem by_expense (t : Tm Γ a) (p : (higher Γ).length + expense t ≤ n) :
    narrow n t = true := by
  have y := decide_eq_true (Nat.le_trans (by_context t)
    (Nat.le_trans (Nat.le_add_right _ _) p))
  induction t with
  | var => exact y
  | con => rfl
  | app f t l r =>
    rw [expense] at p
    refine (Bool.and_eq_true _ _).mpr ⟨y,(Bool.and_eq_true _ _).mpr ⟨?_,?_⟩⟩
    · exact l (by omega) (decide_eq_true (Nat.le_trans (by_context _) (by omega)))
    · exact r (by omega) (decide_eq_true (Nat.le_trans (by_context _) (by omega)))
  | lam t ih =>
    rw [expense] at p
    refine (Bool.and_eq_true _ _).mpr ⟨y,ih ?_ ?_⟩
    · rw [higher_cons]; omega
    · apply decide_eq_true
      exact Nat.le_trans (by_context _) (by rw [higher_cons]; omega)

theorem from_expense (p : Affordable P n) : solve P n = true := by
  obtain ⟨σ,s,h⟩ := p
  refine (exact_width _ _).mpr ⟨σ,s,?_⟩
  intro a i
  obtain ⟨l,_,d⟩ := h i
  exact ⟨l,by_expense _ (by simpa only [higher,List.length_nil,Nat.zero_add] using d)⟩

end Matching.Live
