import Plateau

/-! Reduce unrestricted matching to live variables introduced while
    the cut output is constant, inside a single stretch. -/
namespace Matching.Frontier
open StretchWidth Visibility Live

variable {Γ : Ctx} {a b : Ty} {m s : Mark} {K : Sig} {k : Nat} {P : Problem}

def allowance (j k : Nat) (v : Code) := score j v * k + k

theorem allowance_ok (C : Scope K Γ a) (t : Tm Γ a)
    (h : carried m s t ≤ C.rank * k) (p : recent s t ≤ k) :
    recent m t ≤ allowance (TargetAlphabet.marker K) k (C.see t) := by
  have z := Nat.mul_le_mul_right k (increases (C.to_full t)).1
  exact Nat.le_trans (split m s t) (Nat.add_le_add (Nat.le_trans h z) p)

theorem lift (t : Tm Γ a) (C : Scope K Γ a) (r : Roles Γ) (q : Bool)
    (pair : Paired m s Γ.length) (h : carried m s t ≤ C.rank * k)
    (p : check k C r q s t = true) :
    Local (allowance (TargetAlphabet.marker K) k (C.see t)) r q m t := by
  induction t generalizing s m q with
  | var x => exact allowance_ok C _ h (of_decide_eq_true p)
  | con => trivial
  | lam t ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at p
    exact ⟨allowance_ok C _ h p.1,ih C.under (more r q) q
      ⟨starts_more pair.1,pair.2⟩ (Nat.le_trans (earlier pair t) h) p.2⟩
  | app f t l u =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at p
    obtain ⟨d,b⟩ := right C r f t pair h p.1
    have a : carried m s f ≤ (C.left t).rank * k := by
      rw [Scope.rank,C.left_same]
      exact Nat.le_trans (left _ _ _ _) h
    exact ⟨allowance_ok C _ h p.1,l _ r false pair a p.2.1,
      u _ _ (fixed r f) d b p.2.2⟩

def AtMost (P : Problem) (k : Nat) :=
  ∃ σ : Candidate P, Solves P σ ∧ ∀ {a} (i : Var P.unknowns a),
    Long (σ i) ∧ check k (focus P σ i) closedRoles false none (σ i) = true

def budget (P : Problem) (k : Nat) :=
  allowance (TargetAlphabet.marker (alphabet P)) k (nf P.rhs)

theorem stretch (h : AtMost P k) : StretchWidth.Within P (budget P k) := by
  obtain ⟨σ,sol,w⟩ := h
  refine ⟨σ,sol,?_⟩
  intro a i
  have e : carried none none (σ i) ≤ (focus P σ i).rank * k := by
    have b : active (σ i) = [] := by simp [active]
    simp [carried,b]
  have l := lift _ _ _ _ ⟨Nat.le_refl _,fun _ => rfl⟩ e (w i).2
  rw [at_solution sol] at l
  exact ⟨(w i).1,l⟩

def Later (m s : Mark) (d : Nat) := m.getD d ≤ s.getD d ∧ (m = none → s = none)

theorem fewer (p : Later m s Γ.length) (t : Tm Γ a) : recent s t ≤ recent m t := by
  apply List.Nodup.length_le_of_subset (List.Pairwise.filter _ (unique t))
  intro i h
  obtain ⟨u,z⟩ := List.mem_filter.mp h
  apply List.mem_filter.mpr
  refine ⟨u,?_⟩
  cases m with
  | none => simp [p.2 rfl,fresh] at z
  | some d =>
    cases s with
    | none => cases z
    | some j => exact decide_eq_true (Nat.le_trans (show d ≤ j from p.1)
        (of_decide_eq_true z))

theorem later_more (h : Later m s Γ.length) : Later m s (a :: Γ).length := by
  cases m with
  | none => rw [h.2 rfl]; exact ⟨Nat.le_refl _,fun _ => rfl⟩
  | some n =>
    cases s with
    | none => exact ⟨Nat.le_succ_of_le h.1,by simp⟩
    | some d => exact h

theorem refines (t : Tm Γ a) (C : Scope K Γ a) (r : Roles Γ) (q : Bool)
    (v : starts m Γ.length) (h : Later m s Γ.length) (p : Local k r q m t) :
    check k C r q s t = true := by
  induction t generalizing s m q with
  | var => exact decide_eq_true (Nat.le_trans (fewer h _) p)
  | con => rfl
  | @lam a Γ b t ih =>
    exact (Bool.and_eq_true _ _).mpr ⟨decide_eq_true (Nat.le_trans (fewer h _) p.1),
      ih _ _ _ (starts_more v) (later_more h) p.2⟩
  | @app Γ a b f t l u =>
    have w : Later (enter r m f) (follow C r s f) Γ.length := by
      rw [enter,follow]
      split
      · exact ⟨Nat.le_refl _,fun _ => rfl⟩
      · split
        · exact ⟨h.1,by simp⟩
        · exact ⟨v,by simp⟩
    exact (Bool.and_eq_true _ _).mpr ⟨decide_eq_true (Nat.le_trans (fewer h _) p.1),
      (Bool.and_eq_true _ _).mpr ⟨l _ _ _ v h p.2.1,u _ _ _ (starts_arg v _ f) w p.2.2⟩⟩

theorem from_stretch (h : StretchWidth.Within P k) : AtMost P k := by
  obtain ⟨σ,sol,w⟩ := h
  exact ⟨σ,sol,fun i => ⟨(w i).1,refines _ _ _ _ (Nat.le_refl _)
    ⟨Nat.le_refl _,fun _ => rfl⟩ (w i).2⟩⟩

theorem necessary (h : ExistsWidth P k) : AtMost P k :=
  from_stretch (StretchWidth.necessary h)

def solve (P : Problem) (k : Nat) := StretchWidth.solve P (budget P k)

theorem decision (f : Problem → Nat) (h : ∀ P, Solvable P → AtMost P (f P)) (P : Problem) :
    solve P (f P) = true ↔ Solvable P :=
  ⟨StretchWidth.sound,fun s => covers (stretch (h P s))⟩

end Matching.Frontier
