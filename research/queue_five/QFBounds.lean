import QFEquation

/-! # Exact maximum subterm orders and pure solutions -/

namespace Matching.Adversary.Five

variable {Γ : Ctx} {a b : Ty} {m : Nat} (M : Queue.Machine m)

theorem mult_printed : Printed (Powers.mult (Γ := Γ)) :=
  .lam (by decide) (.lam (by decide) (.lam (by decide)
    (.app (.var _ (by decide)) (.app (.var _ (by decide)) (.var _ (by decide))))))

theorem two_printed : Printed (Powers.numeral (Γ := Γ) 2) :=
  .lam (by decide) (.lam (by decide)
    (.app (.var _ (by decide)) (.app (.var _ (by decide)) (.var _ (by decide)))))

theorem combine_printed (l : List (Tm Γ Ch)) (h : ∀ t ∈ l, Printed t) :
    Printed (combine l) := by
  induction l with
  | nil => exact two_printed
  | cons t l ih =>
    exact .app (.app mult_printed (h _ (.head _))) (ih (fun a e => h a (.tail _ e)))

theorem lhs_printed : Printed (equation M).lhs := by
  apply combine_printed (factors M)
  intro t h
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp h
  exact (row M r).ok

theorem arg_peak (f : Tm Γ (a ⇒ b)) (x : Tm Γ a) :
    peak x ≤ peak (.app f x) :=
  Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)

theorem factor_peak (l : List (Tm Γ Ch)) {t : Tm Γ Ch} (h : t ∈ l) :
    peak t ≤ peak (combine l) := by
  induction l with
  | nil => cases h
  | cons u l ih =>
    rcases List.mem_cons.mp h with rfl|g
    · exact Nat.le_trans (arg_peak Powers.mult t) (app_peak _ _)
    · exact Nat.le_trans (ih g) (arg_peak _ _)

theorem feed_peak (r : Row m) (l : Alphabet M) (x : Piece (InRow Γ) (unknown l)) :
    peak x.term ≤ peak (feed M r l x).term := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons p l ih =>
    exact Nat.le_trans (app_peak _ _) (ih
      (ap (a := portTy p) (b := unknown l) x (specialize (template M r p))))

theorem row_peak (r : Row m) : peak (row M r).term = 5 := by
  apply Nat.le_antisymm (row M r).ok.bound
  have h : 5 ≤ peak (feed M r (ports M) (hole M)).term := by
    rw [← order_five M]
    exact Nat.le_trans (type_peak (hole M).term) (feed_peak _ _ _ _)
  let f : Piece (InRow (Only M)) RootTy := specialize (startCode M r)
  have s := Nat.le_trans h (arg_peak f.term (feed M r (ports M) (hole M)).term)
  exact Nat.le_trans (Nat.le_trans s (lam_peak _)) (lam_peak _)

theorem left_peak : peak (equation M).lhs = 5 := by
  apply Nat.le_antisymm (lhs_printed M).bound
  have mem : (row M (.inl .spine)).term ∈ factors M :=
    List.mem_map.mpr ⟨_,(row_basic .spine).mpr trivial,rfl⟩
  rw [← row_peak M (.inl .spine)]
  exact factor_peak _ mem

theorem right_peak : peak (equation M).rhs = 3 := rfl

def Restricted (P : Problem) :=
  P.alphabet = [] ∧
  (∃ a, P.unknowns = [a] ∧ Arena.Pure a ∧ a.order = 5) ∧
  P.result = Ch ∧ HEq P.rhs (Powers.numeral (Γ := []) 2) ∧
  everyPure P.lhs ∧ everyPure P.rhs ∧ peak P.lhs = 5 ∧ peak P.rhs = 3

def PureSolvable (P : Problem) :=
  ∃ σ : Candidate P, Solves P σ ∧ ∀ {a} (i : Var P.unknowns a),
    everyPure (σ i) ∧ symbols (σ i) = [] ∧ peak (σ i) = 5

theorem shape : Restricted (equation M) := by
  refine ⟨?_,⟨GoalTy M,rfl,(mono_iff _).mp (unknown_limit (ports M)).1,order_five M⟩,
    rfl,HEq.rfl,(lhs_printed M).pure,two_printed.pure,left_peak M,right_peak M⟩
  unfold Problem.alphabet
  rw [(lhs_printed M).no_constants]
  rfl

theorem pure_reduction : Queue.acceptsQueue M ↔ PureSolvable (equation M) := by
  constructor
  · intro h
    obtain ⟨X,ok⟩ := provide M h
    refine ⟨_,ok,?_⟩
    intro a i
    change Var (Only M) a at i
    cases i with
    | vz =>
      have le : 5 ≤ peak X.term := by
        rw [← order_five M]
        exact type_peak X.term
      exact ⟨X.ok.pure,X.ok.no_constants,Nat.le_antisymm X.ok.bound le⟩
    | vs j => cases j
  · rintro ⟨σ,e,_⟩
    exact extract M ⟨σ,e⟩

end Matching.Adversary.Five
