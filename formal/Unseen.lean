import ProjectionList
import Mixed

/-! Each stage replaces the seen unknowns together. A new stage
    can become possible once a previously hidden call is exposed. -/
namespace Matching.Exposure

variable {Γ : Ctx} {a b : Ty} {P Q : Problem} {l : List Nat} {r : Tm [] b}

theorem remains (l : List Nat) (r : Tm [] b) (Γ : Ctx) :
    (batch l r Γ).rest ⊆ Γ ∧ (batch l r Γ).rest.length ≤ Γ.length := by
  induction Γ with
  | nil => exact ⟨fun _ m => m,Nat.le_refl _⟩
  | cons a Γ ih =>
    rw [batch]
    split
    · exact ⟨fun _ m => List.mem_cons_of_mem _ (ih.1 m),Nat.le_succ_of_le ih.2⟩
    · exact ⟨List.cons_subset_cons _ ih.1,Nat.succ_le_succ ih.2⟩

theorem shorter {i : Var Γ a} (h : i.level ∈ l) (r : Tm [] b) :
    (batch l r Γ).rest.length < Γ.length := by
  induction i with
  | vz =>
    rw [Var.level] at h
    rw [batch,ite_eq_left h]
    apply Nat.succ_le_succ
    simp only [assign]
    exact (remains l r _).2
  | vs i ih =>
    rw [batch]
    split
    · apply Nat.succ_le_succ
      simp only [assign]
      exact (remains l r _).2
    · exact Nat.succ_lt_succ (ih h)

theorem unchanged {Γ : Ctx} (h : ∀ {a} (i : Var Γ a), i.level ∉ l) (r : Tm [] b) :
    (batch l r Γ).rest = Γ := by
  induction Γ with
  | nil => rfl
  | cons a Γ ih =>
    rw [batch,ite_eq_right (show Γ.length ∉ l from h .vz)]
    exact congrArg (List.cons a) (ih (fun j => h (.vs j)))

/-- Inspect the remaining types without generating any terms. -/
def pending (l : List Nat) : Ctx → Ctx
  | [] => []
  | a :: Γ => if Γ.length ∈ l then pending l Γ else a :: pending l Γ

theorem pending_eq (l : List Nat) (Γ : Ctx) (r : Tm [] b) :
    pending l Γ = (batch l r Γ).rest := by
  induction Γ with
  | nil => rfl
  | cons a Γ ih =>
    rw [pending,batch,ih]
    split <;> rfl

def rest (P : Problem) := pending (visible P) P.unknowns

theorem rest_eq (P : Problem) : rest P = (splitAll P).rest := pending_eq _ _ _

def hidden (P : Problem) := (rest P).length == P.unknowns.length

theorem hidden_iff : hidden P = true ↔ ∀ {a} (i : Var P.unknowns a), i.level ∉ visible P := by
  rw [hidden,rest_eq,beq_iff_eq]
  constructor
  · intro e _ i h
    exact (Nat.ne_of_lt (shorter (i := i) h P.rhs)) e
  · intro h
    exact congrArg List.length (unchanged h _)

def stage (P : Problem) : List Problem :=
  (splitAll P).choices.map fun τ => Focus.problem (sub τ P.lhs) P.rhs

theorem stage_iff : (∃ Q ∈ stage P, Solvable Q) ↔ Solvable P := by
  constructor
  · rintro ⟨Q,g,s⟩
    obtain ⟨τ,_,rfl⟩ := List.mem_map.mp g
    obtain ⟨ρ,e⟩ := s
    change Conv (sub ρ (sub τ P.lhs)) P.rhs at e
    erw [sub_sub] at e
    exact ⟨_,e⟩
  · rintro ⟨σ,s⟩
    obtain ⟨τ,m,ρ,e⟩ := every s
    refine ⟨_,List.mem_map.mpr ⟨_,m,rfl⟩,ρ,?_⟩
    change Conv (sub ρ (sub τ P.lhs)) P.rhs
    erw [sub_sub]
    exact (sub_congr P.lhs σ _ e).symm.trans s

theorem listed_stage (m : Q ∈ stage P) : Q.unknowns = (splitAll P).rest := by
  obtain ⟨τ,_,rfl⟩ := List.mem_map.mp m
  rfl

theorem reduction (m : Q ∈ stage P) (p : hidden P ≠ true) :
    Q.unknowns.length < P.unknowns.length := by
  rw [listed_stage m]
  have k : (splitAll P).rest.length ≤ P.unknowns.length := (remains (visible P) P.rhs P.unknowns).2
  rw [hidden,rest_eq] at p
  exact Nat.lt_of_le_of_ne k (fun e => p (beq_iff_eq.mpr e))

def descend : Nat → Problem → List Problem
  | 0, P => [P]
  | j+1, P => if hidden P then [P] else (stage P).flatMap (descend j)

def residuals (P : Problem) := descend P.unknowns.length P

theorem descend_iff (n : Nat) (P : Problem) : (∃ Q ∈ descend n P, Solvable Q) ↔ Solvable P := by
  induction n generalizing P with
  | zero => simp [descend]
  | succ n ih =>
    rw [descend]
    split
    · simp
    simp only [List.mem_flatMap]
    refine Iff.trans ?_ stage_iff
    constructor
    · rintro ⟨Q,⟨R,m,q⟩,s⟩
      exact ⟨R,m,(ih R).mp ⟨Q,q,s⟩⟩
    · rintro ⟨R,m,s⟩
      obtain ⟨Q,q,u⟩ := (ih R).mpr s
      exact ⟨Q,⟨R,m,q⟩,u⟩

theorem reduced : (∃ Q ∈ residuals P, Solvable Q) ↔ Solvable P :=
  descend_iff _ _

theorem ends {n : Nat} (d : P.unknowns.length ≤ n) (m : Q ∈ descend n P) :
    hidden Q = true ∧ Q.unknowns ⊆ (splitAll P).rest := by
  have done {P : Problem} (h : hidden P = true) (e : Q ∈ [P]) :
      hidden Q = true ∧ Q.unknowns ⊆ (splitAll P).rest := by
    rw [List.mem_singleton.mp e]
    refine ⟨h,?_⟩
    unfold splitAll
    rw [unchanged (hidden_iff.mp h)]
    exact fun _ w => w
  induction n generalizing P with
  | zero =>
    apply done _ m
    apply hidden_iff.mpr
    intro _ i
    exact False.elim (Nat.not_lt_zero i.level (Nat.lt_of_lt_of_le i.lt d))
  | succ n ih =>
    rw [descend] at m
    split at m
    · next h => exact done h m
    · next h =>
      obtain ⟨R,v,w⟩ := List.mem_flatMap.mp m
      have z := reduction v h
      obtain ⟨p,q⟩ := ih (P := R) (by omega) w
      rw [← listed_stage v]
      exact ⟨p,fun _ x => (remains _ _ _).1 (q x)⟩

theorem unseen (m : Q ∈ residuals P) :
    hidden Q = true ∧ Q.unknowns ⊆ (splitAll P).rest :=
  ends (Nat.le_refl _) m

end Matching.Exposure
