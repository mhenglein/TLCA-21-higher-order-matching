import Together
import Tight

/-! The bounds hold for all prices on the same solution. Nonleaf
    prices work on every smallest canonical answer. For leaves we
    break ties in favour of the designated spare of each atom. -/
namespace Matching.Tally
open Visibility Interpolation AtomPath

variable {P : Problem} {w : Price} {σ : Candidate P}

def Trimmed (P : Problem) (t : Answer P) :=
  Least P t ∧ ∀ u, Least P u → extra (code t) ≤ extra (code u)

theorem trimmed_exists (p : Solvable P) : ∃ t, Trimmed P t := by
  obtain ⟨t,h⟩ := least_exists p
  suffices ∀ k, ∀ t, Least P t → extra (code t) ≤ k → ∃ u, Trimmed P u from
    this _ t h (Nat.le_refl _)
  intro k
  induction k with
  | zero =>
    intro t a b
    exact ⟨t,a,fun _ _ => Nat.le_trans b (Nat.zero_le _)⟩
  | succ k ih =>
    intro t a b
    by_cases e : ∃ u, Least P u ∧ extra (code u) ≤ k
    · obtain ⟨u,hu,l⟩ := e
      exact ih u hu l
    · refine ⟨t,a,?_⟩
      intro u hu
      have z : ¬ extra (code u) ≤ k := fun l => e ⟨u,hu,l⟩
      omega

theorem nonleaf (l : Normal σ) (m : Least P (pack P.result σ)) (h : FreeLeaves w) :
    mass w σ ≤ total w P.result (nf P.rhs) := by
  apply Nat.le_of_not_gt
  intro high
  have s : Solves P σ := (unpack P.lhs σ).symm.trans m.1.2
  obtain ⟨u,f,_,_,less⟩ := reduce (fun i => h i _) σ l s high
  exact Nat.not_lt_of_ge (m.2 u f) (less h)

theorem histogram (l : Normal σ) (m : Trimmed P (pack P.result σ)) (h : FreeSpare w) :
    mass w σ ≤ total w P.result (nf P.rhs) := by
  apply Nat.le_of_not_gt
  intro high
  have s : Solves P σ := (unpack P.lhs σ).symm.trans m.1.1.2
  obtain ⟨u,f,le,less,_⟩ := reduce h σ l s high
  have least : Least P u := ⟨f,fun v p => Nat.le_trans le (m.1.2 v p)⟩
  exact Nat.not_lt_of_ge (m.2 u least) less

theorem simultaneous (P : Problem) :
    Solvable P ↔ ∃ σ : Candidate P, Solves P σ ∧ Normal σ ∧ Least P (pack P.result σ) ∧
      ∀ w, FreeSpare w → mass w σ ≤ total w P.result (nf P.rhs) := by
  constructor
  · intro s
    obtain ⟨t,m⟩ := trimmed_exists s
    obtain ⟨⟨σ,rfl,l⟩,p⟩ := m.1.1
    exact ⟨σ,(unpack P.lhs σ).symm.trans p,l,m.1,fun _ h => histogram l m h⟩
  · rintro ⟨σ,s,_⟩
    exact ⟨σ,s⟩

def copies (h : Label) : Price := fun l => if h = l then 1 else 0

theorem multiplicity (l : Normal σ) (m : Trimmed P (pack P.result σ))
    (h : Label) (ok : ∀ i, h ≠ (.atom i,some 0)) :
    mass (copies h) σ ≤ total (copies h) P.result (nf P.rhs) := by
  apply histogram l m
  intro i
  exact ite_eq_right (ok i)

def slots : Price := fun l => l.1.arity

theorem slot_total (c : Code) (b : Ty) :
    inside slots c + slots (label b c) + 1 = heads c + b.arity := by
  induction c generalizing b with
  | var | con => simp [inside,slots,label,heads,Nat.add_comm]
  | lam _ ih => exact ih b
  | app a f t hf ht =>
    have u := hf (a ⇒ b)
    have v := ht (.atom a.result)
    simp only [inside,label,heads,Ty.arity] at u v ⊢
    omega

theorem slot_bound (l : Normal σ) (m : Least P (pack P.result σ)) :
    mass slots σ < heads (nf P.rhs) := by
  have z := nonleaf (w := slots) l m (fun _ _ => rfl)
  have e := slot_total (nf P.rhs) (.atom P.result.result)
  change total slots P.result (nf P.rhs) + 1 = heads (nf P.rhs) at e
  omega

end Matching.Tally
