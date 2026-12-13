import HeadLabels
import LocalDemand

/-! Sharp endpoints. Copying a closed ground tree forces equality in
    every label bound. A different family needs arbitrarily large local
    width even when no chargeable rigid occurrence is used at all. -/
namespace Matching.Tally
open Visibility

def copy {i : Nat} (t : Tm [] (.atom i)) : Problem := ⟨[.atom i],.atom i,.var .vz,t⟩

theorem tight {i : Nat} (t : Tm [] (.atom i)) :
    Solvable (copy t) ∧ ∀ σ : Candidate (copy t), Solves (copy t) σ → Normal σ →
      ∀ w, mass w σ = total w (.atom i) (nf t) := by
  refine ⟨⟨push t Matching.empty,.refl _⟩,?_⟩
  intro σ s l w
  have e : nf (σ .vz) = nf t := Conv.same_nf s
  have z := (all_fixed w (σ .vz) closedRoles false (by intro _ x; cases x)).1
    (l .vz) (.inl rfl)
  have b : code (σ .vz) = nf t := ((long_code _).1 (l .vz)).symm.trans e
  change 0 + count w closedRoles false (σ .vz) = _
  rw [Nat.zero_add,z,b]

theorem ordinary {Γ : Ctx} {a : Ty} {r : Roles Γ} {t : Tm Γ a} (h : Uses [] t)
    (e : ∀ {b} (x : Var Γ b), r x = false) (g : fixed r t = true) :
    a = Ty.atom a.result := by
  induction t with
  | var x => cases (e x).symm.trans g
  | con i =>
    rcases h with h | ⟨j,rfl,_⟩
    · cases h
    · rfl
  | app f t l _ => cases l h.1 e g
  | lam => cases g

theorem no_cost {Γ : Ctx} {a : Ty} {r : Roles Γ} {t : Tm Γ a} {w : Price}
    (free : FreeSpare w) (h : Uses [] t) (e : ∀ {b} (x : Var Γ b), r x = false) :
    occurrences w r false t = 0 := by
  induction t with
  | var x => simp [occurrences,e x]
  | con =>
    rcases h with h | ⟨j,rfl,rfl⟩
    · cases h
    · exact free j
  | lam t ih =>
    apply ih h
    intro _ x
    cases x with
    | vz => rfl
    | vs x => exact e x
  | app f t l u =>
    have ne : fixed r f = false := by
      cases g : fixed r f with
      | false => rfl
      | true => cases ordinary h.1 e g
    rw [occurrences,ne,l h.1 e,u h.2 e]

open Examples Counting Recall

theorem no_rigid (n : Nat) (w : Price) (free : FreeSpare w) :
    mass w (push (solution n) Matching.empty) = 0 := by
  have ok (j k : Nat) : Uses [] (collect k j) := by
    induction k generalizing j with
    | zero => exact (replay_long j).1
    | succ k ih => exact ⟨trivial,ih _⟩
  change 0 + count w closedRoles false (solution n) = _
  rw [Nat.zero_add,counts]
  exact no_cost free (ok 0 n) (by intro _ x; cases x)

theorem separation (n : Nat) :
    Solves (instanceAt n) (push (solution n) Matching.empty) ∧
    (∀ w, FreeSpare w → mass w (push (solution n) Matching.empty) = 0) ∧
    (∀ k, StretchWidth.Within (instanceAt n) k ↔ n ≤ k) ∧
    (∀ k, Live.ExistsWidth (instanceAt n) k ↔ n+1 ≤ k) :=
  ⟨success n,no_rigid n,StretchWidth.local_exact n,(Recall.family n).2.2.2.2⟩

end Matching.Tally
