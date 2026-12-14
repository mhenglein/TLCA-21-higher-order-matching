import AdvBranchRow

/-! One fixed order-seven interpolation problem. Each additional call
in a proposed answer quantifies over one more hidden bit. -/
namespace Matching.Adversary.Branch

open Trim Hidden Powers

abbrev Y := (B ⇒ C) ⇒ C
abbrev Unknown := Y ⇒ C
abbrev Open (n : Nat) := inputs n [Y]

variable {Γ Δ : Ctx} {a b : Ty} {n : Nat}

def both : Tm Γ Y := .lam (join (.app (.var .vz) (bit true)) (.app (.var .vz) (bit false)))

def fixed : Problem := ⟨[Unknown],C,.app (.var .vz) both,one⟩

theorem order : Unknown.order = 7 := rfl

theorem both_iff (k : Tm [] (B ⇒ C)) :
    Conv (.app both k) one ↔ ∀ d, Conv (.app k (bit d)) one := by
  have w : Conv (.app both k) (join (.app k (bit true)) (.app k (bit false))) :=
    .beta _ _
  have eq := join_one (.app k (bit true)) (.app k (bit false))
  constructor
  · intro h d
    have v := eq.mp (w.symm.trans h)
    cases d
    · exact v.2
    · exact v.1
  · intro h
    exact w.trans (eq.mpr ⟨h true,h false⟩)

def extra : {n : Nat} → Ren (Scope n) (Open n)
  | _+1, _, .vz => .vz
  | n+1, _, .vs j => .vs (extra (n := n) j)

def host : (n : Nat) → Var (Open n) Y
  | 0 => .vz
  | n+1 => .vs (host n)

def row (u : Path n) : Sub (Open n) [] := supply u (push both empty)

theorem host_row (u : Path n) : row u (host n) = both := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih (tail u)

theorem extra_row (u : Path n) (j : Var (Scope n) a) :
    row u (extra j) = supply u empty j := by
  induction n with
  | zero => cases j
  | succ n ih =>
    cases j with
    | vz => rfl
    | vs j => exact ih (tail u) j

theorem lam_row (σ : Sub Γ Δ) (t : Tm (a :: Γ) b) (v : Tm Δ a) :
    Conv (.app (sub σ (.lam t)) v) (sub (push v σ) t) := by
  apply (Conv.beta _ _).trans
  rw [sub_sub]
  apply sub_congr
  intro _ i
  cases i with
  | vz => exact .refl _
  | vs i => rw [slift,sub_ren]; exact (sub_id (σ i)) ▸ Conv.refl _

def calls : {n : Nat} → Tm (Open n) C → Tm [Y] C
  | 0, t => t
  | n+1, t => calls (n := n) (.app (.var (host n)) (.lam t))

def candidate (t : Tm (Scope n) C) : Tm [] Unknown := .lam (calls (ren extra t))

theorem step (u : Path n) (t : Tm (Open (n+1)) C) :
    Conv (sub (row u) (.app (.var (host n)) (.lam t))) one ↔
      ∀ d, Conv (sub (row (prepend d u)) t) one := by
  erw [sub,sub,host_row,both_iff]
  have k (d : Bool) : Conv (.app (sub (row u) (.lam t)) (bit d))
      (sub (row (prepend d u)) t) := lam_row _ _ _
  exact ⟨fun h d => (k d).symm.trans (h d),fun h d => (k d).trans (h d)⟩

theorem all_rows (t : Tm (Open n) C) :
    Conv (sub (single both) (calls t)) one ↔ ∀ u, Conv (sub (row u) t) one := by
  induction n with
  | zero =>
    have r (u : Path 0) : @row 0 u = @single [] Y both := by
      funext _ i
      cases i with
      | vz => rfl
      | vs i => cases i
    simp only [r,calls]
    exact ⟨fun p _ => p,fun h => h Fin.elim0⟩
  | succ n ih =>
    rw [calls,ih]
    constructor
    · intro h u
      have e : prepend (u 0) (tail u) = u := by
        funext j
        cases j using Fin.cases <;> rfl
      have p := (step _ t).mp (h (tail u)) (u 0)
      rwa [e] at p
    · exact fun h u => (step u t).mpr (fun d => h _)

def wins (t : Tm (Scope n) C) := Solves fixed (push (candidate t) empty)

theorem fixed_iff (t : Tm (Scope n) C) :
    wins t ↔ ∀ u : Path n, test (supply u empty) t := by
  have b := Conv.beta (calls (ren extra t)) (both (Γ := []))
  have e : wins t ↔ Conv (sub (single both) (calls (ren extra t))) one :=
    ⟨fun p => b.symm.trans p,fun q => b.trans q⟩
  rw [e,all_rows]
  apply forall_congr'
  intro u
  rw [sub_ren,test]
  have h : (fun {c} (j : Var (Scope n) c) => row u (extra j)) = @supply [] [] n u empty := by
    funext _ j
    exact extra_row _ _
  rw [h]

theorem base_wins (n : Nat) : wins (base n) := (fixed_iff _).mpr standard

theorem change_loses (u : Path n) : ¬ wins (change u) := fun h =>
  reject u ((fixed_iff _).mp h u)

theorem trivial_solution : Solvable fixed :=
  ⟨push (.lam one : Tm [] Unknown) empty,Conv.beta _ _⟩

end Matching.Adversary.Branch
