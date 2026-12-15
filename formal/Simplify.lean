import Contract

/-! First keep every decision already certified. On the remaining
    inputs try the certified simplifications and retest. -/
namespace Matching.Focus
variable {Γ : Ctx} {a : Ty} {i : Nat} {P : Problem}

def reduce (i : Nat) (v : Tm Γ a) (t : Tm [] a) :=
  if safeAt i (mark i a) (nf t) then (simplify i v).out else v

theorem solutions (i : Nat) (v : Tm Γ a) (t : Tm [] a) (σ : Sub Γ []) :
    Solves (problem v t) σ ↔ Solves (problem (reduce i v t) t) σ := by
  unfold reduce
  by_cases s : safeAt i (mark i a) (nf t) = true
  · rw [ite_eq_left s]
    exact ⟨transfer (simplify i v).toNew s σ,transfer (simplify i v).toOld s σ⟩
  · rw [ite_eq_right s]

def pass (i : Nat) (P : Problem) := problem (reduce i P.lhs P.rhs) P.rhs

theorem pass_iff (i : Nat) (P : Problem) : Solvable (pass i P) ↔ Solvable P :=
  ⟨fun ⟨σ,h⟩ => ⟨σ,(solutions i _ _ σ).mpr h⟩,fun ⟨σ,h⟩ => ⟨σ,(solutions i _ _ σ).mp h⟩⟩

def run (P : Problem) : List Nat → Problem
  | [] => P
  | i :: is => run (pass i P) is

theorem run_iff (P : Problem) (is : List Nat) : Solvable (run P is) ↔ Solvable P := by
  induction is generalizing P with
  | nil => exact Iff.rfl
  | cons i is ih => exact (ih _).trans (pass_iff i P)

def atoms (P : Problem) := (P.result.result :: P.palette.map Ty.result).eraseDups
def prepare (P : Problem) := run P (atoms P)

def check? (P : Problem) :=
  match Demand.check? P with
  | some b => some b
  | none => Demand.check? (prepare P)

theorem includes {b : Bool} (h : Demand.check? P = some b) : check? P = some b := by
  rw [check?,h]

theorem checked {b : Bool} (h : check? P = some b) : b = true ↔ Solvable P := by
  unfold check? at h
  split at h
  · next e => cases h; exact Demand.checked e
  · exact (Demand.checked h).trans (run_iff P _)

end Matching.Focus
