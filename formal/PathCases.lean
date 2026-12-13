import SmallCarrier

namespace Matching.PathWords.Cases
open Examples AtomPath

def nest : Nat → Ty
  | 0 => A
  | n+1 => nest n ⇒ A

def via (e : Ty) := (e ⇒ B) ⇒ A
def high (n : Nat) := via (nest (n+3))

def source (two : Bool) := if two then B ⇒ B ⇒ A else B ⇒ A

def family (two : Bool) (n : Nat) := retractProblem (source two) (high n)

theorem smaller (two : Bool) (e : Ty) (h : e.result = 0) :
    restrictTo (source two) (via e) = B ⇒ A := by
  unfold restrictTo via
  rw [arrow,arrow,h]
  cases two <;> rfl

theorem exact_retract (two : Bool) (e : Ty) (h : e.result = 0) :
    Retract (source two) (via e) ↔ two = false := by
  rw [PathWords.retract_iff,smaller two e h]
  cases two
  · exact ⟨fun _ => rfl,fun _ => self _⟩
  · exact ⟨fun p => False.elim (two_to_one p),fun e => nomatch e⟩

theorem order (n : Nat) : (nest n).order = n + 1 := by
  induction n with
  | zero => rfl
  | succ n h => rw [nest,Ty.order,h]; change max _ 1 = _; omega

theorem original (two : Bool) (n : Nat) :
    (family two n).unknowns.map Ty.order = [n+7,n+6] := by
  have k : (source two).order = 2 := by cases two <;> rfl
  have m : (high n).order = n+6 := by
    simp only [high,via,Ty.order,order]
    change max (max _ 1 + 1) 1 = _
    omega
  change [(high n ⇒ source two).order,(source two ⇒ high n).order] = _
  rw [Ty.order,Ty.order,k,m]
  congr 1 <;> simp <;> omega

theorem earlier (two : Bool) (n : Nat) : sorted (family two n) = false := by
  have z : passes false (nest (n+3)) = false := by
    rw [nest,passes]
    have k : ¬(nest (n+2)).order ≤ 2 := by rw [order]; omega
    have l : (nest (n+2)).result = A.result := rfl
    simp [k,l]
  change (passes true (high n ⇒ source two) && _) = false
  simp only [high,via,passes,z,Bool.false_and,Bool.and_false]

theorem compressed (two : Bool) (n : Nat) :
    (reduced (family two n)).unknowns =
      [(B ⇒ A) ⇒ source two,source two ⇒ (B ⇒ A)] := by cases two <;> rfl

theorem improved (two : Bool) (n : Nat) : accepts (family two n) = true := by
  rw [accepts,sorted,compressed]
  cases two <;> decide

theorem answers (two : Bool) (n : Nat) :
    solve (family two n) = !two ∧ (Solvable (family two n) ↔ two = false) := by
  have k : Solvable (family two n) ↔ two = false :=
    (Matching.retract_iff _ _).symm.trans (exact_retract two (nest (n+3)) rfl)
  exact ⟨Bool.eq_iff_iff.mpr (((decision (improved two n)).trans k).trans
    (by cases two <;> decide)),k⟩

end Matching.PathWords.Cases
