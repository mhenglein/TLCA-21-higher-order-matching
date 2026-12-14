import ScanLimitTree

namespace Matching.Scan.Limit

open HOM.Computability
open HOM.Computability.Printing (eff_foldr)
variable {A B X : Type} {i : X → Data}

variable {a b : X → Data}

theorem eff_items (h : Effective i id a) :
    Effective i bag (fun x => items (a x)) := by
  obtain ⟨c,v⟩ := h
  exact ⟨c,fun x => by rw [bag_items]; exact v x⟩

theorem eff_bag {a : X → List Data} (h : Effective i bag a) :
    Effective i id (fun x => bag (a x)) := h

theorem eff_eq (h : Effective i id a) (j : Effective i id b) :
    Effective i Data.bit (fun x => decide (a x = b x)) := by
  have l := eff_prod (eff_comp h eff_flatten) (eff_comp j eff_flatten)
  apply eff_congr (eff_comp l Bounded.test_eff)
  intro x
  apply Bool.eq_iff_iff.mpr
  rw [Bounded.test,beq_iff_eq,decide_eq_true_eq]
  constructor
  · intro v
    exact (unambiguous _ _ [] [] (congrArg (· ++ []) v)).1
  · intro v
    exact congrArg flatten v

theorem eff_get (h : Effective i id a) (j : Effective i id b) :
    Effective i id (fun x => get (a x) (b x)) := by
  have u := eff_snd id (pairCode id id)
  have arg := eff_second u
  have eq := eff_eq (eff_left arg) (eff_fst id (pairCode id id))
  have action := eff_cond eq (eff_right arg) (eff_first u)
  apply eff_congr (eff_foldr (op := fun k v z => if decide (v.left = k) then v.right else z)
    id id id action (eff_items h) (eff_const _ id .nil) j)
  intro x
  simp only [get,decide_eq_true_eq]

end Matching.Scan.Limit
