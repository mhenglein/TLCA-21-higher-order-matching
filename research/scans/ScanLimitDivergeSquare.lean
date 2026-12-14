import ScanLimitModel
import ScanMachine

namespace Matching.Scan.Limit

open HOM.Computability
open HOM.Computability.Printing (eff_foldr)
open HOM.Computability.Alphabet (inputCode)
open HOM.PCP (Input)

theorem eff_all_below {A : Type} {i : A → Data} {m : A → Nat} {v : A → Nat → Bool}
    (h : Effective i Data.nat m)
    (t : Effective (pairCode i Data.nat) Data.bit (fun z => v z.1 z.2)) :
    Effective i Data.bit (fun x => (List.range (m x)).all (v x)) := by
  have u := eff_snd i (pairCode Data.bit Data.nat)
  have step := eff_and (eff_comp (eff_prod (eff_fst i _) (eff_second u)) t) (eff_first u)
  apply eff_congr (eff_foldr (op := fun x n b => v x n && b) i Data.nat Data.bit step
    (eff_range h) (eff_const _ _ true) (eff_id i))
  intro x
  induction List.range (m x) with
  | nil => rfl
  | cons _ _ ih => rw [List.foldr_cons,List.all_cons,ih]; rfl

def square (test : Input → Nat → Nat → Bool) (p : Input) (m : Nat) :=
  (List.range m).all fun n => (List.range m).all (test p n)

theorem square_iff (test : Input → Nat → Nat → Bool) (p : Input) :
    (∀ m, square test p m = true) ↔ ∀ n k, test p n k = true := by
  simp only [square,List.all_eq_true,List.mem_range]
  constructor
  · exact fun h n k => h (max n k + 1) n (by omega) k (by omega)
  · exact fun h _ n _ k _ => h n k

theorem eff_square (test : Input → Nat → Nat → Bool)
    (eff : Effective (pairCode inputCode (pairCode Data.nat Data.nat)) Data.bit
      (fun z => test z.1 z.2.1 z.2.2)) :
    Effective (pairCode inputCode Data.nat) Data.bit (fun z => square test z.1 z.2) := by
  let state := pairCode inputCode Data.nat
  let inner := pairCode state Data.nat
  have row := eff_fst inner Data.nat
  have point := eff_prod (eff_first (eff_first row))
    (eff_prod (eff_second row) (eff_snd inner Data.nat))
  have check := eff_comp point eff
  have line := eff_all_below (v := fun z k => test z.1.1 z.2 k)
    (eff_second (eff_fst state Data.nat)) check
  exact eff_all_below (v := fun z n => (List.range z.2).all (test z.1 n))
    (eff_snd inputCode Data.nat) line

end Matching.Scan.Limit
