import ScanShort

namespace Matching.Scan

open HOM.Computability (Data Eval)
open HOM.Computability.Printing (bitsCode)
open MachineDiagonal (Program Finishes initial yes)
open HOM.PCP (Input)

/-- Numeric output is unary data. The program must halt on every
promised input. Only solvable instances constrain the number. -/
def BoundAt (c : HOM.Computability.Code) (q : Problem) :=
  ∃ n : Nat, Eval c (bitsCode (bits q)) (Data.nat n) ∧
    (Solvable q → Live.ExistsWidth q n)

theorem no_width_image (c : HOM.Computability.Code) :
    ¬ ∀ p : Input, BoundAt c (instanceOf p) := by
  intro h
  obtain ⟨printer,works⟩ := effective
  apply no_short (.seq printer c)
  intro p
  obtain ⟨n,y,a⟩ := h p
  exact ⟨n,.seq (works p) y,fun s => Track.short p (a ((reduction p).mp s))⟩

theorem no_width_fifth (c : HOM.Computability.Code) : ¬ ∀ q, Fifth q → BoundAt c q :=
  fun h => no_width_image c (fun _ => h _ (fifth _))

theorem no_width (c : HOM.Computability.Code) : ¬ ∀ q, BoundAt c q :=
  fun h => no_width_fifth c (fun q _ => h q)

/-- For any proposed total width estimate, there is a solvable
order-five input on which every long answer exceeds the estimate. -/
theorem escape (c : HOM.Computability.Code)
    (total : ∀ q, Fifth q → ∃ n, Eval c (bitsCode (bits q)) (Data.nat n)) :
    ∃ p : Input, ∃ n, Eval c (bitsCode (bits (instanceOf p))) (Data.nat n) ∧
      Solvable (instanceOf p) ∧ ¬ Live.ExistsWidth (instanceOf p) n := by
  apply Classical.byContradiction
  intro fail
  apply no_width_image c
  intro p
  obtain ⟨n,e⟩ := total _ (fifth (HOM.PCP.reduce p))
  exact ⟨n,e,fun s => Classical.byContradiction fun v => fail ⟨p,n,e,s,v⟩⟩

end Matching.Scan
