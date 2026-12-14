import AdvExitChild
import AdvExitCommands

/-! The control theorem is uniform in the data language and the
implementation of the four commands. It applies to all witness terms. -/
namespace Matching.Adversary.Arena

open Trim
open Powers (Model dark Counts nil)
variable {D : Type} {n m : Nat} {Γ Δ : Ctx} {T a b : Ty}
  {L : Language D} {e : Engine D T}


theorem extract_control (p : Valid L e) (x : Tm [] (Goal T)) :
    Extracts L e x :=
  extracts p (fun h => child_cases p h) x

end Matching.Adversary.Arena
