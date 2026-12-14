import TwinTrack

namespace Matching.Twin.GroundProbe

open Examples
open Counting (D R)
open Choice (Duo Want)

variable {b : Note}

theorem host_three : Three b Duo (signal true) (signal false) (signal false) := by
  intro k g h p l s t q u
  let H (x : Note) := l (fun _ => x)
  let c := s (fun _ => g id)
  let d := t (fun _ => h id)
  by_cases m : ∃ n, c = pow pushR n goal ∧ d = pow pushR n b
  · exact p H (fun _ => c) (fun _ => d) (fun _ _ _ _ _ => m) u
  have one : ∃ n, g id = pow pushR n goal ∧ h id = pow pushR n b := by
    refine p H id id ?_ u
    intro x y z r a
    by_cases l : Lane x
    · exact r l
    · exact False.elim (m (q (fun _ => x) (fun _ => g id) (fun _ => h id)
        (fun _ _ _ _ w => False.elim (l w)) a))
  exact p H (fun _ => c) (fun _ => d)
    (fun x _ _ _ => q (fun _ => x) (fun _ => g id) (fun _ => h id)
      (fun _ _ _ _ _ => one)) u

end Matching.Twin.GroundProbe
