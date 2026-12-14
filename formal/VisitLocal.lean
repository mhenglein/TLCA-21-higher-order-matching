import VisitKeep

namespace Matching.Visit

open TraceCut (Trial)
open Matching.Callback (Matches Labels onTrial)
open StretchOps (Keep Succeeds Inputs)
open Saturation (Form)

open StretchOps (Context count)

def cap (F : Frame) (M f : Nat) :=
  (M+1)^f * (2 * H F - 1)

variable {Γ : Ctx} {i M f g : Nat} {F : Frame} {A : Sig} {t : Tm Γ (.atom i)}
  {ss : List (Host Γ)}

theorem cap_mono (h : f ≤ g) : cap F M f ≤ cap F M g :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos _) h)

theorem Best.visit (h : Best F A true t) (l : Long t) (g : Uses A t)
    (w : Along A Γ sameΓ t ss) :
    ss.length ≤ casesAt F Γ * (2 * H F - 1) := by
  obtain ⟨ps,n,b,y⟩ := sample F t
  have m : Minimum A ps t := fun _ u v p => h _ u v (y _ p)
  have k := m.tree l g w
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ n)
  rw [Nat.mul_sub,Nat.mul_one,Nat.mul_left_comm]
  omega

theorem Best.local_bound (h : Best F A true t) (l : Long t) (g : Uses A t)
    (w : Along A Γ sameΓ t ss) (p : Context F M Γ) (c : count Γ ≤ f) :
    ss.length ≤ cap F M f := by
  have e : Context F M (Ground.higher Γ) := fun _ m => p _ (Ground.higher_subset _ m)
  exact Nat.le_trans (h.visit l g w)
    (Nat.le_trans (Nat.mul_le_mul_right _ e.size) (cap_mono c))

end Matching.Visit
