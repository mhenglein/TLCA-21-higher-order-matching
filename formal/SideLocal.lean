import SideLeast

namespace Matching.Side

open Visit (size Minimum Fixed Valid)
open TraceCut (Trial)
open Matching.Callback (Matches Batch)
open StretchOps (Keep Succeeds count obs)
open Saturation (Form)

def price (F : Frame) (M z : Nat) := (M+1)^z * Visit.H F

variable {Γ : Ctx} {A : Sig} {F : Frame} {i M r n z : Nat} {rs : List Nat}
  {t : Tm Γ (.atom i)}

theorem Least.limit (h : Least F A true t) (p : Offers A r n t)
    (c : StretchOps.Context F M Γ) (u : count Γ ≤ z) :
    n ≤ price F M z := by
  obtain ⟨X,v⟩ := p
  obtain ⟨ps,m,y,q⟩ := Visit.sample F t
  obtain ⟨L,b,g⟩ := v.payable ps
  have e : StretchOps.Context F M (Ground.higher Γ) :=
    fun _ l => c _ (Ground.higher_subset _ l)
  have j := Nat.le_trans e.size (Nat.pow_le_pow_right (Nat.succ_pos _) u)
  have a : L.length ≤ price F M z :=
    Nat.le_trans (Nat.le_trans b y) (Nat.mul_le_mul_right _ (Nat.le_trans m j))
  obtain ⟨s,w,k⟩ := Visibility.missing L a
  apply Nat.le_trans _ w
  apply Nat.le_of_not_lt
  intro f
  obtain ⟨l,d,r⟩ := v.clean _ f
  exact h _ l d (q _ (g s k)) r

/-- In the prefix ending before any higher restart, all charged
heads of this rank use names already present at the start. -/
theorem Path.local_bound (p : Path M t rs) (v : Valid F M A true t)
    (h : Least F A true t) (w : count Γ ≤ z) (r : Nat) :
    prefixCount r rs ≤ price F M z := by
  rcases Nat.lt_or_ge 3 r with s|s
  · exact h.limit (p.offers s (show 1 ≤ r by omega) v.form v.use) v.context w
  · rw [p.low s]
    exact Nat.zero_le _

end Matching.Side
