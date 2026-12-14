import LoftRankSplit

namespace Matching.Loft.Rank

open Side (Least price prefixCount)
open Visit (Valid Minimum sameΓ)
open StretchOps (count Context)

/-- One unit for the literal edit bound and three for the callback bound. -/
def allowance (F : Frame) (M z : Nat) := 4 * price F M z

variable {Γ : Ctx} {A : Sig} {F : Frame} {i M z n : Nat} {rs : List Nat}
  {t : Tm Γ (.atom i)}

/-- Sample only the current ground subterm. Agreement on this sample
already preserves its positive observations, hence it is size-minimal
on the sample itself. -/
theorem calls (cap : Cap) (a : Along Γ sameΓ t n) (v : Valid F M A true t)
    (w : count Γ ≤ z) : n ≤ 3 * price F M z := by
  obtain ⟨ps,m,y,q⟩ := Visit.sample F t
  have b : Minimum A ps t := fun u l g p => v.min u l g (q u p)
  have e : Context F M (Ground.higher Γ) :=
    fun _ l => v.context _ (Ground.higher_subset _ l)
  have j := Nat.le_trans e.size (Nat.pow_le_pow_right (Nat.succ_pos _) w)
  exact Nat.le_trans (cap b v.form v.use a)
    (Nat.mul_le_mul_left _ (Nat.le_trans y (Nat.mul_le_mul_right _ (Nat.le_trans m j))))

theorem Lane.local_bound (cap : Cap) (p : Lane t rs) (v : Valid F M A true t)
    (h : Least F A true t) (w : count Γ ≤ z) (r : Nat) :
    prefixCount r rs ≤ allowance F M z := by
  rcases Nat.lt_or_ge 3 r with s|s
  · have start : Fixed r (sameΓ (Γ := Γ)) := fun j _ => ⟨j,rfl⟩
    obtain ⟨n,m,e,o,a⟩ := p.split s (show 1 ≤ r by omega) v.form v.use start
    have l := h.limit o v.context w
    have c := calls cap a v w
    unfold allowance
    omega
  · rw [p.low_count s]
    exact Nat.zero_le _

end Matching.Loft.Rank
