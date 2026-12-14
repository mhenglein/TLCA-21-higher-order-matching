import LoftRankSchedule

namespace Matching.Loft.Rank

open Side (Least)
open Visit (Valid)
open StretchOps (count Keep Alphabet Context Scale)
open Ground (expense)

def steps (F : Frame) (M R z : Nat) :=
  Side.rankBound (allowance F M) (· + M) R z

def total (F : Frame) (M R z : Nat) := z + steps F M R z * M

variable {Γ : Ctx} {A : Sig} {F : Frame} {M R i : Nat} {t : Tm Γ (.atom i)}

theorem enough (cap : Cap) (v : Valid F M A true t) (h : Least F A true t)
    (s : Scope A R Γ) (m : 1 ≤ R) :
    count Γ + expense t ≤ total F M R (count Γ) := by
  obtain ⟨rs,p,w⟩ := follow _ v.form v.use s m rfl (Nat.lt_succ_self _)
  obtain ⟨d,q⟩ := p.budget cap v h
  have y := q (count Γ) (Nat.le_refl _)
  have n : rs.length ≤ steps F M R (count Γ) :=
    y.length_le w (fun e => Nat.mul_le_mul_left _ (Side.price_mono e))
      (fun e => Nat.add_le_add_right e _) (fun _ => Nat.le_add_right _ _)
  rw [show Matching.Callback.blockFee (.atom i) = 0 from rfl,Nat.zero_add] at d
  exact Nat.add_le_add_left (Nat.le_trans d (Nat.mul_le_mul_right _ n)) _

/-- A single bounded replacement keeps all positive trials. The
auxiliary samples used for the bound are local to the proof. -/
theorem simultaneous (cap : Cap) (s : Scope A R Γ) (m : 1 ≤ R)
    (o : Alphabet F M A) (c : Context F M Γ) (p : Scale F M (.atom i))
    (l : Long t) (g : Uses A t) :
    ∃ u, Long u ∧ Uses A u ∧ Keep F (Visit.Fixed Γ) t u ∧
      count Γ + expense u ≤ total F M R (count Γ) := by
  obtain ⟨u,j,b,k,z⟩ := Side.optimal F l g
  exact ⟨u,j,b,k,enough cap ⟨o,c,p,j,b,z.best⟩ z s m⟩

end Matching.Loft.Rank
