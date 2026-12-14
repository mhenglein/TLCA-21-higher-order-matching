import LoftRange

namespace Matching.Segment

open Matching.Examples (A)
open Loft.Limit (D J S K Y)
open Profile (Mask Keeps full enable left)

variable {Γ Δ Ξ : Ctx} {a : Ty} {n j : Nat}

def bit {Γ : Ctx} : Bool → Tm Γ S
  | false => .lam (.app (.var .vz) (.lam (.var .vz)))
  | true => .lam (.app (.var .vz)
      (.lam (.app (.var (.vs .vz)) (.lam (.var .vz)))))

/-- C₀ = λk. k (λW. W I), C₁ = λk. k (λV. k (λX. V (λx. X (λ_. x)))). -/
def gate {Γ : Ctx} : Bool → Tm Γ Y
  | false => .lam (.app (.var .vz) (bit false))
  | true => .lam (.app (.var .vz) (.lam
      (.app (.var (.vs .vz)) (.lam
        (.app (.var (.vs .vz)) (.lam
          (.app (.var (.vs .vz)) (.lam (.var (.vs .vz))))))))))

theorem closed_bit (σ : Sub Γ Δ) (b : Bool) : sub σ (bit b) = bit b := by cases b <;> rfl
theorem closed_gate (σ : Sub Γ Δ) (b : Bool) : sub σ (gate b) = gate b := by cases b <;> rfl
theorem move (ρ : Ren Γ Δ) (b : Bool) : ren ρ (gate b) = gate b := by cases b <;> rfl
theorem normal_bit (b : Bool) : Long (bit (Γ := Γ) b) := by
  cases b <;> simp only [bit] <;> repeat constructor
theorem normal_gate (b : Bool) : Long (gate (Γ := Γ) b) := by
  cases b <;> simp only [gate,bit] <;> repeat constructor

/-- Under p, send W to λb. p (λr. b (r (p W))). -/
def carry (W : Tm Γ J) : Tm (S :: Γ) J :=
  .lam (.app (.var (.vs .vz)) (.lam
    (.app (.var (.vs .vz)) (.app (.var .vz)
      (.app (.var (.vs (.vs .vz))) (ren shift (ren shift (ren shift W))))))))

/-- The long body of B₁ (carry W). -/
def endAt (W : Tm Γ J) : Tm (S :: Γ) A :=
  .app (.var .vz) (.lam (.app (.var (.vs .vz))
    (.lam (.app (.var .vz)
      (.app (.var (.vs (.vs .vz))) (ren shift (ren shift (ren shift W))))))))

theorem raised (σ : Sub Γ Δ) (W : Tm Γ a) (b : Ty) :
    sub (slift (b := b) σ) (ren shift W) = ren shift (sub σ W) := by
  rw [sub_ren,ren_sub]; rfl

theorem carry_sub (σ : Sub Γ Δ) (W : Tm Γ J) :
    sub (slift σ) (carry W) = carry (sub σ W) := by
  simp only [carry,sub,raised]; rfl

theorem end_sub (σ : Sub Γ Δ) (W : Tm Γ J) :
    sub (slift σ) (endAt W) = endAt (sub σ W) := by
  simp only [endAt,sub,raised]; rfl

end Matching.Segment
