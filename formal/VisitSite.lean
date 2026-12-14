import VisitPlug

namespace Matching.Visit

open Profile
open Saturation (Form)

/-- A fixed part of an answer, abstracted over one child. -/
structure Host (Γ : Ctx) where
  i : Nat
  k : Nat
  op : Tm Γ (Relay i k)

abbrev Host.ty (s : Host Γ) := Relay s.i s.k
abbrev Host.arg (s : Host Γ) := Callback s.i s.k

/-- Moving the fixed part back to Γ must not change the call.
The cost condition allows a larger context around the chosen child. -/
structure Site (A : Sig) (ρ : Ren Γ Δ) (s : Host Γ)
    (t : Tm Δ (.atom s.i)) (x : Tm Δ s.arg) : Prop where
  form : Long x
  allowed : Uses A x
  original : Conv (.app (ren ρ s.op) x) t
  cheaper : size x < size t
  put : ∀ y : Tm Δ s.arg, Long y → Uses A y →
    ∃ w, Conv (.app (ren ρ s.op) y) w ∧ Long w ∧ Uses A w ∧ size w + size x ≤ size t + size y

variable {Γ Δ : Ctx} {A : Sig} {q : Bool} {i : Nat} {a b : Ty}

theorem ends {t : Tm Γ (.atom i)} (l : Long t) : Form t q := by
  cases q
  · cases l; assumption
  · exact l

theorem parts {f : Tm Γ (a ⇒ b)} {t : Tm Γ a} (l : Form (.app f t) q) :
    Head f ∧ Long t := by
  have h : Head (.app f t) := by
    cases q
    · exact l
    · change Long _ at l; cases l; assumption
  cases h; exact ⟨by assumption,by assumption⟩

theorem unite {f g : Tm Γ (a ⇒ b)} {t u : Tm Γ a} (l : Form (.app f t) q)
    (w : Head g) (p : Long u) : Form (.app g u) q := by
  cases q
  · exact Head.app w p
  · change Long _ at l; cases l; exact Long.base (.app w p)

theorem both_sizes (f : Tm Γ (a ⇒ b)) (t : Tm Γ a) :
    size (.app f t) = size f + size t := rfl

end Matching.Visit
