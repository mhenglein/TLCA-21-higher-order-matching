import SelectorUseCounter

namespace Matching.SelectorUse

open Profile (Mask Keeps full)
open Visit (size positive both_sizes)

open Profile (left enable)
open Visit (Small)
open Saturation (Form)

def AllowedAt (A : Sig) (q : Bool) (n : Nat) (t : Tm Γ a) :=
  if q then Small A n t else Cost A n t

def Works (s : Seen Γ) (q : Bool) (r : Track Γ a) (v : Family Γ a) :=
  if q then Fits s v else Checked s r v

structure Plan (A : Sig) (s : Seen Γ) (d n : Nat) (q : Bool)
    (r : Track Γ a) (t : Tm Γ a) (v : Family Γ a) : Prop where
  all : v full = t
  save : ∀ L, ∃ k, AllowedAt A q k (v (enable L)) ∧
    k + n + left L (d+n) ≤ size t + left L d
  works : Works s q r v

variable {Γ : Ctx} {A : Sig} {a b : Ty} {s : Seen Γ}
  {q : Bool} {d n k i : Nat} {r : Track Γ a} {t : Tm Γ a} {v : Family Γ a}

theorem Plan.base {r : Track Γ (.atom i)} {t : Tm Γ (.atom i)} {v : Family Γ (.atom i)}
    (p : Plan A s d n false r t v) : Plan A s d n true r t v := by
  refine ⟨p.all,?_,Checked.base p.works⟩
  intro L
  obtain ⟨k,u,b⟩ := p.save L
  exact ⟨k,Cost.base u,b⟩

theorem Plan.asForm (p : Plan A s d n false r t v) (h : Head t) (l : Form t q) :
    Plan A s d n q r t v := by
  cases q with
  | false => exact p
  | true =>
    change Long t at l
    cases l with
    | base => exact p.base
    | lam => cases h

end Matching.SelectorUse
