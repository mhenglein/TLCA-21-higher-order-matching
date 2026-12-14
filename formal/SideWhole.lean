import SideScale

namespace Matching.Side

open Ground (expense)
open StretchOps (Keep count step_count)
open TraceCut (params wrap)
open Visit (Fixed)

variable {Γ : Ctx} {a : Ty} {P : Problem} {F : Frame}
  {t u : Tm (params a Γ) (.atom a.result)}

theorem close (l : Long u) (g : Uses P.alphabet u) (p : Keep F (Fixed _) t u) :
    Long (wrap Γ a u) ∧ Uses P.alphabet (wrap Γ a u) ∧
    Keep F (Fixed Γ) (wrap Γ a t) (wrap Γ a u) ∧
    count Γ + expense (wrap Γ a u) = count (params a Γ) + expense u := by
  induction a generalizing Γ with
  | atom => exact ⟨l,g,p,rfl⟩
  | arr a b _ ih =>
    obtain ⟨r,q,k,e⟩ := ih (Γ := a :: Γ) l g p
    refine ⟨.lam r,q,Keep.lam (fun x _ => k x (Visit.regular x)),?_⟩
    rw [step_count] at e
    change count Γ + (expense (wrap (a :: Γ) b u) + Ground.charge a) = count (params b (a :: Γ)) + expense u
    erw [← e]
    omega

theorem whole (F : Frame) (h : guard P = true) (m : a ∈ P.unknowns) {t : Tm [] a}
    (l : Long t) (g : Uses P.alphabet t) :
    ∃ u : Tm [] a, Long u ∧ Uses P.alphabet u ∧ expense u ≤ ceiling P F ∧
      Positive.Preserves F a [] (F.denote t) (F.denote u) := by
  obtain ⟨v,j,rfl⟩ := TraceCut.opened t l
  obtain ⟨u,r,b,k,w⟩ := closed_body (F := F) h m j (Matching.Callback.wrap_uses _ _ _ g)
  obtain ⟨e,z,p,q⟩ := close (P := P) (Γ := []) (a := a) r b k
  rw [← q] at w
  refine ⟨_,e,z,Nat.le_trans (Nat.le_add_left _ _) w,?_⟩
  let y : TraceCut.Trial [] := ⟨@empty []⟩
  have pr := p y (Visit.regular y)
  have eq : @y.give = @vars [] := by funext _ x; cases x
  rw [eq,sub_id,sub_id] at pr
  exact pr

end Matching.Side
