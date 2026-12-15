import StretchSplit

namespace Matching.StretchOps

open Callback
open CompleteHead (Cmp Rates charge cmp_ap)
open Saturation (Form)

variable {Γ : Ctx} {a : Ty} {R : Plan Γ} {r s : Rates Γ} {B : Labels Γ}
  {n j : Nat} {q : Bool} {t : Tm Γ a}

theorem cheaper (p : Priced R r s) (l : Form t q) (h : Hit B R j n t) :
    Cmp 1 a (charge r (edit (some j) B R n t)) (charge s t) := by
  induction t generalizing q n with
  | var x =>
    obtain ⟨rfl,u,v⟩ := hit_var h
    change Cmp 1 _ (charge r (choose (some j) j (R x) x)) _
    rw [choose,ite_eq_left rfl,v]
    exact p.2 x _ v
  | con =>
    rcases h with ⟨_,_,h⟩ | ⟨e,y,_⟩
    · cases h
    · rw [cuts] at y; omega
  | app f t ih iu =>
    obtain ⟨u,v⟩ := form_app l
    rw [edit]
    apply finish_lt
    rcases hit_app h v with k | k | k
    · exact .inr k
    · exact .inl (cmp_ap (ih (q := false) p u k) (discount p t B _ _))
    · exact .inl (cmp_ap (discount p f B _ _) (iu (q := true) p v k))
  | lam t ih =>
    cases q with
    | false => change Head _ at l; cases l
    | true =>
      change Long _ at l
      cases l with
      | lam l =>
        rcases h with ⟨_,e,_⟩ | ⟨g,w,_⟩
        · cases e
        intro x y v
        exact ih (q := true) (p.more v) l (hit_of_long l g w)

end Matching.StretchOps
