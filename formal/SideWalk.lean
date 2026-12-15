import SidePath
import SideRank

namespace Matching.Side

open Ground (expense)
open Visit (size positive both_sizes Valid Route Reserve)
open Matching.Callback (Batch blockFee)

variable {Γ : Ctx} {a b : Ty} {t : Tm Γ a} {u : Tm (a :: Γ) b}
  {x : Tm Γ (.atom i)} {rs : List Nat} {A : Sig} {M n r : Nat}

theorem Offers.enter (p : Offers A r n u) (s : a.order < r) :
    Offers A r n (.lam u) := by
  obtain ⟨Y,v⟩ := p
  refine ⟨fun k => .lam (Y k),congrArg Tm.lam v.same,
    fun j m => congrArg Tm.lam (v.beyond j m),?_,?_⟩
  · intro j m
    obtain ⟨h,g,d⟩ := v.clean j m
    exact ⟨Long.lam h,g,d⟩
  · intro e h z y
    exact v.good _ (h.enter y s)

theorem Offers.next (p : Offers A r n t) (k : Select t x) (l : Long x) (g : Uses A x) :
    Offers A r n x := by
  obtain ⟨_,h,_⟩ := k.carry (Visit.ends (q := false) l) g p
  exact h.base

theorem Path.low (p : Path M t rs) (s : r ≤ 3) : prefixCount r rs = 0 := by
  induction p with
  | done => rfl
  | lam _ ih | free _ _ _ ih | mark _ _ _ ih => exact ih
  | pay _ g => rw [prefixCount,ite_eq_left (Nat.lt_of_le_of_lt s g.1)]

theorem Path.offers (p : Path M t rs) (s : 3 < r) (w : a.order ≤ r)
    (l : Long t) (g : Uses A t) : Offers A r (prefixCount r rs) t := by
  induction p with
  | done => exact idle _ _ _
  | lam _ ih =>
    cases l with
    | lam k =>
      obtain ⟨u,v⟩ := Nat.max_le.mp w
      exact (ih v k g).enter u
  | free k m _ ih =>
    obtain ⟨v,u⟩ := k.terms (Visit.ends (q := false) l) g
    exact (ih (by omega) v u).next k l g
  | mark k m _ ih =>
    obtain ⟨v,u⟩ := k.terms (Visit.ends (q := false) l) g
    exact (ih (Nat.le_trans (m _ Visit.sameΓ (Old.start _)).order (Nat.le_of_lt s)) v u).next k l g
  | @pay Γ i a rs t x k m _ ih =>
    rw [prefixCount]
    split
    · exact idle _ _ _
    · next h =>
      have j := k.rank
      obtain ⟨v,u⟩ := k.terms (Visit.ends (q := false) l) g
      have e := ih (by omega) v u
      split
      · next eq =>
        obtain ⟨_,b,z⟩ := k.carry (Visit.ends (q := false) l) g e
        exact b.pay z m l g (Nat.le_of_eq eq.symm)
      · exact e.next k l g

end Matching.Side
