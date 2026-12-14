import StretchObserve

namespace Matching.StretchOps

open Callback
open CompleteHead (Clean cmp_ap cmp_charge)

/-- A minimum at the root rules out cheaper positive replacements
everywhere, using only the panel constraints in the local context. -/
def Stable (F : Frame) (A : Sig) (B : Labels Γ) (q : Bool) (t : Tm Γ a) :=
  ∀ u, Clean A q u → Keep F B t u → Drop B u t → False

variable {Γ : Ctx} {a b : Ty} {F : Frame} {B : Labels Γ} {A : Sig} {q : Bool}
  {t : Tm Γ a} {f : Tm Γ (a ⇒ b)} {u : Tm (a :: Γ) b} {i M : Nat}

theorem Stable.lam (h : Stable F A B true (.lam u)) : Stable F A (under B a) true u := by
  intro w c p d
  apply h (.lam w) c p.lam
  intro r s k x y z
  exact d _ _ (k.enter z (by unfold bound; split <;> trivial))

theorem Stable.left (h : Stable F A B q (.app f t)) (v : Clean A q (.app f t)) :
    Stable F A B false f := by
  intro w c p d
  exact h (.app w t) ⟨⟨v.1.1,c.1,v.1.2.2⟩,c.2,v.2.2⟩ (p.app (.self _ _ _))
    (fun _ _ l => cmp_ap (d _ _ l) (cmp_charge l.1 _))

theorem Stable.right (h : Stable F A B q (.app f t)) (v : Clean A q (.app f t)) :
    Stable F A B true t := by
  intro w c p d
  exact h (.app f w) ⟨⟨v.1.1,v.1.2.1,c.1⟩,v.2.1,c.2⟩ ((Keep.self _ _ _).app p)
    (fun _ _ l => cmp_ap (cmp_charge l.1 _) (d _ _ l))

theorem Stable.ground {w : Tm Γ (O i)} (h : Stable F A B true w) (s : Symbols M A)
    (c : InRange M Γ) (v : Uses A w) (l : Long w) : span B w ≤ localBill F Γ * M := by
  obtain ⟨ps,b,ok,k⟩ := sample F B w
  obtain ⟨n,X,e,q,y⟩ := offers s w B c v l
  obtain ⟨L,r,z⟩ := charge_list (ps := ps) e.start (fun p m => y _ _ (ok p m))
  have cover : List.range n ⊆ L := by
    intro j m
    exact Classical.byContradiction (fun f => h _ (e.clean _) (k _ (z j f))
      (e.cheaper _ (List.mem_range.mp m)))
  have u := List.nodup_range.length_le_of_subset cover
  rw [List.length_range] at u
  exact Nat.le_trans q (Nat.mul_le_mul_right _ (Nat.le_trans u (Nat.le_trans r b)))

end Matching.StretchOps
