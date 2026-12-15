import FrontierWidth

/-! If a set of observations detects every former difference between
    cuts, the count of recently introduced functions cannot rise. -/
namespace Matching.Frontier
open TargetAlphabet StretchWidth Visibility

variable {K : Sig} {Γ : Ctx} {a b : Ty} {t : Tm Γ a} {C D : Scope K Γ a}
  {m s : Mark} {k : Nat}

def Detect (C D : Scope K Γ a) (t : Tm Γ a) :=
  ∀ u v, Below (marker K) u t → Below (marker K) v t →
    D.see u = D.see v → C.see u = C.see v

theorem detects_under {C D : Scope K Γ (a ⇒ b)} {u : Tm (a :: Γ) b}
    (h : Detect C D (.lam u)) : Detect C.under D.under u :=
  fun _ _ l r => h _ _ (abstracted l) (abstracted r)

theorem detects_app {C D : Scope K Γ b} {f : Tm Γ (a ⇒ b)}
    (h : Detect C D (.app f t)) :
    Detect (C.left t) (D.left t) f ∧ Detect (C.right f) (D.right f) t ∧
    (D.cut = (D.right f).cut → C.cut = (C.right f).cut) := by
  exact ⟨fun _ _ l r => h _ _ (ap l (self _ _)) (ap r (self _ _)),
    fun _ _ l r => h _ _ (ap (self _ _) l) (ap (self _ _) r),
    h _ _ (least _ _) (ap (self _ _) (least _ _))⟩

theorem later (C D : Scope K Γ b) (f : Tm Γ (a ⇒ b)) (r : Roles Γ)
    (p : D.cut = (D.right f).cut → C.cut = (C.right f).cut)
    (h : Later m s Γ.length) (v : starts m Γ.length) :
    Later (follow C r m f) (follow D r s f) Γ.length := by
  rw [follow,follow]
  split
  · exact ⟨Nat.le_refl _,fun _ => rfl⟩
  · by_cases e : D.cut = (D.right f).cut
    · rw [ite_eq_left e,ite_eq_left (p e)]
      exact ⟨h.1,by simp⟩
    · rw [ite_eq_right e]
      split
      · exact ⟨v,by simp⟩
      · exact ⟨Nat.le_refl _,by simp⟩

theorem follow_ok (C : Scope K Γ b) (f : Tm Γ (a ⇒ b)) (r : Roles Γ)
    (v : starts m Γ.length) : starts (follow C r m f) Γ.length := by
  rw [follow]
  split
  · exact Nat.le_refl _
  · split
    · exact v
    · exact Nat.le_refl _

theorem transfer (r : Roles Γ) (q : Bool) (v : starts m Γ.length)
    (h : Later m s Γ.length) (z : Detect C D t) (p : check k C r q m t = true) :
    check k D r q s t = true := by
  induction t generalizing m s q with
  | var =>
    exact decide_eq_true (Nat.le_trans (fewer h _) (of_decide_eq_true p))
  | con => rfl
  | lam t ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at p ⊢
    exact ⟨Nat.le_trans (fewer h _) p.1,ih _ _ (starts_more v) (later_more h)
      (detects_under z) p.2⟩
  | app f t l u =>
    obtain ⟨i,j,e⟩ := detects_app z
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at p ⊢
    exact ⟨Nat.le_trans (fewer h _) p.1,l _ _ v h i p.2.1,
      u _ _ (follow_ok _ _ _ v) (later _ _ _ _ e h v) j p.2.2⟩

end Matching.Frontier
