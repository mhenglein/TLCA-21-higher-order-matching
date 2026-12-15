import RigidMinimum

/-! Eta expansion preserves the original parameter depths of a beta
normal body. All new variables are above the old level cutoff. -/
namespace Matching.OnceSix.Rigid
variable {Γ Δ : Ctx} {a : Ty} {m d : Nat} {K : List Nat} {S : Sig}

theorem lift_bill (t : Tm Γ a) (ρ : Ren Γ Δ) (g : m ≤ Γ.length) (k : m ≤ Δ.length)
    (u : ∀ {b} (x : Var Γ b), tax m (ρ x) = tax m x) :
    bill m K d (ren ρ t) = bill m K d t := by
  induction t generalizing Δ d with
  | var x => simp only [ren,bill,u x]
  | con => rfl
  | app _ _ l r => simp only [ren,bill,l ρ g k u,r ρ g k u]
  | @lam a Γ b _ ih =>
    rw [ren,bill,bill]
    apply ih (rlift (b := a) ρ) (Nat.le_succ_of_le g) (Nat.le_succ_of_le k)
    intro _ x
    cases x with
    | vz => simp only [rlift,tax,Var.level,ite_eq_right (Nat.not_lt_of_le k),ite_eq_right (Nat.not_lt_of_le g)]
    | vs x => exact u x

def Expand (m : Nat) (K : List Nat) (d : Nat) (S : Sig) (t : Tm Γ a) :=
  ∃ v : Tm Γ a, Conv t v ∧ Long v ∧ Uses S v ∧ bill m K d v = 0

theorem eta_head (a : Ty) :
    ∀ {Γ : Ctx} {d : Nat} (t : Tm Γ a), Head t → Uses S t → m ≤ Γ.length →
    bill m K d t = 0 → Expand m K d S t := by
  induction a with
  | atom => exact fun t h u _ q => ⟨t,.refl _,.base h,u,q⟩
  | arr a b l r =>
    intro Γ d t h u w q
    have v := Nat.le_succ_of_le w
    have i : bill m K (d+1) (.var (.vz : Var (a :: Γ) a)) = 0 := by
      simp only [bill,tax,Var.level,ite_eq_right (Nat.not_lt_of_le w),ite_self]
    obtain ⟨s,e,g,p,z⟩ := l (Γ := a :: Γ) _ (.var .vz) trivial v i
    have x := Ground.ren_shape t (shift (a := a)) u
    have j : bill m K d (.app (ren shift t) s) = 0 := by
      rw [bill,lift_bill t shift w v (by intro _ y; rfl),q,z]
    obtain ⟨y,b',l',u',k'⟩ := r _ (.app (x.2.2.2 h) g) ⟨x.1,p⟩ v j
    exact ⟨.lam y,(Conv.eta t).trans (.lam ((Conv.app (.refl _) e).trans b')),.lam l',u',k'⟩

theorem eta (t : Tm Γ a) (u : Uses S t) (n : Normal t) (w : m ≤ Γ.length)
    (q : bill m K d t = 0) :
    Expand m K d S t ∧ (Clear t →
      ∃ v : Tm Γ a, Conv t v ∧ Head v ∧ Uses S v ∧ bill m K d v = 0) := by
  induction t generalizing d with
  | var i => exact ⟨eta_head _ _ (.var i) u w q,fun _ => ⟨_,.refl _,.var i,u,q⟩⟩
  | con i => exact ⟨eta_head _ _ (.con i) u w q,fun _ => ⟨_,.refl _,.con i,u,q⟩⟩
  | lam t ih =>
    obtain ⟨v,e,j,p,z⟩ := (ih u n (Nat.le_succ_of_le w) q).1
    exact ⟨⟨_,e.lam,.lam j,p,z⟩,fun h => False.elim h⟩
  | app f s l r =>
    rw [bill] at q
    obtain ⟨v,e,j,p,z⟩ := (l u.1 n.2.1 w (Nat.eq_zero_of_add_eq_zero_right q)).2 n.1
    obtain ⟨b,c,h,g,k⟩ := (r u.2 n.2.2 w (Nat.eq_zero_of_add_eq_zero_left q)).1
    have x := Conv.app e c
    have o : Head (.app v b) := .app j h
    have y : Uses S (.app v b) := ⟨p,g⟩
    have i : bill m K d (.app v b) = 0 := by rw [bill,z,k]
    obtain ⟨t',e',n',u',q'⟩ := eta_head _ _ o y w i
    exact ⟨⟨_,x.trans e',n',u',q'⟩,fun _ => ⟨_,x,o,y,i⟩⟩

end Matching.OnceSix.Rigid
