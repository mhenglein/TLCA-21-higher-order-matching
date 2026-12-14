import AdvBypass

/-! Pack the five tests into the single equation of Theorem 3.22.
The rule, initialisation and expansion tuples are independent. -/
namespace Matching.Adversary.Equation

open Bypass

variable {i l n : Nat} {Γ Δ : Ctx} {a : Ty}

structure Supply (i n l : Nat) where
  rules : Fin l → Tm [] (Rule i n)
  init : Tm [] (Rule i n)
  expand : Tm [] (Star i n)

def call (r : Supply i n l) (x : Tm Γ (fullType i n l))
    (z : Tm Γ (K i n)) (p : Tm Γ (Endo i n)) : Tm Γ (K i n) :=
  .app (.app (.app (.app (supply x (fun j => sub empty (r.rules j)))
    (sub empty r.init)) z) (sub empty r.expand)) p

abbrev Y (i n : Nat) :=
  Endo i n ⇒ K i n ⇒ K i n ⇒ K i n ⇒ K i n ⇒ O i

def leftSide (L : Letters n) (f h g : Supply i n l) :
    Tm [fullType i n l] (Y i n ⇒ O i) :=
  .lam (.app (.app (.app (.app (.app (.var .vz)
    (.lam (call f (.var (.vs (.vs .vz))) (.var .vz) (Bypass.ident i n))))
    (call h (.var (.vs .vz)) (proj i L.one) (delta L L.dot)))
    (call g (.var (.vs .vz)) (proj i L.one) (delta L L.dot)))
    (call g (.var (.vs .vz)) (proj i L.one) (delta L L.one)))
    (call g (.var (.vs .vz)) (proj i L.one) (delta L L.zero)))

def rightSide (i : Nat) (L : Letters n) : Tm [] (Y i n ⇒ O i) :=
  .lam (.app (.app (.app (.app (.app (.var .vz) (Bypass.ident i n))
    (proj i L.mark)) (proj i L.mark)) (proj i L.zero)) (proj i L.one))

def equation (L : Letters n) (f h g : Supply i n l) : Problem :=
  ⟨[fullType i n l],Y i n ⇒ O i,leftSide L f h g,rightSide i L⟩

theorem supply_sub (σ : Sub Γ Δ) (x : Tm Γ (fullType i n l))
    (r : Fin l → Tm Γ (Rule i n)) :
    sub σ (supply x r) = supply (sub σ x) (fun j => sub σ (r j)) := by
  induction l with
  | zero => rfl
  | succ l ih => exact ih (.app x (r 0)) (fun j => r j.succ)

theorem call_sub (L : Letters n) (r : Supply i n l) (σ : Sub Γ Δ)
    (x : Tm Γ (fullType i n l))
    (e : sub σ x = sub empty (witness i L l))
    (z : Tm Γ (K i n)) (p : Tm Γ (Endo i n)) :
    Conv (sub σ (call r x z p)) (use L (sub σ z) (sub σ p)) := by
  simp only [call,sub,supply_sub,e]
  exact erased L _ _ _ _ _

theorem round (L : Letters n) (r : Supply i n l) (σ : Sub Γ Δ)
    (x : Tm Γ (fullType i n l))
    (e : sub σ x = sub empty (witness i L l)) (j : Fin n) :
    Conv (sub σ (call r x (proj i L.one) (delta L j))) (proj i (choice L j)) := by
  refine (call_sub L r σ x e _ _).trans ?_
  refine Conv.trans ?_ ((Conv.subst σ (data_row L j)).trans (sub_proj _ _))
  unfold use
  rw [sub,sub,sub_sub,empty_unique (fun x => sub σ (empty x)) empty]
  exact .refl _

theorem shift_closed (v : Tm [] a) :
    ren (shift (Γ := Γ) (a := b)) (sub empty v) = sub empty v := by
  rw [ren_sub,empty_unique (fun x => ren shift (empty x)) empty]

theorem all_systems (L : Letters n) (f h g : Supply i n l) :
    Solvable (equation L f h g) := by
  let σ : Sub [fullType i n l] [] := push (witness i L l) empty
  let τ := @slift _ _ (Y i n) σ
  have e : sub τ (.var (.vs .vz)) = sub empty (witness i L l) := by
    change ren shift (witness i L l) = _
    conv => lhs; arg 2; rw [← sub_id (witness i L l)]
    rw [empty_unique vars empty,shift_closed]
  have v : sub (slift (b := K i n) τ) (.var (.vs (.vs .vz))) = sub empty (witness i L l) := by
    change ren shift (sub τ (.var (.vs .vz))) = _
    rw [e,shift_closed]
  have p := round L h τ _ e L.dot
  have q := round L g τ _ e L.dot
  have r := round L g τ _ e L.one
  have s := round L g τ _ e L.zero
  simp only [choice,L.different,L.zero_dot,L.zero_one,if_pos] at p q r s
  refine ⟨σ,.lam (.app (.app (.app (.app (.app (.refl _) (.lam ?_)) p) q) r) s)⟩
  exact (call_sub L f _ _ v _ _).trans (guard L _)

end Matching.Adversary.Equation
