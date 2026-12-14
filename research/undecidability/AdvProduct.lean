import AdvCalibration

/-! At the target Church one, multiplication is an exact conjunction
on arbitrary closed terms, including those with rigid constants. -/
namespace Matching.Adversary.Powers

open Trim

variable {Γ : Ctx} {a : Ty}

def mult : Tm Γ (C ⇒ C ⇒ C) :=
  .lam (.lam (.lam (.app (.var (.vs (.vs .vz))) (.app (.var (.vs .vz)) (.var .vz)))))

def join (s t : Tm Γ C) : Tm Γ C := .app (.app mult s) t

theorem shape (t : Tm [] C) :
    (∀ y, eval dark nil t up y = none) ∨ ∃ n, Conv t (numeral n) := by
  have v := good_term (J := Unit) t (fun _ _ => nil) (fun i => nomatch i)
  have g : Ground (J := Unit) (fun _ e => eval dark nil t up (e 0)) :=
    v id _ next_good id _ (coordinate 0)
  rcases g with h | ⟨j,p,h⟩
  · exact Or.inl (fun y => h ones (fun _ => y))
  · exact Or.inr ⟨weight p ones,recognize.mp
      ((h ones (fun _ => some 0)).trans (by simp [offset]))⟩

def scaleBy (n : Nat) : (a : Ty) → Model a → Model a → Prop
  | .atom _, x, y => ∀ k, y = some k → ∃ i, x = some i ∧ i * n = k
  | .arr a b, f, g => ∀ x y, scaleBy n a x y → scaleBy n b (f x) (g y)

theorem black_scale (n : Nat) (a : Ty) : scaleBy n a (black a) (black a) := by
  induction a with
  | atom => exact fun _ h => nomatch h
  | arr _ _ _ ih => exact fun _ _ _ => ih

theorem term_scale (n : Nat) (t : Tm Γ a) (e g : Assignment Counts Γ)
    (h : ∀ {b} (j : Var Γ b), scaleBy n b (e j) (g j)) :
    scaleBy n a (eval dark e t) (eval dark g t) := by
  induction t with
  | var j => exact h j
  | con => exact black_scale _ _
  | app _ _ ih k => exact ih e g h _ _ (k e g h)
  | lam _ ih =>
    intro u v p
    apply ih (extend u e) (extend v g)
    intro _ j
    cases j with
    | vz => exact p
    | vs i => exact h i

theorem scaled (t : Tm [] C) :
    ∃ n, scaleBy n U up (eval dark nil t up) ∧ (n ≠ 0 → Conv t (numeral n)) := by
  rcases shape t with h|⟨n,h⟩
  · refine ⟨0,?_,fun k => (k rfl).elim⟩
    intro x y _ k e
    rw [h] at e
    cases e
  · refine ⟨n,?_,fun _ => h⟩
    intro x y r k e
    erw [h.semantic dark,eval_numeral] at e
    have f : up = offset 1 := by
      funext v
      cases v <;> simp [up,offset,Nat.add_comm]
    erw [f,offset_power,Nat.mul_one] at e
    cases y with
    | none => cases e
    | some j =>
      obtain ⟨i,rfl,rfl⟩ := r j rfl
      refine ⟨i+1,rfl,?_⟩
      exact (Nat.succ_mul _ _).trans ((Nat.add_comm _ _).trans (Option.some.inj e))

theorem factors {i n : Nat} (e : i * n = 1) : i = 1 ∧ n = 1 := by
  cases n with
  | zero => simp at e
  | succ n =>
    rw [Nat.mul_succ] at e
    have h : i = 1 := by
      cases i with
      | zero => simp at e
      | succ => omega
    rw [h,Nat.one_mul] at e
    exact ⟨h,by omega⟩

theorem join_one (s t : Tm [] C) : Conv (join s t) one ↔ Conv s one ∧ Conv t one := by
  constructor
  · intro h
    have p : observe (join s t) = some 1 := recognize.mpr h
    obtain ⟨n,r,u⟩ := scaled t
    have w : scaleBy n o (some 0) (some 0) := fun k e =>
      ⟨0,rfl,(Nat.zero_mul _).trans (Option.some.inj e)⟩
    obtain ⟨i,l,e⟩ := term_scale n s nil nil (fun j => nomatch j) _ _ r _ _ w 1 p
    obtain ⟨rfl,rfl⟩ := factors e
    exact ⟨recognize.mp l,u (by decide)⟩
  · rintro ⟨p,q⟩
    exact (Conv.app (Conv.app (.refl _) p) q).trans (conv_iff.mpr rfl)

end Matching.Adversary.Powers
