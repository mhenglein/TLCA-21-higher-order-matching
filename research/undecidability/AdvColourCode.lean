import AdvColourProbe

/-! Three switches specify a set of colours. Singletons act as
projections. Turning on additional switches cannot lower a count. -/
namespace Matching.Adversary.Colours

open Trim
open Powers (numeral fixes observe recognize eval_numeral)
open Switch (E)

variable {Γ : Ctx}

def knob (b : Bool) : Tm Γ A := if b then E else N

def triple : Tm Γ (A ⇒ A ⇒ A ⇒ P) :=
  .lam (.lam (.lam (.lam (.lam (.lam
    (Powers.join (.app (.var (.vs (.vs (.vs (.vs (.vs .vz)))))) (.var (.vs (.vs .vz))))
      (Powers.join (.app (.var (.vs (.vs (.vs (.vs .vz))))) (.var (.vs .vz)))
        (.app (.var (.vs (.vs (.vs .vz)))) (.var .vz)))))))))

def code (m : Mask) : Tm Γ P :=
  .app (.app (.app triple (knob (m 0))) (knob (m 1))) (knob (m 2))

theorem decode (m : Mask) (x : Hue → Tm Γ C) :
    Conv (call (code m) x) (Powers.join (.app (knob (m 0)) (x 0))
      (Powers.join (.app (knob (m 1)) (x 1)) (.app (knob (m 2)) (x 2)))) := by
  apply by_eval
  intro e
  rfl

theorem id_power {α : Type} (n : Nat) (x : α) : Powers.power id n x = x := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem active (n : Nat) :
    Conv (Γ := Γ) (.app E (numeral n)) (numeral n) := by
  apply by_eval
  intro e
  funext f x
  change eval rigid e (numeral n)
    (fun y => f (eval rigid e (numeral n) id y)) x = _
  have k : (fun y => f (eval rigid e (numeral n) id y)) = f := by
    funext y
    erw [eval_numeral,id_power]
  rw [k]

theorem inactive (n : Nat) :
    Conv (Γ := Γ) (.app N (numeral (n+1))) one := by
  apply by_eval
  intro e
  funext f x
  change eval rigid e (numeral (n+1))
    (fun _ => f (eval rigid e (numeral (n+1)) id x)) x = f x
  have k : eval rigid e (numeral (n+1)) id x = x := by erw [eval_numeral,id_power]
  erw [k,eval_numeral]
  rfl

theorem triple_congr {s t u a b c : Tm Γ C} (p : Conv s a) (q : Conv t b) (r : Conv u c) :
    Conv (Powers.join s (Powers.join t u)) (Powers.join a (Powers.join b c)) :=
  Conv.app (Conv.app (.refl _) p) (Conv.app (Conv.app (.refl _) q) r)

theorem singleton (i : Hue) : selects (code (singleM i)) i := by
  intro x
  apply (decode _ _).trans
  have e : ∀ j : Hue, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases e i with rfl|rfl|rfl
  · apply (triple_congr (active _) (inactive _) (inactive _)).trans
    apply by_eval; intro v; rfl
  · apply (triple_congr (inactive _) (active _) (inactive _)).trans
    apply by_eval; intro v; rfl
  · apply (triple_congr (inactive _) (inactive _) (active _)).trans
    apply by_eval; intro v; rfl

theorem unit (m : Mask) : Conv (call (code m) (fun _ => one)) (one (Γ := [])) := by
  have h (i) : Conv (Γ := []) (.app (knob (m i)) one) one := by
    cases m i
    · exact inactive 0
    · exact active 1
  exact (decode _ _).trans ((triple_congr (h 0) (h 1) (h 2)).trans (conv_iff.mpr rfl))

theorem reset (m a : Mask) (d : ∀ i, a i = true → m i = false)
    (t : Tm [] C) (p : Branch.positiveC t) : Conv (.app (arm (code m) a) t) one := by
  have h (i) : Conv (.app (knob (m i)) (plug a t i)) one := by
    unfold plug
    split
    · next r =>
      rw [d i r]
      obtain ⟨n,q⟩ := p
      exact (Conv.app (.refl _) q).trans (inactive n)
    · cases m i
      · exact inactive 0
      · exact active 1
  exact (arm_eq _ _ _).trans ((decode _ _).trans
    ((triple_congr (h 0) (h 1) (h 2)).trans (conv_iff.mpr rfl)))

theorem valid_mask (i : Hue) {m : Mask} (k : m = singleM i ∨ m = others i) :
    Conv (Γ := []) (exclusive (code m) i) one := by
  have h (a) : Branch.neutral (arm (code m) a) := (first _ _).trans (unit _)
  apply (Powers.join_one _ _).mpr
  refine ⟨h _,?_⟩
  rcases k with rfl|rfl
  · have s := reset (singleM i) (others i) (fun j => by simp [others]) two ⟨1,.refl _⟩
    exact (Conv.app (.refl _) s).trans (h _)
  · apply reset _ _ (fun j => by simp [others])
    exact Branch.preserves _ (h _) two ⟨1,.refl _⟩

end Matching.Adversary.Colours
