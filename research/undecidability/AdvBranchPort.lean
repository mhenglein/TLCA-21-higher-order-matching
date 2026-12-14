import AdvHidden
import AdvProduct
import AdvFactor

/-! A pair of tests of a closed argument. Each of two derived functions
preserves positive numerals. One of them must reset every positive input. -/
namespace Matching.Adversary.Branch

open Trim Hidden Powers

variable {Γ : Ctx} {a b : Ty}

def positiveC (t : Tm [] C) := ∃ n, Conv t (numeral (n+1))

def neutral (f : Tm [] A) := Conv (.app f one) one

theorem propagate (f : Tm [] A) (h : neutral f) :
    (∀ t, positiveC t → Conv (.app f t) one) ∨
    (∀ t, positiveC t → positiveC (.app f t) ∧ (Conv (.app f t) one → Conv t one)) := by
  have q : observe (.app f (numeral (0+1))) = some 1 := recognize.mpr h
  rcases unary_poly f with u | ⟨p,u⟩
  · rw [u] at q; cases q
  obtain ⟨js,r⟩ := one_weight (Option.some.inj ((u 0).symm.trans q))
  have v (t : Tm [] C) (n : Nat) (e : Conv t (numeral (n+1))) :
      Conv (.app f t) (numeral (product js (fun _ => n))) :=
    (Conv.app (.refl _) e).trans (recognize.mp ((u n).trans (congrArg some (r _))))
  cases js with
  | nil =>
    left
    rintro t ⟨n,g⟩
    exact v t n g
  | cons j js =>
    right
    rintro t ⟨n,g⟩
    have w := v t n g
    have d := big j js n
    constructor
    · obtain ⟨m,k⟩ := Nat.exists_eq_succ_of_ne_zero
        (show product (j :: js) (fun _ => n) ≠ 0 by omega)
      rw [k] at w
      exact ⟨m,w⟩
    · intro u
      have p : observe (.app f t) = some 1 := recognize.mpr u
      have e := Option.some.inj ((recognize.mpr w).symm.trans p)
      have r : n = 0 := by omega
      subst n
      exact g

theorem preserves (f : Tm [] A) (h : neutral f) (t : Tm [] C)
    (p : positiveC t) : positiveC (.app f t) := by
  rcases propagate f h with k|k
  · exact ⟨0,k t p⟩
  · exact (k t p).1

def gate (d : Bool) : Tm Γ (B ⇒ A) :=
  .lam (.lam (.app (.app (.var (.vs .vz)) (.app (control d) (.var .vz)))
    (.app (control (!d)) (.var .vz))))

def port (q : Tm Γ B) (d : Bool) : Tm Γ A := .app (gate d) q

def probe (q : Tm Γ B) : Tm Γ C :=
  join (.app (.app q one) one)
    (.app (port q true) (.app (port q false) two))

def valid (q : Tm [] B) := Conv (probe q) one

theorem starts (q : Tm [] B) (h : valid q) (d : Bool) : neutral (port q d) := by
  have e : Conv (.app (port q d) one) (.app (.app q one) one) := by
    apply by_eval
    intro g
    cases d <;> rfl
  exact e.trans ((join_one _ _).mp h).1

theorem resets (q : Tm [] B) (h : valid q) :
    ∃ d, ∀ t, positiveC t → Conv (.app (port q d) t) one := by
  rcases propagate _ (starts q h true) with k|k
  · exact ⟨true,k⟩
  rcases propagate _ (starts q h false) with l|l
  · exact ⟨false,l⟩
  have a := l two ⟨1,.refl _⟩
  have y := a.2 ((k _ a.1).2 ((join_one _ _).mp h).2)
  cases y.same_nf

theorem at_two (d : Bool) : Conv (Γ := []) (.app (control d) two) (scale d) := by
  cases d <;> exact conv_iff.mpr rfl

theorem port_bit (d e : Bool) :
    Conv (Γ := []) (.app (port (bit d) e) two) (scale (if d then e else !e)) := by
  have p : Conv (Γ := []) (.app (port (bit d) e) two)
      (.app (.app (bit d) (.app (control e) two)) (.app (control (!e)) two)) := by
    apply by_eval
    intro g
    cases e <;> rfl
  exact p.trans ((Conv.app (Conv.app (.refl _) (at_two e)) (at_two (!e))).trans
    (pick _ _ _))

theorem passes (d : Bool) : Conv (.app (port (bit d) d) two) (two (Γ := [])) := by
  cases d <;> exact port_bit _ _

theorem misses (d : Bool) : Conv (.app (port (bit d) (!d)) two) (one (Γ := [])) := by
  cases d <;> exact port_bit _ _

theorem bit_valid (d : Bool) : valid (bit d) := by
  apply (join_one _ _).mpr
  constructor
  · cases d <;> exact conv_iff.mpr rfl
  · cases d with
    | false => exact (Conv.app (.refl _) (passes false)).trans (misses false)
    | true =>
      refine (Conv.app (Conv.refl (port (bit true) true)) (misses true)).trans ?_
      apply by_eval
      intro g
      rfl

theorem same (t : Tm Γ a) : Cellular.Tracks t t :=
  fun i c v w h => Cellular.same c i t v w h

theorem apply_tracks {f g : Tm Γ (a ⇒ b)} {s t : Tm Γ a}
    (p : Cellular.Tracks f g) (q : Cellular.Tracks s t) :
    Cellular.Tracks (.app f s) (.app g t) :=
  fun i c v w h => p i c v w h (Cellular.give c s v) (Cellular.give c t w) (q i c v w h)

theorem lam_tracks {s t : Tm (a :: Γ) b} (h : Cellular.Tracks s t) :
    Cellular.Tracks (.lam s) (.lam t) := by
  intro i c v w k x y r
  rw [Cellular.lam_value,Cellular.lam_value]
  exact h i c _ _ (Cellular.raise k r)

theorem gate_tracks (d e : Bool) : Cellular.Tracks (Γ := Γ) (gate d) (gate e) :=
  lam_tracks (lam_tracks (apply_tracks (apply_tracks (same _)
    (apply_tracks (control_tracks d e) (same _))) (apply_tracks (control_tracks (!d) (!e)) (same _))))

end Matching.Adversary.Branch
