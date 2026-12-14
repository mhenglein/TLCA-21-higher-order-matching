import AdvQueueSelector

/-! Properties of positive numerals needed to play the two games. -/
namespace Matching.Adversary.Queue

open Trim
open Branch (positiveC)
open Powers (numeral join observe offset up dark nil)
open Colours (Hue call P selects)

theorem positive_congr {s t : Tm [] C} (h : Conv s t) (p : positiveC t) : positiveC s := by
  obtain ⟨n,k⟩ := p
  exact ⟨n,h.trans k⟩

theorem apply_triple {t : Tm [] P} {i : Hue} (h : selects t i)
    (x : Hue → Tm [] C) (p : ∀ j, positiveC (x j)) : Conv (call t x) (x i) := by
  let f (j) := Classical.choose (p j)
  have e (j) : Conv (x j) (numeral (f j + 1)) := Classical.choose_spec (p j)
  apply (Conv.app (Conv.app (Conv.app (.refl t) (e 0)) (e 1)) (e 2)).trans
  exact (h f).trans (e i).symm

theorem join_number (n m : Nat) :
    Conv (join (numeral n) (numeral m)) (numeral (n*m)) (Γ := []) := by
  apply Powers.recognize.mp
  change eval dark nil (numeral n) (eval dark nil (numeral m) up) (some 0) = _
  have a : up = offset 1 := by
    funext v
    cases v <;> simp [up,offset,Nat.add_comm]
  have b : eval dark nil (numeral m) up = offset m := by
    funext v
    erw [Powers.eval_numeral,a,Powers.offset_power,Nat.mul_one]
  erw [b,Powers.eval_numeral,Powers.offset_power]
  simp [offset]
  rfl

theorem join_positive {s t : Tm [] C} (x : positiveC s) (y : positiveC t) :
    positiveC (join s t) := by
  obtain ⟨n,a⟩ := x
  obtain ⟨m,b⟩ := y
  have h := (Conv.app (Conv.app (Conv.refl Powers.mult) a) b).trans (join_number _ _)
  obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.ne_of_gt (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos m)))
  rw [e] at h
  exact ⟨k,h⟩

def reports (t : Tm [] C) (p : Prop) := positiveC t ∧ (Conv t one ↔ p)

theorem reports_eq {t v : Tm [] C} (h : Conv t v) (p : Prop) :
    reports t p ↔ reports v p := by
  have e : Conv t one ↔ Conv v one := ⟨fun x => h.symm.trans x,fun x => h.trans x⟩
  exact and_congr ⟨positive_congr h.symm,positive_congr h⟩ (iff_congr e Iff.rfl)

theorem reports_join {s t : Tm [] C} {p q : Prop} (x : reports s p) (y : reports t q) :
    reports (join s t) (p ∧ q) :=
  ⟨join_positive x.1 y.1,(Powers.join_one _ _).trans (and_congr x.2 y.2)⟩

theorem reports_scale (b : Bool) : reports (scale (!b)) (b = true) := by
  cases b with
  | false => exact ⟨⟨1,.refl _⟩,⟨fun h => (nomatch h.same_nf),fun h => (nomatch h)⟩⟩
  | true => exact ⟨⟨0,.refl _⟩,⟨fun _ => rfl,fun _ => .refl _⟩⟩

end Matching.Adversary.Queue
