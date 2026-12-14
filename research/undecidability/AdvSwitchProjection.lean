import AdvSwitchAction
import AdvHidden

/-! Three diagonal observations force a fixed choice among independently
varying higher-order switches. An ordinary mixed assignment needs no
test of its own. -/
namespace Matching.Adversary.Switch

open Trim
open Powers (dark nil up observe recognize numeral)

variable {J : Type} {Γ : Ctx}

def Supply (σ : Run J → Sub Γ []) :=
  ∀ {a} (i : Var Γ a), Safe (fun s _ => eval dark nil (σ s i))

theorem measured (σ : Run J → Sub Γ []) (p : Supply σ) (t : Tm Γ C) :
    (∀ s, observe (sub (σ s) t) = none) ∨
    ∃ w, Cost w ∧ ∀ s, observe (sub (σ s) t) = some (w s) := by
  have k := safe_term t (fun s _ {_} i => eval dark nil (σ s i)) p
  have d : Ground (J := J) (fun s e =>
      eval dark (fun i => eval dark nil (σ s i)) t up (e 0)) :=
    ((k.ap next_safe).ap (coordinate 0)).good
  rcases d with q | ⟨i,w,h,q⟩
  · left
    intro s
    rw [observe,eval_sub]
    exact q s (fun _ => some 0)
  · right
    refine ⟨w,h,fun s => ?_⟩
    rw [observe,eval_sub]
    exact q s (fun _ => some 0)

theorem numeric (σ : Run J → Sub Γ []) (p : Supply σ) (t : Tm Γ C) {m : Nat}
    (a : Conv (sub (σ lo) t) (numeral m)) :
    ∃ w, Cost w ∧ w lo = m ∧ ∀ s, observe (sub (σ s) t) = some (w s) := by
  have l := recognize.mpr a
  rcases measured σ p t with h|⟨w,h,k⟩
  · rw [h] at l; cases l
  · exact ⟨w,h,Option.some.inj ((k _).symm.trans l),k⟩

theorem interval (σ : Run J → Sub Γ []) (p : Supply σ) (t : Tm Γ C)
    {m n : Nat} (a : Conv (sub (σ lo) t) (numeral m))
    (b : Conv (sub (σ hi) t) (numeral n)) (u : J → Bool) :
    ∃ k, m ≤ k ∧ k ≤ n ∧ Conv (sub (σ (some u)) t) (numeral k) := by
  obtain ⟨w,h,r,k⟩ := numeric σ p t a
  have q := Option.some.inj ((k _).symm.trans (recognize.mpr b))
  subst m n
  exact ⟨_,h.lower u,h.upper u,recognize.mp (k _)⟩

theorem forced (σ : Run J → Sub Γ []) (p : Supply σ) (t : Tm Γ C)
    (a : Conv (sub (σ lo) t) one)
    (b : Conv (sub (σ hi) t) two)
    {m : Nat} (c : Conv (sub (σ boost) t) (numeral m)) (d : m ≤ 4) :
    m = 4 ∧ ∃ j, ∀ u, Conv (sub (σ (some u)) t) (scale (u j)) := by
  obtain ⟨w,h,l,k⟩ := numeric σ p t (m := 1) a
  have q : w hi = 2 := Option.some.inj ((k _).symm.trans (recognize.mpr b))
  have r := Option.some.inj ((k _).symm.trans (recognize.mpr c))
  subst m
  obtain ⟨m,j,e⟩ := h.small l (Nat.le_of_eq q.symm) d
  refine ⟨m,j,fun u => ?_⟩
  have x := recognize.mp (k (some u))
  rw [e] at x
  cases f : u j <;> rw [f] at x <;> exact x

def slots : Nat → Ctx
  | 0 => []
  | n+1 => A :: slots n

def fill : {n : Nat} → (Fin n → J) → Run J → Sub (slots n) []
  | 0, _, _ => empty
  | n+1, f, s => push (action (f 0) s) (fill (n := n) (fun i => f i.succ) s)

theorem fill_safe {n : Nat} (f : Fin n → J) : Supply (fill f) := by
  induction n with
  | zero => intro _ i; cases i
  | succ n ih =>
    intro _ i
    cases i with
    | vz => exact action_safe _
    | vs j => exact ih (fun i => f i.succ) j

theorem three_tests {n : Nat} (t : Tm (slots n) C)
    (a : Conv (sub (fill id lo) t) one)
    (b : Conv (sub (fill id hi) t) two)
    (c : Conv (sub (fill id boost) t) (numeral 4)) :
    ∃ j, ∀ u, Conv (sub (fill id (some u)) t) (scale (u j)) :=
  (forced _ (fill_safe id) t a b (m := 4) c (Nat.le_refl _)).2

theorem witness (s : Run Unit) :
    Conv (Γ := []) (.app (action () s) two)
      (match s with
       | none => numeral 4
       | some u => scale (u ())) := by
  cases s with
  | none => exact conv_iff.mpr rfl
  | some u =>
    cases h : u () <;> simp only [action,h,if_true,if_false,Bool.false_eq_true] <;>
      exact conv_iff.mpr rfl

end Matching.Adversary.Switch
