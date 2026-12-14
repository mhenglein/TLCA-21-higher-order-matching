import AdvTraceAction

/-! Lengths of traces are sums of monomials in the activation bits.
Repeated factors in a monomial and repeated monomials are allowed. -/
namespace Matching.Adversary.Trace

open Trim
open Powers (numeral observe recognize up)

variable {J : Type} {Γ : Ctx}

def terms : Word J → List (List J)
  | .empty => []
  | .letter _ => [[]]
  | .seq l r => terms l ++ terms r
  | .gate j r => (terms r).map (j :: ·)

def hits (s : Bits J) (ps : List (List J)) := ps.countP (fun p => p.all s)

def off : Bits J := fun _ => false
def on : Bits J := fun _ => true

theorem hits_add (s : Bits J) (l r : List (List J)) :
    hits s (l ++ r) = hits s l + hits s r := by simp [hits]

theorem hits_gate (s : Bits J) (i : J) (ps : List (List J)) :
    hits s (ps.map (i :: ·)) = if s i then hits s ps else 0 := by
  cases h : s i <;> simp [hits,List.countP_map,Function.comp_def,h]

theorem hits_on (ps : List (List J)) : hits on ps = ps.length := by
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    have h : a.all on = true := List.all_eq_true.mpr (fun _ _ => rfl)
    simp [hits,h] at ih ⊢
    omega

theorem tally (w : Word J) (s : Bits J) (x : Base) :
    emit s (fun _ => up) w x = Powers.offset (hits s (terms w)) x := by
  induction w generalizing x with
  | empty => exact (Powers.offset_zero x).symm
  | letter j =>
    change up x = Powers.offset 1 x
    cases x <;> simp [up,Powers.offset,Nat.add_comm]
  | seq _ _ h k =>
    rw [emit,terms,hits_add,h,k,Powers.offset_add]
  | gate j w h =>
    rw [emit,terms,hits_gate,h]
    cases s j <;> simp [Powers.offset_zero]

/-- One polynomial, with nonnegative integer coefficients, for every
assignment of arbitrarily many independent higher-order switches. -/
theorem polynomial (σ : Bits J → Sub Γ []) (h : Supply σ) (v : Tm Γ C) :
    (∀ s, observe (sub (σ s) v) = none) ∨
      ∃ ps : List (List J), ∀ s, Conv (sub (σ s) v) (numeral (hits s ps)) := by
  obtain ⟨w,_,i,k⟩ := word_form σ h v
  have f (s : Bits J) : observe (sub (σ s) v) =
      Powers.offset (hits s (terms w)) (endAt i (fun _ => some 0)) :=
    (k s (fun _ => up) (fun _ => some 0)).trans (tally _ _ _)
  cases i with
  | none => exact Or.inl f
  | some j =>
    right
    refine ⟨terms w,fun s => recognize.mp ?_⟩
    rw [f]
    exact congrArg some (Nat.add_zero _)

end Matching.Adversary.Trace
