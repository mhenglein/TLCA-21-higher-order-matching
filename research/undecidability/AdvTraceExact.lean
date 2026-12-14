import AdvTraceAnd

/-! Every nonempty conjunction is definable. Binary disjunction is
impossible even without a size or order bound on the body. -/
namespace Matching.Adversary.Trace

open Trim
variable {n : Nat}

def pin : {n : Nat} → Fin n → Var (Bank n) A
  | n+1,i => Fin.cases .vz (fun j => .vs (pin (n := n) j)) i

theorem supply_pin (s : Bits (Fin n)) (i : Fin n) : assign s (pin i) = choose i s := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact ih (fun j => s j.succ) i

def conjunction : List (Fin n) → Tm (Bank n) C
  | [] => two
  | j :: js => .app (.var (pin j)) (conjunction js)

theorem computes (js : List (Fin n)) (s : Bits (Fin n)) :
    Conv (sub (assign s) (conjunction js)) (scale (js.all s)) := by
  induction js with
  | nil => exact .refl _
  | cons j js ih =>
    rw [conjunction,sub,sub,supply_pin,List.all_cons]
    apply (Conv.app (.refl _) ih).trans
    unfold choose
    cases s j <;> cases js.all s
    · exact Colours.inactive 0
    · exact Colours.inactive 1
    · exact Colours.active 1
    · exact Colours.active 2

def computesTable (t : Tm (Bank n) C) (f : Bits (Fin n) → Bool) :=
  ∀ s, Conv (sub (assign s) t) (scale (f s))

theorem classification (f : Bits (Fin n) → Bool) (l : f off = false) (h : f on = true) :
    (∃ t, computesTable t f) ↔ ∃ js : List (Fin n), js ≠ [] ∧ ∀ s, f s = js.all s := by
  constructor
  · rintro ⟨t,p⟩
    have a := p off
    have b := p on
    rw [l] at a
    rw [h] at b
    obtain ⟨js,q,g⟩ := single_bank t a b
    refine ⟨js,q,fun s => ?_⟩
    have e := ((p s).symm.trans (g s)).same_nf
    revert e
    cases f s <;> cases js.all s <;> intro e <;> first | rfl | cases e
  · rintro ⟨js,_,p⟩
    exact ⟨conjunction js,fun s => by rw [p]; exact computes js s⟩

theorem no_or : ¬ ∃ t, computesTable (n := 2) t (fun s => s 0 || s 1) := by
  rw [classification _ rfl rfl]
  rintro ⟨js,a,k⟩
  rcases js with _|⟨i,js⟩
  · exact a rfl
  · let s (j : Fin 2) := decide (j ≠ i)
    have b : (s 0 || s 1) = true := by
      have p : ∀ i : Fin 2, (decide ((0 : Fin 2) ≠ i) || decide ((1 : Fin 2) ≠ i)) = true :=
        by decide
      exact p _
    have d : s i = false := by simp [s]
    have t := k s
    rw [List.all_cons,d,b] at t
    cases t

end Matching.Adversary.Trace
