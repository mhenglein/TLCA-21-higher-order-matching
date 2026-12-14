import TraceCutDecision

/-! Separation by a term allowed just one of the ordinary
parameters, together with two additional ground positions. -/
namespace Matching.TraceCut

open Cellular (run raw off Env)

variable {Γ Δ : Ctx} {a : Ty} {i : Nat} {ps : List (Trial Γ)}

theorem clash {g : Gate Γ i} {p : Trial Γ} (b : Bool) (h : Takes g p b)
    (q : Takes g p (!b)) : False := by
  have z := congrFun ((choose h (.con 1) (.con 2)).symm.trans (choose q _ _)) 0
  cases b <;> cases z

theorem exclusive {g : Gate Γ i} {p : Trial Γ} {b : Bool} (h : Takes g p b) (c : Bool) :
    run g (lamp p i c) = (b == c) := by
  by_cases u : b = c
  · subst c
    rw [BEq.rfl]
    exact h
  have r : c = !b := by cases b <;> cases c <;> first | rfl | contradiction
  rw [r]
  exact (Bool.eq_false_iff.mpr (clash _ h)).trans (by cases b <;> rfl)

def singleTrial (p : Trial Γ) (x : Var Γ a) : Trial [a] := ⟨push (p.give x) empty⟩

def Single (i : Nat) (ps : List (Trial Γ)) :=
  ∀ {a} (x : Var Γ a) (g : Gate [a] i) (m : Trial Γ → Bool),
    (∀ p ∈ ps, Takes g (singleTrial p x) (m p)) → ¬Divides ps m

def point (x : Var Γ a) : Ren [a] Γ
  | _, .vz => x
  | _, .vs j => nomatch j

theorem at_point (g : Gate [a] i) (x : Var Γ a) (p : Trial Γ) (b : Bool) :
    Takes (ren (rlift (rlift (point x))) g) p b ↔ Takes g (singleTrial p x) b := by
  unfold Takes run
  rw [eval_ren]
  have eq : (fun {c} (j : Var (Pair [a] i) c) =>
      raw (lamp p i b) (rlift (rlift (point x)) j)) = @raw _ (lamp (singleTrial p x) i b) := by
    funext c j
    cases j with
    | vz => rfl
    | vs j =>
      cases j with
      | vz => rfl
      | vs j => cases j with
        | vz => rfl
        | vs j => cases j
  rw [eq]

theorem single (h : United i ps) : Single i ps := by
  intro a x g m y
  exact h _ m fun p b => (at_point _ _ _ _).mpr (y p b)

end Matching.TraceCut
