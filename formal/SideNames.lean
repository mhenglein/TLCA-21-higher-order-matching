import SideTypes

namespace Matching.Side

open Visibility
open CompleteHead (altered exception)

/-- Variables of order at least r still have the syntactic
supplies of the current trial. Lower variables may vary. -/
structure Static (r : Nat) (e : Envs Γ) : Prop where
  safe : ∀ {a} (j : Var Γ a), Safe a (fun k => e k j)
  supplied : ∀ {a} (j : Var Γ a), r ≤ a.order →
    ∃ Δ, ∃ t : Tm Δ a, ∀ k, e k j = eval rigid reflectVars t

variable {Γ : Ctx} {a : Ty} {r i n : Nat} {e : Envs Γ}

theorem Static.start (p : TraceCut.Trial Γ) (r : Nat) :
    Static r (fun _ => p.actual) :=
  ⟨fun j => safe_term (p.give j) (fun _ => reflectVars)
    (fun x => (safe_reads_bare _).2 _ (bare_var _ x.level)),fun j _ => ⟨_,p.give j,fun _ => rfl⟩⟩

theorem Static.enter (h : Static r e) {x : Family a} (p : Safe a x) (l : a.order < r) :
    Static r (fun k => extend (x k) (e k)) := by
  constructor
  · intro _ j
    cases j with
    | vz => exact p
    | vs j => exact h.safe j
  · intro _ j m
    cases j with
    | vz => exact False.elim (Nat.not_le_of_lt l m)
    | vs j => exact h.supplied j m

theorem Static.compare (h : Static r e) (j : Var Γ a) (l : r ≤ a.order) :
    Compare i n a (fun k => e k j) (e (some n) j) := by
  obtain ⟨_,t,p⟩ := h.supplied j l
  simp only [p]
  exact term t (fun _ => reflectVars) reflectVars (fun x => base (bare_var _ x.level) _)

end Matching.Side
