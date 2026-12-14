import AdvBasis

/-! Closing the numerical proof under both control operations.
All hypotheses of the abstract control interface are now discharged. -/
namespace Matching.Adversary.Arena.Code

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}

variable {B : Board (Fin d)} {s t : Terms d n} {u : Results d (n+2)}

theorem response_good {r : Results d n} (I : Type) (p : Response B r) :
    Probe.Good (Gate B) (I := I) A (fun z _ => answer (r z.1)) :=
  view_good (d := 1) (I := I) p

theorem allowed_stop (T : Triple (Fin d)) (p : Term (language B) (Box d) s) :
    Allows B A (fun r => done B r.mode (r.slots none) (s r)) := by
  have l (r : Row (Fin d) n) := done_closed B r.mode (r.slots none) (s := s r) (term_closed (basis B) p r)
  refine ⟨l,?_⟩
  intro m ρ I
  have q := term_view (basis B) (term_pull p ρ)
  have x := response_good I (stop_view T q)
  change Probe.Good (Gate B) (I := I) A
    (fun z _ => answer (stopRaw B z.1.mode (s (pull ρ z.1))))
  exact x

theorem allowed_step (P : Palette (Fin d)) (a : Act)
    (p : Term (language B) (Box d) s) (q : Term (language B) (Box d) t)
    (h : Term (language B) A u) :
    Allows B A (fun r => join B P r.mode (r.slots none) a (s r) (t r) (fun i => u (more r i))) := by
  constructor
  · intro r
    exact join_closed B P _ _ _ (term_closed (basis B) p r) (term_closed (basis B) q r)
      (fun _ => term_closed (basis B) h _)
  intro m ρ I
  have b := term_view (basis B) (term_pull p ρ)
  have c := term_view (basis B) (term_pull q ρ)
  have y := term_view (d := 1) (basis B) (term_pull h (raiseIndex ρ))
  unfold join
  have v := response_good I (step_view P a b c y)
  simp only [pull_more] at v
  exact v

theorem valid (B : Board (Fin d)) (P : Palette (Fin d)) :
    Valid (language B) (engine B P) where
  pure := pure_box d
  token := allowed_token B
  done := allowed_stop P.triple
  join := fun p q h a => allowed_step P a p q h

end Matching.Adversary.Arena.Code
