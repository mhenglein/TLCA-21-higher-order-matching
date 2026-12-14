import AdvQueueOps

/-! Exact evaluation on each script. Every result along the computation
is a positive numeral. This is why the read projection law applies. -/
namespace Matching.Adversary.Queue

open Trim
open Powers (join fixes)
open Colours (P Hue Pattern singleM plain)

variable {n N : Nat} {α : Type} (r : Representation α N) (g : Game α)

theorem supply_eq (i : Hue) (u : Pattern n) :
    extendBy (singleM i) (plain u) = plain (extendBy i u) := by
  funext j
  cases j using Fin.cases <;> rfl

theorem move_congr {k l : Tm [] (Result (State N))}
    (h : Conv k l) (s : α) (x : Tm [] C) : Conv (move r k s x) (move r l s x) :=
  .app (.app h (.refl _)) (.refl _)

theorem play_run (w : Script (n+1)) (u : Pattern n) (e : Hue × α) (x : Tm [] C) :
    Conv (play r (callback (actions r g) (plain u) w) e x)
      (move r (run (actions r g) w (plain (extendBy e.1 u))) e.2 x) := by
  rw [← supply_eq]
  exact move_congr r (enter _ _ _ _) _ _

theorem reports_both {l : Bool → Tm [] C} {p : Bool → Prop}
    (h : ∀ d, reports (l d) (p d)) : reports (join (l false) (l true)) (∀ d, p d) := by
  obtain ⟨a,b⟩ := reports_join (h false) (h true)
  exact ⟨a,b.trans ⟨fun ⟨f,t⟩ d => by cases d <;> assumption,fun v => ⟨v false,v true⟩⟩⟩

theorem game_run {w : Script n} {p : Plan n} (rep : Represents w p)
    (s : α) (u : Pattern n) (x : Tm [] C) :
    reports (move r (run (actions r g) w (plain u)) s x) (wins g p s u) := by
  induction rep generalizing s with
  | stop =>
    erw [run_stop,wins,reports_eq (finish_eq r g s x)]
    exact reports_scale _
  | @read n w p t j _ k _ ih =>
    erw [run_read,wins,reports_eq (receive_eq r g _ _ _ _)]
    have h := apply_triple (k u) _ (fun i => (ih (g.get s i) u).1)
    rw [reports_eq h]
    exact ih _ _
  | @write n w p b _ ih =>
    erw [run_write,wins,reports_eq (branch_eq r g _ _ _ _)]
    apply reports_both (l := fun d =>
      play r (callback (actions r g) (plain u) w) (g.put s b d) x)
    intro d
    rw [reports_eq (play_run _ _ _ _ _ _)]
    exact ih _ _

def gameTest : Test (State N) :=
  .lam (.app Powers.mult (resume r (invoke (actions r g) (.var .vz)) g.start one))

theorem game_apply (v : Tm [] (X (State N))) :
    Conv (.app (gameTest r g) v)
      (.app Powers.mult (move r (invoke (actions r g) v) g.start one)) := by
  apply (Conv.beta _ _).trans
  rw [sub,resume_sub,invoke_sub]
  exact .refl _

theorem checks_one (t : Tm [] C) : fixes (.app Powers.mult t) ↔ Conv t one := by
  constructor
  · intro h
    exact ((Powers.join_one _ _).mp h.1).1
  · intro h
    have p (x : Tm [] C) : Conv (join t x) x := by
      apply (Conv.app (Conv.app (.refl _) h) (.refl _)).trans
      apply by_eval
      intro e
      rfl
    exact ⟨p _,p _⟩

theorem game_test {w : Script 0} {p : Plan 0} (rep : Represents w p) :
    fixes (.app (gameTest r g) (program (State N) w)) ↔ won g p := by
  rw [Colours.respects (game_apply _ _ _),checks_one]
  have h := game_run r g rep g.start Fin.elim0 one
  have e : plain (n := 0) Fin.elim0 = Fin.elim0 := by funext i; exact Fin.elim0 i
  rw [e] at h
  exact ((reports_eq (move_congr r (initial _ _) _ _) _).mpr h).2

end Matching.Adversary.Queue
