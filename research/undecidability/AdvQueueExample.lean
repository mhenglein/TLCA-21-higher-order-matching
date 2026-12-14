import AdvQueueEscape

/-! Two writes followed by two reads. The monitored word is
put 0, put 1, get 0, get 1. State 5 is a rejecting sink. -/
namespace Matching.Adversary.Queue

def sample : Machine 6 where
  start := 0
  final s := s == 4
  put s b := if s == 0 && !b then 1 else if s == 1 && b then 2 else 5
  get s b := if s == 2 && !b then 3 else if s == 3 && b then 4 else 5

def pairPlan (i j : Fin 2) : Plan 0 :=
  .write false (.write true (.read i (.read j .stop)))

theorem sample_run : acceptsQueue sample := by
  apply Runs.put false
  apply Runs.put true
  apply Runs.get
  apply Runs.get
  exact Runs.stop rfl

theorem pair_order (i j : Fin 2) : won fifo (pairPlan i j) ↔ i = 1 ∧ j = 0 := by
  rw [← ordered_empty,pairPlan,ordered_write,ordered_write,ordered_read _ _ _ (by decide),
    ordered_read _ _ _ (by omega),ordered_stop _ (by omega)]
  omega

theorem sample_solution :
    Solves (matching sample) (push (program (Q 6) (literal (pairPlan 1 0))) empty) := by
  apply (plays (realizes _) sample).mpr
  refine ⟨(pair_order _ _).mpr ⟨rfl,rfl⟩,?_⟩
  intro _ _
  rfl

theorem reverse_fails :
    ¬ Solves (matching sample) (push (program (Q 6) (literal (pairPlan 0 1))) empty) := by
  rw [plays (realizes _) sample,pair_order]
  exact fun h => (by decide : (0 : Fin 2) ≠ 1) h.1.1

end Matching.Adversary.Queue
