import AdvGraphMark

/-! Reusing earlier states never enlarges the accepted language. -/
namespace Matching.Adversary.Queue

open Colours (Pattern)
variable {n k m : Nat} {α : Type}

def straight {k : Nat} (i : Fin k) : {n : Nat} → Plan n → Graph k n
  | _, .stop => .stop i
  | _, .write b w => .write i b (straight (k := k+1) 0 w)
  | _, .read j w => .read i j (straight (k := k+1) 0 w)

theorem straight_iff (g : Game α) (i : Fin k) (w : Plan n) (s : Fin k → α) (x : Pattern n) :
    satisfies g (straight i w) s x ↔ wins g w (s i) x := by
  induction w generalizing k with
  | stop => rfl
  | write b w ih =>
    rw [straight,satisfies,wins]
    exact forall_congr' fun _ => ih (k := k+1) 0 _ _
  | read j w ih =>
    rw [straight,satisfies,wins]
    exact ih (k := k+1) 0 _ _

theorem path (w : Graph 1 0) (h : solved stamp w) :
    ∃ p : Plan 0, ∀ {α : Type} (g : Game α), solved g w → won g p := by
  let r : Labels 0 0 := Fin.elim0
  have a : painted r Fin.elim0 := fun i => Fin.elim0 i
  have f := ancestor stamp w (fun _ => stamp.start) _ h
  obtain ⟨p,k⟩ := no_orphan (slice w).2 a f
  exact ⟨p,fun g b => preserve g k _ (fun i => Fin.elim0 i)
    (ancestor g w (fun _ => g.start) _ b)⟩

theorem graphs (M : Machine m) :
    acceptsQueue M ↔ ∃ w : Graph 1 0, solved stamp w ∧ solved (dataGame M) w := by
  rw [commonPlan]
  constructor
  · rintro ⟨p,a,b⟩
    refine ⟨straight 0 p, (straight_iff _ _ _ _ _).mpr ?_, (straight_iff _ _ _ _ _).mpr b⟩
    exact (stamp_iff _ _ _).mpr a
  · rintro ⟨w,a,b⟩
    obtain ⟨p,k⟩ := path w a
    exact ⟨p,(stamp_iff p _ _).mp (k stamp a),k _ b⟩

end Matching.Adversary.Queue
