import AdvProbeClass

/-! The identity probe recovers a genuine iterator in the entire
function-space model, including on arguments that are not shifts. -/
namespace Matching.Adversary.Probe

open Trim
open Trace (Base Ops Bits Ground emit endAt insert)
open Powers (Model Counts dark nil count)

def twoVars (f : Model U) (y : Model o) : Assignment Counts [o,U] :=
  extend (a := o) (D := Counts) y (extend (a := U) (D := Counts) f nil)

theorem free_form {p : Model C} (h : regular C p) :
    (∀ x y, p id x = p id y) ∨
    ∃ w : Trace.Word Empty, ∀ f x, p f x = emit (J := Empty) Empty.elim (symbols f) w x := by
  obtain ⟨t,rfl⟩ := h
  have k : Trace.Good (J := Empty) C
      (fun _ e u => eval dark (twoVars (e 0) (u 0)) t) := by
    refine Trace.fundamental t (fun _ e u => twoVars (e 0) (u 0)) ?_
    intro a i
    cases i with
    | vz => exact Trace.endpoint 0
    | vs j =>
      cases j with
      | vz => exact Trace.letter 0
      | vs j => cases j
  rcases Trace.church k with l|⟨w,_,r⟩
  · exact Or.inl (l Empty.elim (fun _ => Powers.up) (fun _ => some 0))
  · exact Or.inr ⟨w,fun f => congrFun (r Empty.elim (fun _ => Powers.up) (fun _ => some 0) f)⟩

theorem iterator {p : Model C} (h : regular C p)
    (a : p id (some 0) = some 0) (b : p id (some 1) = some 1) :
    ∃ n, p = count n := by
  rcases free_form h with l|⟨w,r⟩
  · cases (a.symm.trans ((l _ _).trans b))
  · obtain ⟨n,f⟩ := free_iterator _ w ((r _ _).symm.trans a)
    exact ⟨n,funext fun g => funext fun x => (r _ _).trans (f g x)⟩

theorem closed_shape {p : Model C} (h : closed C p) :
    (∀ x, p id x = none) ∨ ∃ n, p = count n := by
  obtain ⟨t,rfl⟩ := h
  have k : Ground (J := Empty) (fun _ e u => eval dark nil t (e 0) (u 0)) :=
    ((Trace.closed t).app (Trace.letter 0)).app (Trace.endpoint 0)
  obtain ⟨w,i,_,p⟩ := k
  have z (w : Trace.Word Empty) (x) : emit (J := Empty) Empty.elim (fun _ => id) w x = x := by
    induction w with
    | empty | letter => rfl
    | seq _ _ u v => rw [emit,v,u]
    | gate j => exact Empty.elim j
  have f (x) : eval dark nil t id x = endAt i (Trace.front x (fun _ => none)) :=
    (p Empty.elim (fun _ => id) (Trace.front x (fun _ => none))).trans (z w _)
  rcases i with _|(_|j)
  · exact Or.inl f
  · exact Or.inr (iterator (closed_regular ⟨t,rfl⟩) (f _) (f _))
  · exact Or.inl f

theorem id_count (n : Nat) (x : Base) : count n id x = x := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem read_count (n : Nat) : count n Powers.up (some 0) = some n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Powers.up ih

end Matching.Adversary.Probe
