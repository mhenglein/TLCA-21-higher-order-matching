import AdvProbeTest

/-! The raw operation sees only genuine positive numerals when its
result can affect an observation through this interface. -/
namespace Matching.Adversary.Probe

open Trim
open Powers (Model dark Counts nil offset Tape count power)
open Trace (Base)
open Arena (Data Language Row)
variable {R I J D : Type} {G : Gates R} {a b : Ty} {n d : Nat} {Γ Δ : Ctx}

theorem marks_good (x : Fin d → Family R I C) (h : ∀ i, Safe G C (x i))
    (u : Family R I C)
    (body : (∀ i, ∃ f, Circuit G f ∧ Delivers (x i) f) → Good G C u) :
    Good G C (fun z t => marks (fun i => x i z t) (u z t)) := by
  induction d with
  | zero => exact body fun i => i.elim0
  | succ k ih =>
    apply test_good (h 0) (u := fun z t => marks (d := k) (fun i => x i.succ z t) (u z t))
    intro f a b
    apply ih (fun i => x i.succ) (fun _ => h _)
    intro q
    apply body
    intro i
    cases i using Fin.cases with
    | zero => exact ⟨f,a,b⟩
    | succ j => exact q j

theorem collect_inputs (x : Fin d → Family R I C)
    (h : ∀ i, ∃ f, Circuit G f ∧ Delivers (x i) f) :
    ∃ v : Fin d → Formula R I, (∀ i, Circuit G (v i)) ∧
      ∀ z t, ∃ y : Fin d → Pos, (fun i => x i z t) = counts y ∧
        grades y = (fun i => v i z.1 (grades z.2)) := by
  refine ⟨fun i => Classical.choose (h i),fun i => (Classical.choose_spec (h i)).1,?_⟩
  intro z t
  have a i := (Classical.choose_spec (h i)).2 z t
  exact ⟨fun i => Classical.choose (a i),funext fun i => (Classical.choose_spec (a i)).1,
    funext fun i => (Classical.choose_spec (a i)).2⟩

theorem view_good {v : R → Model (Box d)} (p : View G v) :
    Good G (I := I) (Box d) (fun z _ => guardBox (v z.1)) := by
  apply good_box
  intro _ x h
  simp only [guardBox,offer_curry]
  apply marks_good x h
  intro q
  obtain ⟨w,k,a⟩ := collect_inputs x q
  let u : Family R I C := fun z t => clean (offer (v z.1) (fun i => x i z t))
  change Good G C u
  rcases p with l|l|⟨f,b,l⟩
  · have t : u = fun _ _ => poison := by
      funext z t
      obtain ⟨y,e,_⟩ := a z t
      unfold u
      rw [e]
      exact clean_fail (l z.1 y)
    rw [t]
    exact bottom C
  · have t : u = fun _ _ => count 0 := by
      funext z t
      obtain ⟨y,e,_⟩ := a z t
      unfold u
      rw [e,← ValueAt,l,clean_count]
    rw [t]
    exact unit_good
  · refine (iterates (v := u) ?_ (b.plug w k)).good
    intro z t
    obtain ⟨y,e,s⟩ := a z t
    obtain ⟨i,r,c⟩ := l z.1 y
    refine ⟨i,?_,c.trans (congrArg (f z.1) s)⟩
    unfold u
    rw [e,← ValueAt,r,clean_count]

end Matching.Adversary.Probe
