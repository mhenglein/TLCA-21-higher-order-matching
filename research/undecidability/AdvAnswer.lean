import AdvTokenSelect

/-! Before committing to a branch, check the common numerical class
of each supplied argument. A single sample suffices even for the child,
whose class is uniform over the enlarged set of rows. -/
namespace Matching.Adversary.Arena.Code

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}
variable {B : Board (Fin d)} {P : Palette (Fin d)} {a : Act}
  {s t : State d} {u : Replies d} {v : Port (Fin d)} {w : Children (Fin d)}

def sample (s : State d) := offer s (fun _ => count 1)
def watch (y : Model C) (f : Model A) : Model A := fun x => pass y (f x)

def stopRaw (B : Board (Fin d)) (m : Mode (Fin d)) (s : State d) : Model A :=
  watch (sample s) (fun x => use (arithmetic s s (fun _ => id)) x (finish B m))

def stepRaw (B : Board (Fin d)) (P : Palette (Fin d)) (a : Act)
    (m : Mode (Fin d)) (s t : State d) (u : Replies d) : Model A :=
  watch (sample s) (watch (sample t) (watch (u (B.ghost,B.ghost) (count 1))
    (fun x => use (arithmetic s t u) x (visit B P a m))))

def answer (f : Model A) : Model A := guardBox (d := 1) f

def done (B : Board (Fin d)) (m : Mode (Fin d)) (_g : Fin d) (s : State d) :=
  answer (stopRaw B m s)

def join (B : Board (Fin d)) (P : Palette (Fin d)) (m : Mode (Fin d)) (_g : Fin d)
    (a : Act) (s t : State d) (u : Replies d) := answer (stepRaw B P a m s t u)

theorem watch_ok {y} (h : ∃ i : Pos, y = count i.val) (f) : watch y f = f := by
  obtain ⟨i,rfl⟩ := h
  exact funext fun _ => pass_pos _ _

theorem sample_ok (p : Reads v s) : ∃ i : Pos, sample s = count i.val := by
  obtain ⟨i,h,_⟩ := p (fun _ => number one)
  exact ⟨i,h⟩

theorem child_ok (p : ∀ i, Acts (w i) (u i)) (i) :
    ∃ j : Pos, u i (count 1) = count j.val := by
  obtain ⟨j,h,_⟩ := p i (number one)
  exact ⟨j,h⟩

theorem answer_acts {f g} (h : Acts f g) : Acts f (answer g) := by
  intro i
  obtain ⟨j,k,l⟩ := h i
  have t : answer g (count i.val) = clean (g (count i.val)) :=
    offer_guard (d := 1) g (fun _ => i)
  rw [t,k,clean_count]
  exact ⟨j,rfl,l⟩

theorem stop_acts (p : Reads v s) (B : Board (Fin d)) (m : Mode (Fin d)) :
    Acts (stopAt B m v) (stopRaw B m s) := by
  unfold stopRaw
  erw [watch_ok (sample_ok p)]
  intro i
  have h := means_use p p (w := fun _ => id) (y := fun _ => id)
    (fun _ x => Means.id x) i (finish B m)
  rw [finish_eq] at h
  exact h

theorem step_acts {z} (p : Reads v s) (q : Reads z t) (h : ∀ i, Acts (w i) (u i))
    (B : Board (Fin d)) (P : Palette (Fin d)) (a) (m) :
    Acts (stepAt B P a m v z w) (stepRaw B P a m s t u) := by
  unfold stepRaw
  erw [watch_ok (sample_ok p),watch_ok (sample_ok q),watch_ok (child_ok h _)]
  intro i
  have k := means_use p q h i (visit B P a m)
  rw [visit_eq] at k
  exact k

end Matching.Adversary.Arena.Code
