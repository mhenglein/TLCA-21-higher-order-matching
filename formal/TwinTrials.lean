import TwinTyped

namespace Matching.Twin

open Examples
open Counting (D)

def base : Assignment Marks External :=
  extend (a := A) (D := Marks) goal (extend (a := D) (D := Marks) pushL dark)
def readTrial (s : Test) : Assignment Marks Params := fun i => eval muted base (s.give i)

theorem concrete (s : Test) : Given s top (readTrial s) := by
  cases s <;> exact ⟨fun _ => rfl,fun _ => rfl,rfl,rfl⟩

theorem trial_forces {s : Test} {ts : Script} (p : Conv (sub s.give (filled ts)) main) :
    chain s ts pushL goal = pushL goal := by
  have h := p.semantic muted base
  rw [eval_sub] at h
  exact (interpret ts (concrete s)).symm.trans h

theorem tested {ts : Script} (p : Works (filled ts)) : ∀ t ∈ ts, Exact t :=
  all_exact (fun s => trial_forces (p.1 s))

theorem exclude {ts : Script} (p : Works (filled ts)) :
    ∀ t ∈ ts, ¬ Choice.ThroughGates t :=
  fun _ v => necessary (tested p _ v)

end Matching.Twin
