import AdvTraceWorld

/-! Open a term on a fresh endpoint and, at type C, a fresh
letter. At both types the endpoint is either passed or discarded,
uniformly across all assignments of the switches. -/
namespace Matching.Adversary.Trace

open Trim
variable {J : Type}

def Silent (f : Family J U) := ∀ s e t x y, f s e t x = f s e t y

def Moves (f : Family J U) := ∃ w, Fine w ∧ ∀ s e t, f s e t = emit s e w

def front (x : Base) (t : Tape) : Tape
  | 0 => x
  | j+1 => t j

theorem unary {f : Family J U} (p : Good U f) : Silent f ∨ Moves f := by
  have h : Ground (fun s e t => f s e (t ∘ Nat.succ) (t 0)) := p id Nat.succ _ (endpoint 0)
  obtain ⟨w,i,k,a⟩ := h
  rcases i with _|(_|j)
  · exact Or.inl (fun s e t x y =>
      (a s e (front x t)).trans (a s e (front y t)).symm)
  · exact Or.inr ⟨w,k,fun s e t => funext (fun x => a s e (front x t))⟩
  · exact Or.inl (fun s e t x y =>
      (a s e (front x t)).trans (a s e (front y t)).symm)

def Erases (p : Family J C) := ∀ s e t x y, p s e t id x = p s e t id y

def Uses (p : Family J C) := ∃ w, Fine w ∧ ∀ s e t g, p s e t g = use w s e g

theorem church {p : Family J C} (k : Good C p) : Erases p ∨ Uses p := by
  have h : Ground (fun s e t => p s (e ∘ Nat.succ) (t ∘ Nat.succ) (e 0) (t 0)) :=
    k Nat.succ Nat.succ _ (letter 0) id id _ (endpoint 0)
  obtain ⟨w,i,r,a⟩ := h
  rcases i with _|(_|j)
  · exact Or.inl (fun s e t x y =>
      (a s (insert id e) (front x t)).trans (a s (insert id e) (front y t)).symm)
  · exact Or.inr ⟨w,r,fun s e t g => funext (fun x => a s (insert g e) (front x t))⟩
  · exact Or.inl (fun s e t x y =>
      (a s (insert id e) (front x t)).trans (a s (insert id e) (front y t)).symm)

end Matching.Adversary.Trace
