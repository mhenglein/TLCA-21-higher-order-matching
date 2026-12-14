import AdvProbeBox

/-! The test uses three copies of the identity probe. A single
surrounding successor must already saturate the capped answer. -/
namespace Matching.Adversary.Probe

open Trim
open Powers (Model dark Counts nil offset Tape count power)
open Trace (Base)
open Arena (Data Language Row)
variable {R I J D : Type} {G : Gates R} {a b : Ty} {n d : Nat} {Γ Δ : Ctx}

def clean (u : Model C) : Model C := fun f x => u id (u f x)
def pass (p u : Model C) : Model C := fun f x => p id (p (fun _ => u f x) x)
def test (p u : Model C) : Model C := fun f x => power (p id) 3 (p (fun _ => u f x) x)

def poison : Model C := fun _ _ => none

theorem clean_fail {u : Model C} (h : ∀ x, u id x = none) : clean u = poison :=
  funext fun _ => funext fun _ => h _

theorem clean_count (n) : clean (count n) = count n :=
  funext fun _ => funext fun _ => id_count n _

theorem pass_fail {p : Model C} (h : ∀ x, p id x = none) (u) : pass p u = poison :=
  funext fun _ => funext fun _ => h _

theorem pass_zero (u) : pass (count 0) u = count 0 := rfl

theorem pass_pos (i : Pos) (u) : pass (count i.val) u = u := by
  rcases i with ⟨_|n,h⟩
  · cases h
  · exact funext fun _ => funext fun _ => id_count (n+1) _

theorem test_zero (u) : test (count 0) u = count 0 := rfl

theorem test_pos (i : Pos) (u) : test (count i.val) u = u := by
  have a : count i.val id = id := funext (id_count _)
  unfold test
  rw [a]
  rcases i with ⟨_|n,h⟩
  · cases h
  · rfl

theorem test_good {p u : Family R I C} (h : Safe G C p)
    (body : ∀ f, Circuit G f → Delivers p f → Good G C u) :
    Good G C (fun z t => test (p z t) (u z t)) := by
  rcases inspect h with ⟨v,a,b⟩|⟨c,k,e⟩|l|⟨f,r,q⟩
  · intro ρ _ _ _ τ _ _ _
    apply (a.rename (τ ∘ ρ)).like
    intro z t
    exact b z (t ∘ τ ∘ ρ) _
  · intro ρ y _ _ τ x _ _
    apply Ground.like (u := fun _ _ => none) (bottom o)
    intro z t
    let s := t ∘ τ ∘ ρ
    apply (cap_iterate _ _ (e z s) 3 (p z s (fun _ => u z s (y z (t ∘ τ)) (x z t))
      (x z t))).trans
    erw [cap_offset]
    change _ = 3
    have a := k z
    omega
  · simp only [l,test_zero]
    exact unit_good
  · have a : (fun z t => test (p z t) (u z t)) = u := by
      funext z t
      obtain ⟨i,b,_⟩ := q z t
      rw [b,test_pos]
    rw [a]
    exact body f r q

def marks : {d : Nat} → VectorC d → Model C → Model C
  | 0, _, u => u
  | _+1, x, u => test (x 0) (marks (fun i => x i.succ) u)

def guardBox (h : Model (Box d)) : Model (Box d) :=
  curry d (fun x => marks x (clean (offer h x)))

theorem marks_pos (x : Fin d → Pos) (u) : marks (counts x) u = u := by
  induction d with
  | zero => rfl
  | succ k ih =>
    apply (test_pos (x 0) (marks (counts fun i => x i.succ) u)).trans
    exact ih _

theorem offer_guard (h : Model (Box d)) (x : Fin d → Pos) :
    offer (guardBox h) (counts x) = clean (offer h (counts x)) := by
  rw [guardBox,offer_curry,marks_pos]

end Matching.Adversary.Probe
