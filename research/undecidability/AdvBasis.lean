import AdvSyntaxWalk
import AdvControl

/-! Primitives must be closed row by row and preserve the numerical
relation after any renaming of slots, including identification with
the extra name used for escapes. -/
namespace Matching.Adversary.Arena.Code

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}

variable {B : Board (Fin d)} {a : Ty} {x : Row (Fin d) n → Model a}

def Allows (B : Board (Fin d)) (a : Ty) (x : Row (Fin d) n → Model a) :=
  (∀ r, closed a (x r)) ∧ ∀ {m} (ρ : Index n m) (I : Type),
    Probe.Good (Gate B) (I := I) a (fun z _ => x (pull ρ z.1))

def language (B : Board (Fin d)) : Language (Fin d) where
  atom := Allows B
  reindex := by
    intro n m a x h ρ
    refine ⟨fun w => h.1 _,?_⟩
    intro j τ I
    dsimp only
    simp only [pull_comp]
    exact h.2 (compIndex ρ τ) I

theorem pull_self (w : Row D n) : pull some w = w := by
  rcases w with ⟨m,u⟩
  unfold pull
  congr 1
  funext i
  cases i <;> rfl

theorem basis (B : Board (Fin d)) : Basis (n := n) (language B) (Gate B) := by
  constructor
  · exact fun h => h.1
  · intro a I v h
    have p := h.2 (m := n) some I
    simp only [pull_self] at p
    exact p

theorem term_pull {L : Language D} {v : Row D n → Model a} (p : Term L a v) (ρ : Index n m) :
    Term L a (fun r => v (pull ρ r)) :=
  data_rebase p ρ (fun i => i)

def raiseIndex (ρ : Index n m) : Index (n+2) (m+2) :=
  Fin.cases (some 0) (Fin.cases (some 1) (fun j => older (ρ j)))

theorem pull_more (ρ : Index n m) (r : Row D m) (i) :
    pull (raiseIndex ρ) (more r i) = more (pull ρ r) i := by
  unfold pull more
  congr 1
  funext j
  rcases j with _|j
  · rfl
  cases j using Fin.cases with
  | zero => rfl
  | succ j =>
    cases j using Fin.cases with
    | zero => rfl
    | succ j => exact bind_older r.slots i (ρ j)

theorem pure_box (d : Nat) : Pure (Box d) := by
  induction d with
  | zero => exact ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
  | succ _ h => exact ⟨⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩,h⟩

theorem allowed_token (B : Board (Fin d)) (j : Name n) :
    Allows B (Box d) (fun r => token r.mode (r.slots j)) := by
  refine ⟨fun _ => token_closed _ _,?_⟩
  intro m ρ I
  exact view_good (I := I) (token_view B (point ρ j))

end Matching.Adversary.Arena.Code
