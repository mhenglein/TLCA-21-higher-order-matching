import AdvOriginScope

/-! Removing all the old marks from a left input produces a closed
    term, while preserving the effect of one new mark supplied later. -/
namespace Matching.Adversary.Origin

open Trim Arena
open Powers (Model Counts dark black nil)
variable {a b T D : Ty} {Γ Δ : Ctx} {n m j : Nat} {p : Model D → Bool}
variable {φ : Tag → Tag}

def blank : Assignment Counts Γ := fun {_} _ => black _

theorem erase_supply (u : Arena.Pure D) (h : φ none = none)
    (r : ∀ k ≤ n, φ (some k) = none) (i : Var (scope D false n) a) :
    Map φ a (supply p false n i) (blank i) := by
  induction n generalizing a with
  | zero => exact nomatch i
  | succ n ih =>
    change Var (Key D :: scope D false n) a at i
    cases i with
    | vz =>
      have z := mark_map u h p (some (n+1))
      rw [r _ (Nat.le_refl _),mark_none] at z
      exact z
    | vs i => exact ih (fun k v => r k (Nat.le_succ_of_le v)) i

theorem Has.close {x : Model a} (k : Has p false n a x) (u : Arena.Pure D)
    (h : φ none = none) (r : ∀ j ≤ n, φ (some j) = none) :
    ∃ t : Tm [] a, Map φ a x (eval dark nil t) := by
  obtain ⟨t,rfl⟩ := k
  refine ⟨sub (fun _ => .con 0) t,?_⟩
  rw [eval_sub]
  exact map_term h t _ blank (fun i => erase_supply u h r i)

/-- Rename just the next mark, leaving the entire old scope intact. -/
def changeLast (n : Nat) (k : Tag) (t : Tag) := if t = some (n+1) then k else t

theorem change_old (z : Tag) (l : j ≤ n) : changeLast n z (some j) = some j := by
  simp [changeLast,show j ≠ n+1 by omega]

def isolate (n : Nat) (t : Tag) := if t = some (n+1) then t else none

theorem isolate_old (l : j ≤ n) : isolate n (some j) = none := by
  simp [isolate,show j ≠ n+1 by omega]

theorem keep (q : Tm [] (Reader T D)) (u : Arena.Pure D) {x : Model T} {b : Bool}
    (hx : Has p b n T x) (z : Tag) :
    changeLast n z (eval dark nil q x (mark p (some (n+1)))) = eval dark nil q x (mark p z) := by
  have h : changeLast n z none = none := rfl
  have a := map_closed h q x x (hx.map u h (fun _ => change_old _))
    _ _ (mark_map u h p (some (n+1)))
  change changeLast n z (eval dark nil q x (mark p (some (n+1)))) =
    eval dark nil q x (mark p (changeLast n z (some (n+1)))) at a
  rw [show changeLast n z (some (n+1)) = z by simp [changeLast]] at a
  exact a

def Wins (q : Tm [] (Reader T D)) (p : Model D → Bool) :=
  ∃ t : Tm [] T, eval dark nil q (eval dark nil t) (mark p (some 0)) = some 0

theorem fresh_wins (q : Tm [] (Reader T D)) (u : Arena.Pure D) {x : Model T}
    (hx : Has p false n T x)
    (e : eval dark nil q x (mark p (some (n+1))) = some (n+1)) : Wins q p := by
  let ψ := fun i => changeLast n (some 0) (isolate n i)
  have h : ψ none = none := rfl
  have r : ∀ j ≤ n, ψ (some j) = none := by
    intro j l
    unfold ψ
    rw [isolate_old l]
    exact h
  obtain ⟨t,s⟩ := hx.close u h r
  have z := map_closed h q _ _ s _ _ (mark_map u h p (some (n+1)))
  change ψ (eval dark nil q x (mark p (some (n+1)))) =
    eval dark nil q (eval dark nil t) (mark p (ψ (some (n+1)))) at z
  rw [e,show ψ (some (n+1)) = some 0 by simp [ψ,changeLast,isolate]] at z
  exact ⟨t,z.symm⟩

end Matching.Adversary.Origin
