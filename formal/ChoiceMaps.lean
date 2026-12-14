import ChoiceFocus

/-! Equivalent lists for arbitrary open tests. One rigid root is
enough for a strict decrease of the total number of heads. -/
namespace Matching.Choice

open Visibility (heads)
open Exposure (normal correct)

variable {A a : Ty} {i : Nat} {Γ : Ctx}

def Row.focus (r : Row A) := parts r.env (normal r.term) r.level

theorem read_normal (e : Frame A Γ) (t : Tm Γ a) (n : Nat) (x : Obj A) :
    observe e (normal t) n x = observe e t n x := by
  rw [observe,observe,← (correct t).1.semantic]

theorem one (r : Row A) :
    Ready r.focus ∧ (∀ x, cost x r.focus ≤ heads (r.read x)) ∧
    (∀ x y, Same x y r.focus ↔ r.read x = r.read y) := by
  have h := (both (normal r.term) r.env r.level).1 (correct r.term).2
  simp only [Solved,read_normal] at h
  exact h

def Ground (r : Row A) := ∃ i, r.a = .atom i

theorem step (e : Frame A Γ) (t : Tm Γ (.atom i)) (n : Nat) :
    Open (⟨e,t,n⟩ : Row A) ∨ ∀ x, cost x (parts e (normal t) n) < heads (observe e t n x) := by
  have l := (correct t).2
  generalize h : normal t = u at l ⊢
  cases l with
  | base k =>
    rcases (both u e n).2 k with ⟨_,r,g,_⟩ | ⟨_,_,c,p,z,_⟩
    · left
      refine ⟨⟨i,rfl,r⟩,?_⟩
      intro s
      rw [Row.read,← read_normal,h]
      exact congrFun (g s) n
    · right
      intro x
      rw [← read_normal,h,observe,p]
      exact z x

theorem dichotomy (r : Row A) (u : Ground r) :
    Open r ∨ ∀ x, cost x r.focus < heads (r.read x) := by
  cases r with | @mk Γ a e t n =>
    obtain ⟨j,h⟩ := u
    change a = .atom j at h
    subst a
    exact step e t n

def focus (l : List (Row A)) := l.flatMap Row.focus

theorem all_open (l : List (Row A)) : Ready (focus l) := by
  induction l with
  | nil => intro _ h; cases h
  | cons r rs ih => exact ready_append (one r).1 ih

theorem equivalent (l : List (Row A)) (x y : Obj A) : Same x y (focus l) ↔ Same x y l := by
  induction l with
  | nil => rfl
  | cons r rs ih =>
    change Same x y (r.focus ++ focus rs) ↔ _
    rw [same_append,(one r).2.2,ih]
    simp [Same]

theorem nonincrease (l : List (Row A)) (x : Obj A) : cost x (focus l) ≤ cost x l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    change cost x (r.focus ++ focus rs) ≤ _
    rw [cost_append]
    exact Nat.add_le_add ((one r).2.1 x) ih

theorem smaller {l : List (Row A)} {r : Row A} (h : r ∈ l) (u : Ground r)
    (v : ¬Open r) (x : Obj A) : cost x (focus l) < cost x l := by
  induction l with
  | nil => cases h
  | cons z l ih =>
    change cost x (z.focus ++ focus l) < _
    rw [cost_append,cost]
    rcases List.mem_cons.mp h with rfl | q
    · exact Nat.add_lt_add_of_lt_of_le ((dichotomy _ u).resolve_left v x) (nonincrease _ x)
    · exact Nat.add_lt_add_of_le_of_lt ((one z).2.1 x) (ih q)

theorem price (l : List (Row A)) (x : Obj A) : l.length ≤ cost x l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    rw [List.length_cons,cost,Nat.add_comm]
    exact Nat.add_le_add (positive _) ih

end Matching.Choice
