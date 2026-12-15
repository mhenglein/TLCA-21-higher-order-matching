import ChoiceParts

/-! All residual equations hold for exactly the same changes of
the value, even if one change affects many calls at once. -/
namespace Matching.Choice

open Visibility (heads)

variable {A a b : Ty} {i n : Nat} {Γ : Ctx} {e : Frame A Γ} {t : Tm Γ a}

theorem positive (c : Code) : 1 ≤ heads c := by
  induction c <;> simp only [heads] <;> omega

theorem solve_atom {w : Tm Γ (.atom i)} (h : Direct e w n ∨ Fixed e w n) :
    Solved e w n := by
  rcases h with ⟨_,r,g,p⟩ | ⟨_,v,c,s,q,z⟩
  · unfold Solved
    rw [p]
    refine ⟨?_,fun x => ?_,fun x y => ?_⟩
    · intro u k
      rw [List.mem_singleton.mp k]
      exact ⟨⟨i,rfl,r⟩,fun l => congrFun (g l) n⟩
    · simp only [cost,Nat.add_zero]
      exact Nat.le_refl _
    · simp [Same,Row.read]
  · have eq (x : Obj A) : observe e w n x = c x n := by rw [observe,s]; rfl
    exact ⟨v,fun x => by rw [eq]; exact Nat.le_of_succ_le (q x),
      fun x y => by rw [eq,eq]; exact z x y⟩

theorem variable_case (e : Frame A Γ) (j : Var Γ a) (n : Nat) :
    Direct e (.var j) n ∨ Fixed e (.var j) n := by
  cases w : e j with
  | ask =>
    have h : calls e (.var j) = true := by rw [calls,w]; rfl
    left
    refine ⟨h,rfl,?_,by rw [parts,ite_eq_left h]⟩
    intro s
    simp only [eval,data,w,val]
  | name s =>
    have h : calls e (.var j) = false := by rw [calls,w]; rfl
    right
    have l : parts e (.var j) n = [] := by rw [parts,h]; rfl
    refine ⟨h,(by rw [l]; intro _ i; cases i),⟨fun _ => s,?_,?_,?_⟩⟩
    · intro x; simp only [eval,data,w,val]
    · intro x; rw [l,cost]; exact positive _
    · simp [l,Same]

theorem both (t : Tm Γ a) (e : Frame A Γ) (n : Nat) :
    (Long t → Solved e t n) ∧ (Head t → Direct e t n ∨ Fixed e t n) := by
  induction t generalizing n with
  | var j =>
    exact ⟨fun l => by cases l; exact solve_atom (variable_case e j n),
      fun _ => variable_case e j n⟩
  | @con _ a j =>
    have h : Fixed e (.con j : Tm _ a) n :=
      ⟨rfl,(by rw [parts]; intro _ k; cases k),⟨fun _ _ => .con j,fun _ => rfl,
       fun _ => Nat.le_refl _,by simp [parts,Same]⟩⟩
    exact ⟨fun l => by cases l; exact solve_atom (.inr h),fun _ => .inr h⟩
  | lam t ih =>
    refine ⟨?_,by intro h; cases h⟩
    intro l
    cases l with
    | lam g =>
      obtain ⟨r,c,q⟩ := (ih (extendBy e n) (n+1)).1 g
      simp only [Solved,parts,observe_lam,heads,Code.lam.injEq]
      exact ⟨r,c,q⟩
  | app f u l r =>
    have h : Head (.app f u) → Direct e (.app f u) n ∨ Fixed e (.app f u) n := by
      intro g
      cases g with
      | app i j =>
        exact ((l e n).2 i).imp direct_app (fun v => fixed_app v ((r e n).1 j))
    exact ⟨fun k => by cases k with | base g => exact solve_atom (h g),h⟩

end Matching.Choice
