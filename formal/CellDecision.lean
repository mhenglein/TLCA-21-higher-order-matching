import Shell
import Residual

/-! Decide an arbitrary family of projection or nullary constant
    requirements exposed by the rigid part of the left term. -/
namespace Matching.Cellular
open Live

variable {Γ : Ctx} {P : Problem} {b : Bool} {n : Nat}

def widthLimit (P : Problem) := peak (P.unknowns.map cap)

theorem replaceAll (σ : Sub Γ []) (d : ∀ a ∈ Γ, cap a ≤ n) :
    ∃ τ : Sub Γ [], Better σ τ ∧ AllLong τ n := by
  induction Γ with
  | nil =>
    refine ⟨σ,?_,?_⟩ <;> intro a x <;> cases x
  | cons a Γ ih =>
    obtain ⟨τ,h,l⟩ := ih (fun j => σ (.vs j)) (fun b m => d b (List.mem_cons_of_mem _ m))
    obtain ⟨u,g,p,m⟩ := uniform (σ .vz) (d a List.mem_cons_self)
    refine ⟨push u τ,?_,?_⟩
    · intro b x
      cases x with
      | vs x => exact h x
      | vz =>
        intro i c e f _
        have y : @e = @nil := by funext _ x; cases x
        have z : @f = @nil := by funext _ x; cases x
        subst e; subst f
        exact m i c
    · intro b x
      cases x with
      | vs x => exact l x
      | vz => exact ⟨g,p⟩

theorem cover (p : shells P = true) (s : Solvable P) : ExistsWidth P (widthLimit P) := by
  obtain ⟨σ,h⟩ := s
  obtain ⟨τ,y,w⟩ := replaceAll σ (n := widthLimit P)
    (fun a m => le_peak (List.mem_map.mpr ⟨a,m,rfl⟩))
  obtain ⟨v,r,l,e⟩ := normal_exists P.lhs
  have g : Rigid P.unknowns.length σ τ :=
    fun x m => False.elim (Nat.not_le_of_lt x.lt m)
  have z : nf (sub σ v) = nf P.rhs := ((r.symm.subst σ).trans h).same_nf
  unfold shells at p
  rw [← e] at p
  exact ⟨τ,(r.subst τ).trans (conv_iff.mpr ((peel v y g).1 l _ p z)),w⟩

def solve (P : Problem) := Live.solve P (widthLimit P)

theorem solve_iff (p : shells P = true) : solve P = true ↔ Solvable P := by
  rw [solve,exact_width]
  exact ⟨fun ⟨σ,s,_⟩ => ⟨σ,s⟩,cover p⟩

theorem all_leaves (m : Nat) (v t : Code) (h : terminal t = true) :
    fits m v t true = true := by
  cases v <;> simp [fits,h]

theorem leaf_decision (p : terminal (nf P.rhs) = true) : solve P = true ↔ Solvable P :=
  solve_iff (all_leaves _ _ _ p)

theorem atomic_retract (i : Nat) (a : Ty) :
    solve (retractProblem (.atom i) a) = true ↔ Retract (.atom i) a :=
  (leaf_decision rfl).trans (retract_iff _ _).symm

def answer? (P : Problem) :=
  if shells P then some (solve P) else Focus.answer? P

theorem verdict (e : answer? P = some b) : b = true ↔ Solvable P := by
  rw [answer?] at e
  split at e
  · next p => cases e; exact solve_iff p
  · exact Focus.verdict e

theorem retains (e : Focus.answer? P = some b) : answer? P = some b := by
  rw [answer?]
  split
  · next p => exact congrArg some (Bool.eq_iff_iff.mpr
      ((solve_iff p).trans (Focus.verdict e).symm))
  · exact e

theorem total (p : shells P = true) :
    ∃ b, answer? P = some b ∧ (b = true ↔ Solvable P) :=
  ⟨solve P,by rw [answer?,ite_eq_left p],solve_iff p⟩

end Matching.Cellular
