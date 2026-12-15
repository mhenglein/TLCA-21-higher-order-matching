import Branches

/-! An exact description of all pairs of possible ground outputs. -/
namespace Matching.Focus.Branches
open Examples

def output (b : Ty) (u : Tm [] (Ask b)) (r : Nat) :=
  eval rigid reflectVars u (fun k => k (fun _ => fun _ => .con r)) 0

theorem keep_tag (b : Ty) (u : Tm [] (Ask b)) (j k r : Nat)
    (h : j ≠ r) (z : output b u j = .con r) : output b u k = .con r := by
  let w : Watch := ⟨0,0,.con r⟩
  have p := term (w := w) rfl u reflectVars reflectVars (by intro _ i; cases i)
  rw [Rel] at p
  refine bit.mp (p (fun f => f (fun _ _ => .con j)) (fun f => f (fun _ _ => .con k)) ?_) z
  intro f g e
  exact e _ _ (by
    intro x y l
    exact bit.mpr (fun q => False.elim (h (Code.con.inj q))))

def readBoth (b : Ty) : Tm [] (Ask b) :=
  .lam (.app (.var .vz) (.lam (.app (.var .vz) (.con 3))))

theorem classify (b : Ty) (r s : Nat) : Solvable (task b r s) ↔ r = s ∨ (r = 1 ∧ s = 2) := by
  rw [← pass_iff 0 (task b r s),simplified]
  constructor
  · rintro ⟨σ,h⟩
    let u : Tm [] (Ask b) := σ .vz
    have z := Conv.same_nf h
    change Counting.binary 5 (output b u 1) (output b u 2) =
      Counting.binary 5 (.con r) (.con s) at z
    have l := (Code.app.inj (Code.app.inj z).2.1).2.2
    have q := (Code.app.inj z).2.2
    by_cases e : r = s
    · exact Or.inl e
    right
    constructor
    · by_cases f : 1 = r
      · exact f.symm
      · exact False.elim (e (Code.con.inj ((keep_tag b u 1 2 r f l).symm.trans q)))
    · by_cases f : 2 = s
      · exact f.symm
      · exact False.elim (e (Code.con.inj (l.symm.trans (keep_tag b u 2 1 s f q))))
  · rintro (rfl | ⟨rfl,rfl⟩)
    · exact ⟨push (.lam (.con r)) empty,conv_iff.mpr rfl⟩
    · exact ⟨push (readBoth b) empty,conv_iff.mpr rfl⟩

theorem answer (b : Ty) (r s : Nat) :
    check? (task b r s) = some (decide (r = s ∨ (r = 1 ∧ s = 2))) := by
  have accepts : Demand.accepts (problem (plain b) (target r s)) = true :=
    (Bool.or_eq_true _ _).mpr (Or.inr ((Demand.maximal _).mpr
      ⟨_,Demand.single_guard _ _ (flat _ b)⟩))
  have returns : ∃ v, check? (task b r s) = some v := by
    rw [check?]
    split
    · exact ⟨_,rfl⟩
    · rw [ready,Demand.check?,ite_eq_left accepts]; exact ⟨_,rfl⟩
  obtain ⟨v,h⟩ := returns
  rw [h]
  apply congrArg some
  have e := (checked h).trans (classify b r s)
  exact Bool.eq_iff_iff.mpr (e.trans decide_eq_true_eq.symm.to_iff)

theorem orders (n : Nat) :
    (Ask (Demand.Dispatch.level n)).order = n+5 ∧
    check? (task (Demand.Dispatch.level n) 1 2) = some true ∧
    check? (task (Demand.Dispatch.level n) 2 1) = some false := by
  rw [answer,answer]
  refine ⟨?_,rfl,rfl⟩
  simp only [Ty.order,Demand.Dispatch.order]
  omega

end Matching.Focus.Branches
