import CompleteHeadPoint

namespace Matching.CompleteHead
open Visibility

variable {P : Problem} {ps : Plans P.unknowns} {σ : Candidate P}

/-- The environments may vary simultaneously at all calls to an unknown. -/
def Guarded (P : Problem) (ps : Plans P.unknowns) :=
  ∀ e : Envs P.unknowns, (∀ {a} (i : Var P.unknowns a), Permits a (ps i) (fun j => e j i)) →
    Reads P.result (Interpreted P.lhs e)

theorem control (g : Guarded P ps) (l : Normal P.alphabet σ) (s : Solves P σ) :
    ∃ j ≤ heads (nf P.rhs), Solves P (vary (some j) ps σ 0) := by
  let e : Envs P.unknowns := fun j {_} i => eval rigid reflectVars (vary j ps σ 0 i)
  obtain ⟨bad,d,w⟩ := g e (fun i => permitted l ps 0 i) 0
  have eq (j : Mode) :
      (bridge P.result).down (Interpreted P.lhs e j) 0 = nf (sub (vary j ps σ 0) P.lhs) := by
    rw [nf,eval_sub]
    rfl
  have hit := Conv.same_nf s
  dsimp only at d w
  rw [eq,unvaried,hit] at d
  obtain ⟨j,le,fresh⟩ := missing bad d
  have same := w j fresh
  rw [eq,eq,unvaried,hit] at same
  exact ⟨j,le,conv_iff.mpr same⟩

/-- At arbitrary order, all marked parameter occurrences in the whole
substitution together fit in the head count of the normal target. -/
theorem occurrences (ok : GoodPlans P.alphabet ps) (g : Guarded P ps) (s : Solvable P) :
    ∃ σ, Solves P σ ∧ Normal P.alphabet σ ∧ hits ps σ ≤ heads (nf P.rhs) := by
  obtain ⟨σ,h⟩ := minimize ps s
  obtain ⟨j,le,hit⟩ := control g h.1.2 h.1.1
  exact ⟨σ,h.1.1,h.1.2,Nat.le_trans (essential ok h j hit) le⟩

end Matching.CompleteHead
