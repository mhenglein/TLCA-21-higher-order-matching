import RepeatHeadTuple

/-! A direct bound on a whole substitution. No test extraction is
needed. This also covers multiple unknowns and arrow results. -/
namespace Matching.RepeatHead

open Profile (Mask full enable left)
open Visit (size)
open Visibility (heads)

variable {P : Problem} {σ : Candidate P} {τ : Mask → Candidate P}

theorem pay (p : Bundle P.alphabet σ 0 τ) (h : Solves P σ) :
    ∃ L, L.length < heads (nf P.rhs) ∧ Solves P (τ (enable L)) := by
  obtain ⟨b,r⟩ := eval_fixed P.lhs (values τ) p.ready
  have e (m) : showAt (Δ := []) empty b m = nf (sub (τ m) P.lhs) := by
    have z : @load [] [] empty = @reflectVars [] := by funext _ j; cases j
    rw [showAt,nf,eval_sub,r,z]
    rfl
  have w : showAt (Δ := []) empty b full = nf P.rhs := by
    rw [e]
    have q : sub (τ full) P.lhs = sub σ P.lhs :=
      congrArg (fun f : Sub P.unknowns [] => sub f P.lhs) p.full_set
    rw [q]
    exact Conv.same_nf h
  obtain ⟨L,k,y⟩ := support_down (Δ := []) empty b
  rw [w] at k
  exact ⟨L,k,conv_iff.mpr ((e (enable L)).symm.trans
    ((y _ (fun _ z => decide_eq_true z)).trans w))⟩

def Accepted (P : Problem) (σ : Candidate P) :=
  Solves P σ ∧ Clean P.alphabet σ

def Smallest (P : Problem) (σ : Candidate P) :=
  Accepted P σ ∧ ∀ ρ, Accepted P ρ → total size σ ≤ total size ρ

theorem whole (p : Smallest P σ) : total count σ < heads (nf P.rhs) := by
  obtain ⟨τ,b⟩ := build σ p.1.2 0
  obtain ⟨L,k,h⟩ := pay b p.1.1
  have r : total size σ ≤ total size (τ (enable L)) := p.2 _ ⟨h,b.clean _⟩
  have u := b.bound L
  have a : left L 0 ≤ L.length := List.length_filter_le _ _
  omega

theorem exists_smallest (h : Solvable P) : ∃ σ, Smallest P σ := by
  obtain ⟨n,s⟩ := eventually P |>.mp h
  obtain ⟨σ,a,g⟩ := search_iff.mp s
  have p : Accepted P σ := ⟨a,fun x => ⟨(g x).1,(g x).2.1⟩⟩
  obtain ⟨v,u,y⟩ := CompleteHead.least (fun v => total size v) (ok := Accepted P) ⟨σ,p⟩
  exact ⟨v,u,y⟩

/-- Existence at arbitrary order. This bounds only repeat uses,
with no bound here on first uses or the total live width. -/
theorem exists_bounded_repeats (p : Solvable P) :
    ∃ σ, Accepted P σ ∧ total count σ < heads (nf P.rhs) := by
  obtain ⟨σ,q⟩ := exists_smallest p
  exact ⟨σ,q.1,whole q⟩

end Matching.RepeatHead
