import RepeatHeadTree

/-! One bound over all binders and all branches. A head is counted
if and only if it applies x : o → o inside the argument of an earlier
application of the same x. This includes local as well as free x. -/
namespace Matching.RepeatHead

open TraceCut (Trial)
open Matching.Callback (Matches)
open Visit (Minimum cost size)
open Profile (Mask full Keeps enable)
open Visibility (heads)

variable {Γ : Ctx} {A : Sig} {i : Nat} {ps : List (Trial Γ)}
  {t b : Tm Γ (.atom i)} {u : Patch Γ (.atom i)}

theorem one (p : Plan A clear 0 (count t) true t u)
    (run : ∀ m e, eval (codes m) e b = eval rigid e (u.edit m)) (r : Trial Γ) :
    ∃ L : List Nat, L.length < heads (nf (sub r.give t)) ∧
    ∀ m, Keeps m L → Conv (sub r.give t) (sub r.give (u.edit m)) := by
  obtain ⟨L,n,y⟩ := support_down r.give b
  have e (m) : showAt r.give b m = nf (sub r.give (u.edit m)) := by
    rw [showAt,run,nf,eval_sub]
    rfl
  rw [e,p.all] at n
  refine ⟨L,n,?_⟩
  intro m k
  have h := y m k
  rw [e,e,p.all] at h
  exact conv_iff.mpr h.symm

theorem many (p : Plan A clear 0 (count t) true t u)
    (run : ∀ m e, eval (codes m) e b = eval rigid e (u.edit m)) (ps : List (Trial Γ)) :
    ∃ L : List Nat, L.length + ps.length ≤ cost ps t ∧
      ∀ m, Keeps m L → Matches ps t (u.edit m) := by
  induction ps with
  | nil => exact ⟨[],Nat.zero_le _,by intro _ _ _ y; cases y⟩
  | cons r ps ih =>
    obtain ⟨L,n,z⟩ := ih
    obtain ⟨K,j,y⟩ := one p run r
    refine ⟨K ++ L,?_,?_⟩
    · simp only [cost,List.map_cons,List.sum_cons,List.length_append,List.length_cons] at n ⊢
      omega
    · intro m k v a
      rcases List.mem_cons.mp a with rfl | h
      · exact y m (fun _ e => k _ (List.mem_append_left _ e))
      · exact z m (fun _ e => k _ (List.mem_append_right _ e)) _ h

theorem replace (ps : List (Trial Γ)) (l : Long t) (g : Uses A t) :
    ∃ v, Long v ∧ Uses A v ∧ Matches ps t v ∧
      size v + count t + ps.length ≤ size t + cost ps t := by
  obtain ⟨u,b,p,z⟩ := auxiliary l g
  obtain ⟨L,h,r⟩ := many p z ps
  obtain ⟨w,y,f⟩ := p.save L
  have a : Profile.left L 0 ≤ L.length := List.length_filter_le _ _
  exact ⟨_,w,y,r _ (fun _ e => decide_eq_true e),by omega⟩

/-- A single budget pays for every repeated unary head of a
minimum answer, even under reentry or across different atoms. -/
theorem bound (h : Minimum A ps t) (l : Long t) (g : Uses A t) :
    count t + ps.length ≤ cost ps t := by
  obtain ⟨_,a,b,v,w⟩ := replace ps l g
  have := h _ a b v
  omega

end Matching.RepeatHead
