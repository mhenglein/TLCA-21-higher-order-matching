import RepeatHeadTwinPath

/-! In a minimum answer, one budget bounds whole Twin blocks on
a path. At most one extra block is needed for all blind trials. -/
namespace Matching.RepeatHead

open TraceCut (Trial)
open Twin (Slots Test)
open Visit (cost Minimum)
open Visibility (heads)
open Matching.Callback (Matches)

/-- No condition on the incoming unary variable or on the other
parameters. Even the four signal variables are constrained only
by the operation they induce on an arbitrary head and tail. -/
def Signal (z : Slots Γ) (blind : Bool) (r : Trial Γ) :=
  (∃ s, Active s z (load r.give)) ∨ (blind = true ∧ Blind z (load r.give))

variable {Γ : Ctx} {z : Slots Γ} {K : Sig} {i n : Nat} {blind : Bool}
  {t : Tm Γ (.atom i)} {b : Test → Tm Γ (.atom i)} {ps : List (Trial Γ)}

theorem exceptions (p : Proof K true z 0 n t b)
    (h : ∀ r ∈ ps, Signal z blind r) :
    ∃ L : List Nat, L.length + ps.length ≤ cost ps t ∧
    ∀ j, j ∉ L → (blind = true → j ≠ 0) → ∀ v,
      (∀ s, Sees z s (except j) (b s) v) → (j ≠ 0 → Dark z t v) → Matches ps t v := by
  induction ps with
  | nil => exact ⟨[],Nat.zero_le _,by intro _ _ _ _ _ _ _ r; cases r⟩
  | cons r ps ih =>
    obtain ⟨L,c,k⟩ := ih (fun s y => h _ (List.mem_cons_of_mem _ y))
    rcases h r List.mem_cons_self with ⟨s,a⟩|⟨q,u⟩
    · obtain ⟨N,d,y⟩ := active_set r a p
      refine ⟨N ++ L,?_,?_⟩
      · simp only [cost,List.map_cons,List.sum_cons,List.length_append,List.length_cons] at c ⊢
        omega
      · intro j m g v w l r' z
        rcases List.mem_cons.mp z with e|e
        · subst r'
          exact y _ (fun a => m (List.mem_append_left _ a)) v (w s)
        · exact k _ (fun a => m (List.mem_append_right _ a)) g v w l _ e
    · refine ⟨L,?_,?_⟩
      · have d := Choice.positive (nf (sub r.give t))
        simp only [cost,List.map_cons,List.sum_cons,List.length_cons] at c ⊢
        omega
      · intro j m g v w l r' z
        rcases List.mem_cons.mp z with e|e
        · subst r'
          apply conv_iff.mpr
          rw [nf,nf,eval_sub,eval_sub]
          exact congrFun (l (g q) _ u) _
        · exact k j m g v w l _ e

theorem shorten (l : Long t) (g : Uses K t)
    (h : ∀ r ∈ ps, Signal z blind r) (w : Path z t n)
    (large : cost ps t + blind.toNat < n + ps.length) :
    ∃ v, Less K true t v ∧ Matches ps t v := by
  obtain ⟨_,q⟩ := w.works (q := true) l g 0
  obtain ⟨L,c,r⟩ := exceptions q h
  have a : ¬ List.range n ⊆ List.range blind.toNat ++ L := by
    intro s
    have b := List.Nodup.length_le_of_subset List.nodup_range s
    rw [List.length_range,List.length_append,List.length_range] at b
    omega
  have ex : ∃ j ∈ List.range n, j ∉ List.range blind.toNat ++ L := by
    apply Classical.byContradiction
    exact fun p => a (fun j m => Classical.byContradiction fun k => p ⟨j,m,k⟩)
  obtain ⟨j,m,miss⟩ := ex
  have v : blind = true → j ≠ 0 := by
    intro s k
    apply miss
    exact List.mem_append_left _ (List.mem_range.mpr (by rw [s,k]; decide))
  obtain ⟨u,d,y,z⟩ := q.edit j (Nat.zero_le _) (by have := List.mem_range.mp m; omega)
  exact ⟨_,d,r _ (fun e => miss (List.mem_append_right _ e)) v u y z⟩

theorem blocks (p : Minimum K ps t) (l : Long t) (g : Uses K t)
    (h : ∀ r ∈ ps, Signal z blind r) (w : Path z t n) :
    n + ps.length ≤ cost ps t + blind.toNat := by
  apply Nat.le_of_not_gt
  intro high
  obtain ⟨_,d,q⟩ := shorten l g h w high
  exact Nat.not_lt_of_le (p _ d.form d.valid q) d.smaller

end Matching.RepeatHead
