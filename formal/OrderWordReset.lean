import OrderWordDouble

/-! If two different letters share a block, whichever is the
first reset prevents the required two uses of the other letter. -/
namespace Matching.OrderWord

variable {I : Type} [DecidableEq I]

theorem before_reset {a b : I} (e : a ≠ b) (t : List I) {w : List I} (r : b ∈ w) :
    Nat.le (eval numbers nilEnv (run (pair a b) (w ++ t) leaf)) (w.count a) := by
  induction w with
  | nil => cases r
  | cons i w ih =>
    rw [List.cons_append,run,eval,List.count_cons]
    by_cases m : i = b
    · subst i
      rw [pair,ite_eq_right (Ne.symm e),ite_eq_left rfl]
      exact Nat.zero_le _
    have g := ih ((List.mem_cons.mp r).resolve_left (Ne.symm m))
    by_cases h : i = a
    · subst i
      simp only [pair,ite_true,BEq.rfl]
      exact Nat.succ_le_succ g
    · simp only [pair,h,m,beq_iff_eq,ite_false,Nat.add_zero]
      exact g

theorem missed {l : List I} {B : I → List I} {i a b : I} (m : i ∈ l)
    (e : a ≠ b) (f : a ∈ B i) (r : b ∈ B i) (c : (l.flatMap B).count a = 1) :
    ¬ Conv (run (pair a b) ((twice l).flatMap B) leaf) deep := by
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp m
  have q := List.count_pos_iff.mpr f
  simp only [List.flatMap_append,List.flatMap_cons,List.count_append] at c
  intro g
  have z : @Eq Nat (eval numbers nilEnv
      (run (pair a b) ((twice (u ++ i :: v)).flatMap B) leaf)) 2 :=
    g.semantic numbers nilEnv
  have w := before_reset e (B i ++ (twice v).flatMap B)
    (w := (twice u).flatMap B ++ B i) (List.mem_append_right _ r)
  have k : twice (u ++ i :: v) = twice u ++ (i :: i :: twice v) := by
    rw [twice,List.flatMap_append]; rfl
  rw [k,List.flatMap_append,List.flatMap_cons,List.flatMap_cons,← List.append_assoc] at z
  rw [z,List.count_append,repeat_count] at w
  change 2 ≤ 2 * (u.flatMap B).count a + (B i).count a at w
  omega

theorem separate {l : List I} {B : I → List I} (n : l.Nodup) (all : ∀ i, i ∈ l)
    (p : PassDeep (twice l) ((twice l).flatMap B)) (i : I) : (B i).length ≤ 1 := by
  have c (j : I) := once_in_blocks p n (all j)
  cases h : B i with
  | nil => exact Nat.zero_le _
  | cons a t =>
    cases t with
    | nil => exact Nat.le_refl _
    | cons b v =>
      have e : a ≠ b := by
        intro eq
        subst b
        have z := c a
        obtain ⟨u,w,r⟩ := List.mem_iff_append.mp (all i)
        rw [r] at z
        simp only [List.flatMap_append,List.flatMap_cons,List.count_append,h,
          List.count_cons,BEq.rfl,ite_true] at z
        omega
      have f : a ∈ B i := h.symm ▸ List.mem_cons_self
      have g : b ∈ B i := h.symm ▸ List.mem_cons_of_mem _ List.mem_cons_self
      rcases first a b n (all a) (all b) with k | k
      · exact (missed (all i) e f g (c a) (p _ (legal _ _) k)).elim
      · exact (missed (all i) (Ne.symm e) g f (c b) (p _ (legal _ _) k)).elim

end Matching.OrderWord
