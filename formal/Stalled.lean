import Delayed

/-! An arbitrarily long interval of calls at one atom with constant
    cut output can require arbitrarily many live functions. -/
namespace Matching.Frontier.Delayed
open Examples Counting Recall StretchWidth Visibility Live TargetAlphabet

variable {K : Sig} {j n k : Nat}

def Blank (j : Nat) (C : Scope K (stack j) A) :=
  ∀ t, (∀ z e, Sent j z e → Counting.read e t = .con (marker K)) →
    C.see t = binary 5 (.con (marker K)) (.con (marker K))

theorem start (n : Nat) (σ : Sub [Y] []) :
    Blank 0 (focus (problem n) σ (.vz : Var [Y] Y)).under := by
  intro t h
  let τ : Sub [Y] [] := put σ (.vz : Var [Y] Y) (.lam t)
  change nf (sub τ lhs) = _
  rw [observed]
  exact pair_eq (binary 5) (h _ _ (initial _)) (h _ _ (initial _))

theorem next {C : Scope K (stack j) A} (h : Blank j C) :
    C.cut = (C.right (.var (mainVar j))).cut ∧
    Blank (j+1) (C.right (.var (mainVar j))).under := by
  have after : Blank (j+1) (C.right (.var (mainVar j))).under := by
    intro t y
    apply h (.app (.var (mainVar j)) (.lam t))
    intro z e w
    simp only [Counting.read,eval,w.1]
    exact y _ _ (more w)
  exact ⟨(h _ (fun _ _ _ => rfl : ∀ z e, Sent j z e →
    Counting.read e (stop K _ A) = .con (marker K))).trans
      (after (stop K _ A) (fun _ _ _ => rfl)).symm,after⟩

theorem lower (n j k : Nat) (t : Tm (stack j) A) (l : Long t)
    (o : ∀ b, Counting.read (input b j) t = task b n j)
    (C : Scope K (stack j) A) (d : Blank j C)
    (r : Roles (stack j)) (ordinary : r (mainVar j) = false)
    (m : Mark) (e : m.getD (stack j).length = 1)
    (p : Frontier.check k C r false m t = true) : j + n ≤ k := by
  induction n generalizing j m with
  | zero =>
    have v : recent m t ≤ k := by
      cases t <;> simp only [Frontier.check,decide_eq_true_eq,Bool.and_eq_true] at p
      · exact p
      · rename_i i
        have a : active (.con i : Tm (stack j) A) = [] :=
          List.eq_nil_iff_forall_not_mem.mpr (fun _ h => List.not_mem_nil (mem.mp h))
        simp [recent,a]
      · exact p.1
    have x := all_free t o
    have z := at_most_one t e
    have w := parts m t
    omega
  | succ n ih =>
    obtain ⟨u,hu,eq⟩ := must_call n j t l o
    rw [eq] at p o
    have v := next d
    have q : follow C r m (.var (mainVar j)) = some 1 := by
      rw [follow,ite_eq_right,ite_eq_left v.1,e]
      simp [Visibility.fixed,ordinary,show R.result = A.result from rfl]
    simp only [Frontier.check,Bool.and_eq_true,q,Visibility.fixed,ordinary] at p
    have w := ih (j+1) u hu (advance n j u o) _ v.2 (Visibility.more r false)
      ordinary (some 1) rfl p.2.2.2
    omega

theorem minimum (h : AtMost (problem n) k) : n ≤ k := by
  obtain ⟨σ,s,b⟩ := h
  have l : Long (σ (.vz : Var [Y] Y)) := (b _).1
  have v := (b (.vz : Var [Y] Y)).2
  have g := start n σ
  have o : nf (sub σ Counting.left) = nf (target n) := (expose n σ s l).same_nf
  erw [left_nf,target_code] at o
  generalize eq : σ (.vz : Var [Y] Y) = u at l o v
  cases l with
  | lam body =>
    rename_i t
    have z : ∀ c, Counting.read (input c 0) t = task c n 0 := by
      intro c
      unfold task
      change Counting.read (extend (sample (bin c)) reflectVars) t = _
      rw [word,bin]
      split
      · exact (Code.app.inj o).2.2
      · exact (Code.app.inj (Code.app.inj o).2.1).2.2
    exact Nat.le_trans (Nat.le_add_left _ _) (lower n 0 k t body z _ g
      (Visibility.more closedRoles false) rfl none rfl ((Bool.and_eq_true _ _).mp v).2)

theorem exact_limit (n k : Nat) (p : 0 < n) :
    AtMost (problem n) k ↔ n ≤ k := by
  refine ⟨minimum,fun le => from_stretch ⟨_,success n p,?_⟩⟩
  intro a x
  change Var [Y] a at x
  cases x with
  | vs x => cases x
  | vz =>
    refine ⟨.lam (collect_long n 0),?_,collect_ok n 0 _ _ (Nat.le_refl _) (by omega)⟩
    exact Nat.zero_le _

end Matching.Frontier.Delayed
