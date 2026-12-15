import FrontierWidth
import LocalDemand

/-! The old lower bound becomes one. Each call that binds another
    remembered unary function already reveals a binary constructor. -/
namespace Matching.Frontier.Memory
open Examples Counting Recall StretchWidth Visibility Live

variable {K : Sig} {j k : Nat} {Γ : Ctx} {m : Mark} {a b : Ty}

def Observes (j : Nat) (C : Scope K (stack j) A) :=
  ∀ t u, C.see t = C.see u → read (env 1 j) t = read (env 1 j) u

theorem first (n : Nat) (σ : Candidate (instanceAt n)) :
    Observes 0 (focus (instanceAt n) σ (.vz : Var [Y] Y)).under := by
  intro t u h
  change nf (sub (put σ (.vz : Var [Y] Y) (.lam t)) Counting.left) =
    nf (sub (put σ (.vz : Var [Y] Y) (.lam u)) Counting.left) at h
  erw [left_nf,left_nf] at h
  exact (Code.app.inj (Code.app.inj h).2.1).2.2

theorem step {C : Scope K (stack j) A} (h : Observes j C) :
    C.cut ≠ (C.right (.var (mainVar j))).cut ∧
    Observes (j+1) (C.right (.var (mainVar j))).under := by
  constructor
  · intro p
    have z := h (TargetAlphabet.stop K _ A)
      (.app (.var (mainVar j)) (TargetAlphabet.stop K _ R)) p
    rw [main_read _ _ _ (env_main 1 j)] at z
    cases z
  · intro t u e
    have z := h (.app (.var (mainVar j)) (.lam t)) (.app (.var (mainVar j)) (.lam u)) e
    rw [main_read _ _ _ (env_main 1 j),main_read _ _ _ (env_main 1 j)] at z
    exact (Code.app.inj (Code.app.inj z).2.1).2.2

theorem one (t : Tm Γ a) (h : Γ.length ≤ m.getD Γ.length + 1) (p : 1 ≤ k) :
    recent m t ≤ k := by
  apply Nat.le_trans _ p
  change recent m t ≤ [m.getD Γ.length].length
  apply List.Nodup.length_le_of_subset (List.Pairwise.filter _ (unique t))
  intro i z
  obtain ⟨u,e⟩ := List.mem_filter.mp z
  have l := in_scope (mem.mp u)
  cases m with
  | none => cases e
  | some d =>
    have f : d ≤ i := of_decide_eq_true e
    exact List.mem_singleton.mpr (by simp only [Option.getD_some] at h ⊢; omega)

theorem down (C : Scope K Γ b) (r : Roles Γ) (f : Tm Γ (a ⇒ b))
    (h : Γ.length ≤ m.getD Γ.length + 1) :
    Γ.length ≤ (follow C r m f).getD Γ.length + 1 := by
  rw [follow]
  split
  · exact Nat.le_succ _
  · split
    · exact h
    · exact Nat.le_succ _

theorem replay_check (j : Nat) (ρ : Ren (stack j) Γ)
    (C : Scope K Γ A) (r : Roles Γ) (q : Bool)
    (h : Γ.length ≤ m.getD Γ.length + 1) (p : 1 ≤ k) :
    Frontier.check k C r q m (ren ρ (replay j)) = true := by
  induction j generalizing m C q with
  | zero =>
    simp only [replay,ren,Frontier.check,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨one _ h p,one _ h p,one _ (down _ _ _ h) p,trivial⟩
  | succ j ih =>
    change Ren (D :: stack j) Γ at ρ
    erw [replay,ren,ren_ren]
    exact (Bool.and_eq_true _ _).mpr ⟨decide_eq_true (one _ h p),
      (Bool.and_eq_true _ _).mpr ⟨decide_eq_true (one _ h p),ih _ _ _ (down _ _ _ h)⟩⟩

theorem collect_check (n j : Nat) (C : Scope K (stack j) A) (r : Roles (stack j))
    (q : Bool) (o : Observes j C)
    (h : (stack j).length ≤ m.getD (stack j).length + 1) (p : 1 ≤ k) :
    Frontier.check k C r q m (collect n j) = true := by
  induction n generalizing j m q with
  | zero =>
    have z := replay_check j (fun x => x) C r q h p
    rw [ren_id] at z
    exact z
  | succ n ih =>
    have z := step o
    let d := follow C r m (.var (mainVar j))
    have e : (stack (j+1)).length ≤ d.getD (stack (j+1)).length + 1 := by
      unfold d
      rw [follow]
      split
      · exact Nat.le_succ _
      · rw [ite_eq_right z.1]
        exact Nat.le_refl _
    simp only [collect,Frontier.check,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨one _ h p,one _ h p,one _ (down _ _ _ h) p,ih _ _ _ _ z.2 e⟩

theorem exact_limit (n k : Nat) : AtMost (instanceAt n) k ↔ n = 0 ∨ 1 ≤ k := by
  constructor
  · intro h
    cases k with
    | zero =>
      have z := StretchWidth.lower n _ (stretch h)
      simp [budget,allowance] at z
      exact Or.inl z
    | succ k => exact Or.inr (Nat.succ_pos _)
  · rintro (rfl|p)
    · exact from_stretch ((local_exact _ _).mpr (Nat.zero_le _))
    refine ⟨_,success n,?_⟩
    intro a x
    change Var [Y] a at x
    cases x with
    | vs x => cases x
    | vz =>
      refine ⟨.lam (collect_long n 0),(Bool.and_eq_true _ _).mpr ⟨?_,?_⟩⟩
      · exact decide_eq_true (one _ (Nat.le_succ _) p)
      · exact collect_check n 0 _ _ _ (first n _) (Nat.le_succ _) p

end Matching.Frontier.Memory
