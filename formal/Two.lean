import Sharp
import LiveDecision
namespace Matching.Live
open Counting Examples

theorem root_id (j : Nat) : (mainVar j).level = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => exact ih

theorem root_only (n j : Nat) : refs (chain n j) ⊆ [0] := by
  induction n generalizing j with
  | zero => simp [chain,refs]
  | succ n ih =>
    rw [chain,refs]
    intro i h
    rcases List.mem_append.mp h with p | p
    · rw [refs,root_id] at p
      exact p
    · obtain ⟨m,l⟩ := List.mem_filter.mp p
      change i ∈ [(stack j).length] ++ refs (chain n (j+1)) at m
      rcases List.mem_append.mp m with e | e
      · have eq : i = (stack j).length := List.mem_singleton.mp e
        exact False.elim (Nat.ne_of_lt (of_decide_eq_true l) eq)
      · exact ih (j+1) e

theorem few {Γ : Ctx} {a : Ty} {t : Tm Γ a} (S : List Nat)
    (p : refs t ⊆ S) (h : S.length ≤ 2) : width t ≤ 2 :=
  Nat.le_trans ((unique t).length_le_of_subset (fun _ k => p (mem.mp k))) h

theorem lone {Γ : Ctx} {a b : Ty} (i : Var Γ (a ⇒ b)) : narrow 2 (.var i) = true :=
  decide_eq_true (few [i.level] (fun _ p => p) (Nat.le_succ 1))

theorem fits_chain (n j : Nat) : narrow 2 (chain n j) = true := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    have w := few [0] (root_only (n+1) j) (by decide)
    rw [chain] at w ⊢
    let t : Tm (D :: stack j) A := .app (.var .vz) (chain n (j+1))
    have m : refs t ⊆ [(stack j).length,0] := by
      intro i h
      change i ∈ [(stack j).length] ++ refs (chain n (j+1)) at h
      rcases List.mem_append.mp h with p | p
      · exact List.mem_cons.mpr (Or.inl (List.mem_singleton.mp p))
      · exact List.mem_cons_of_mem _ (root_only n (j+1) p)
    have z : narrow 2 t = true := by
      exact (Bool.and_eq_true _ _).mpr ⟨decide_eq_true (few _ m (Nat.le_refl 2)),
        (Bool.and_eq_true _ _).mpr ⟨lone _,ih (j+1)⟩⟩
    have u : width (.lam t) ≤ 2 :=
      few _ (fun i h => m (List.mem_filter.mp h).1) (Nat.le_refl 2)
    exact (Bool.and_eq_true _ _).mpr ⟨decide_eq_true w,(Bool.and_eq_true _ _).mpr
      ⟨lone _,(Bool.and_eq_true _ _).mpr ⟨decide_eq_true u,z⟩⟩⟩

theorem width_two (n : Nat) : solve (tests n) 2 = true := by
  apply (solve_iff _ _).mpr
  refine ⟨_,solves n,?_⟩
  intro a i
  change Var [Y] a at i
  cases i with
  | vs i => cases i
  | vz =>
    have w : width (answer n) ≤ 2 := by
      simp [width,active]
    exact ⟨.lam (chain_long _ _),Reuse.uses_chain _ _ _,
      (Bool.and_eq_true _ _).mpr ⟨decide_eq_true w,fits_chain n 0⟩⟩

theorem width_one_fails (n : Nat) : solve (tests (n+2)) 1 = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  have hh := (solve_iff _ _).mp yes
  obtain ⟨σ,s,h⟩ := hh
  have eq := forced _ σ (h .vz).1 s
  have v : narrow 1 (σ (a := Y) .vz) = true := (h .vz).2.2
  rw [eq] at v
  let u : Tm (D :: stack 0) A := .app (.var .vz) (chain (n+1) 1)
  have bad : narrow 1 u = true := by
    have b : narrow 1 (chain (n+2) 0) = true := ((Bool.and_eq_true _ _).mp v).2
    rw [chain] at b
    exact ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp
      ((Bool.and_eq_true _ _).mp b).2).2).2
  have both : [0,1] ⊆ active u := by
    intro i p
    apply mem.mpr
    change i ∈ [1] ++ refs (chain (n+1) 1)
    rw [chain,refs]
    rcases List.mem_cons.mp p with rfl | q
    · exact List.mem_append_right _ (List.mem_append_left _ List.mem_cons_self)
    · have e := List.mem_singleton.mp q
      subst i
      exact List.mem_append_left _ List.mem_cons_self
  have l : 2 ≤ width u := (show ([0,1] : List Nat).Nodup by decide).length_le_of_subset both
  exact (by decide : ¬(2 ≤ 1)) (Nat.le_trans l (root bad))

theorem separation (K : Nat) :
    solve (tests (K+2)) 2 = true ∧ solve (tests (K+2)) 1 = false ∧
    ¬ Reuse.HasBound (tests (K+2)) K :=
  ⟨width_two _,width_one_fails _,fun p => by have h := (Reuse.exact_count _ _).mp p; omega⟩

end Matching.Live
