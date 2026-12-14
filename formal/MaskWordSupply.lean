import MaskWordName

/-! The instructions, the checks and their enclosing terms. -/
namespace Matching.MaskWord

open CallDemand

variable {Γ : Ctx} {n : Nat} {w : Env Γ → Word n}

theorem rep_play {x : Env Γ → Vec n} {z : Env Γ → B} (l : Tape n)
    (p : ∀ i, Rep Γ D (fun e => x e i)) (h : Rep Γ O z) :
    Rep Γ O (fun e => play (x e) l (z e)) := by
  induction l with
  | nil => exact h
  | cons i l ih => exact (p i).app ih

theorem named_G (n : Nat) (r : Row) : Named M K (T n) (G n r) := by
  apply Rep.name
  apply rep_build (fun _ x => run r x (List.finRange n))
  intro Δ ρ x z p h
  have v : Rep Δ O (fun e => after r (z e)) := by
    cases r <;> first | exact h | exact rep_F.app h
  have u := rep_play (x := x) (order r (List.finRange n)) p v
  cases r <;> first | exact rep_blank | exact u | exact rep_F.app u

theorem rep_step {f : Env Γ → U} (p : Probe n) (u : Rep Γ (T n) w) (g : Rep Γ D f) :
    Rep Γ D (fun e => step (w e) p (f e)) := by
  apply Rep.lam
  apply rep_feed (Γ := O :: Γ) (x := fun e => pick p (f (along shift e)) (e .vz))
    (u.pull shift) _ top
  intro i
  unfold pick
  by_cases t : p.2 = some i
  · simp [t]
    exact ⟨.lam (.var (.vs .vz)),trivial,fun _ => rfl⟩
  · by_cases q : p.1 = i
    · simp [t,q]
      exact g.pull shift
    · simp [t,q]
      exact rep_id

theorem rep_chain (l : List (Probe n)) (p : Rep Γ (T n) w) :
    Rep Γ D (fun e => chain (w e) l) := by
  induction l with
  | nil => exact rep_F
  | cons i l ih => exact rep_step i p ih

theorem rep_check (l : Tape n) (p : Rep Γ (T n) w) :
    Rep Γ O (fun e => check l (w e)) := (rep_chain (probes l) p).app rep_a

theorem named_H (n : Nat) (r : Row) : Named M K (T n ⇒ O) (H n r) := by
  apply Rep.name
  apply Rep.lam
  have w : Rep [T n] (T n) (fun e => e .vz) := top
  have h := rep_feed (x := fun _ _ => id) w (fun _ => rep_id) rep_a
  cases r with
  | gate => exact rep_a
  | clean => exact rep_F.app h
  | start | last => exact h
  | plus =>
    exact rep_feed (x := fun _ _ => id) w (fun _ => rep_id)
      (rep_check (List.finRange n) w)
  | minus => exact rep_check (List.finRange n).reverse w

theorem named (n m : Nat) (i : Fin 6) {A : Ty} (j : Var (context n m) A) :
    Named M K A (env n m i j) := by
  cases j with
  | vz => exact named_H _ _
  | vs j =>
    cases j with
    | vz => exact named_G _ _
    | vs j => cases j

end Matching.MaskWord
