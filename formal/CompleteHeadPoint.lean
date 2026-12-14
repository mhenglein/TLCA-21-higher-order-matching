import CompleteHeadLeast

namespace Matching.CompleteHead
open Visibility

variable {Γ : Ctx} {a b : Ty} {r : Labels Γ} {e : Envs Γ}

def swap (s : Slot a) (v : Family a) (n : Nat) : Family a :=
  match s with
  | none => v
  | some t => fun j => if j = some n then eval rigid reflectVars t else v j

def Accepts (s : Slot a) (v : Family a) := ∀ n, Safe a (swap s v n)

def Permits : (a : Ty) → Plan a → Family a → Prop
  | .atom i, _, v => Safe (.atom i) v
  | a ⇒ b, p, f => ∀ v : Family a, Accepts p.1 v → Permits b p.2 (fun j => f j (v j))

def Accepted (r : Labels Γ) (e : Envs Γ) :=
  ∀ {b} (x : Var Γ b), Accepts (r x) (fun p => e p x)

theorem accept_local {v : Family a} (h : Safe a v) : Accepts none v :=
  fun _ => h

theorem accept_add {s : Slot a} {v : Family a} (h : Accepted r e) (hv : Accepts s v) :
    Accepted (add r s) (fun j => extend (v j) (e j)) := by
  intro _ x
  cases x with
  | vz => exact hv
  | vs x => exact h x

theorem fill_eval (x : Var Γ a) (s : Slot a) (n : Nat) (e : Envs Γ) :
    (fun j => eval rigid (e j) (fill s j n x)) = swap s (fun j => e j x) n := by
  cases s with
  | none => rfl
  | some t =>
    funext j
    simp only [fill,swap]
    split
    · rw [eval_ren]
      congr 1
      funext _ i; cases i
    · rfl

theorem edit_safe (h : Accepted r e) (t : Tm Γ a) (n : Nat) :
    Safe a (fun j => eval rigid (e j) (edit j r n t)) := by
  induction t generalizing n with
  | var x =>
    simp only [edit,fill_eval]
    exact h x n
  | con i => exact (safe_reads_bare _).2 _ (bare_const _ i)
  | app f t ih iu =>
    have w := ih h n
    rw [Safe] at w
    exact w _ (iu h (n + count r f))
  | lam _ ih =>
    rw [Safe]
    intro v hv
    exact ih (accept_add h (accept_local hv)) n

theorem change_permits (h : Accepted r e) (t : Tm Γ a) (l : Long t) (p : Plan a) (n : Nat) :
    Permits a p (fun j => eval rigid (e j) (change j n r p t)) := by
  induction t with
  | var | con | app =>
    cases l
    exact edit_safe h _ _
  | lam _ ih =>
    cases l with
    | lam l =>
      rw [Permits]
      intro v g
      exact ih (accept_add h g) l _

theorem permitted {σ : Sub Γ []} {K : Sig} (g : Normal K σ) (ps : Plans Γ)
    (n : Nat) (x : Var Γ a) :
    Permits a (ps x) (fun j => eval rigid reflectVars (vary j ps σ n x)) := by
  induction x generalizing n with
  | vz =>
    exact change_permits (r := noLabels) (e := closedEnv) (by intro _ i; cases i)
      _ (g .vz).1 _ _
  | vs x ih =>
    exact ih (σ := fun i => σ (.vs i)) (fun i => g (.vs i)) (fun i => ps (.vs i))
      (n + uses noLabels (ps .vz) (σ .vz))

end Matching.CompleteHead
