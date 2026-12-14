import AdvPlanPass

/-! A plan is a term with one free variable for each accessible
register and command. All these variables will be bound. -/
namespace Matching.Adversary.Arena.Code

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}
open Powers (Counts numeral)
variable {Γ Δ : Ctx} {a b : Ty}
variable {T : Ty} {e : Engine D T} {r : Row D n}

structure Frame (Γ : Ctx) (T : Ty) (n : Nat) where
  finish : Var Γ (Halt T)
  command : Act → Var Γ (Step T)
  slot : Env (Var Γ T) n

def descend (f : Frame Γ T n) : Frame (T :: T :: Γ) T (n+2) where
  finish := .vs (.vs f.finish)
  command a := .vs (.vs (f.command a))
  slot := bind (moveNames (fun i => Var.vs (Var.vs i)) f.slot) (.vs .vz,.vz)

def program {T : Ty} : {n : Nat} → {Γ : Ctx} → Frame Γ T n → Plan n → Tm Γ Out
  | _, _, f, .stop i => .app (.var f.finish) (.var (f.slot i))
  | _, _, f, .step a i j p =>
    .app (.app (.app (.var (f.command a)) (.var (f.slot i))) (.var (f.slot j)))
      (.lam (.lam (program (descend f) p)))

def endCall (e : Engine D T) (r : Row D n) : Model (Halt T) :=
  fun t k => k (e.done r.mode (r.slots none) t)

structure Assigned (e : Engine D T) (r : Row D n) (f : Frame Γ T n)
    (z : Assignment Counts Γ) : Prop where
  finish : z f.finish = endCall e r
  command : ∀ a, z (f.command a) = e.action r.mode (r.slots none) a
  slot : ∀ i, z (f.slot i) = e.token r.mode (r.slots i)

def lifted (e : Engine D T) (r : Row D n) (i : D × D) (z : Assignment Counts Γ) : Assignment Counts (T :: T :: Γ) :=
  extend (a := T) (e.token r.mode i.2) (extend (a := T) (e.token r.mode i.1) z)

theorem assigned_descend {f : Frame Γ T n} {z : Assignment Counts Γ} (h : Assigned e r f z)
    (i : D × D) : Assigned e (more r i) (descend f) (lifted e r i z) := by
  refine ⟨h.finish,h.command,?_⟩
  intro j
  rcases j with _|j
  · exact h.slot none
  cases j using Fin.cases with
  | zero => rfl
  | succ j =>
    cases j using Fin.cases with
    | zero => rfl
    | succ j => exact h.slot (some j)

theorem eval_program (p : Plan n) {f : Frame Γ T n} {z : Assignment Counts Γ}
    (h : Assigned e r f z) (k : Model Obs) :
    eval dark z (program f p) k = k (interpret e p r) := by
  induction p generalizing Γ k with
  | stop i =>
    change z f.finish (z (f.slot i)) k = _
    erw [h.finish,h.slot]
    rfl
  | step a i j p ih =>
    let cb : Tm Γ (Child T) := .lam (.lam (program (descend f) p))
    change z (f.command a) (z (f.slot i)) (z (f.slot j)) (eval dark z cb) k = _
    erw [h.command,h.slot,h.slot]
    apply e.returns (v := fun q => interpret e p (more r q))
    intro q y
    exact ih (assigned_descend h q) y

end Matching.Adversary.Arena.Code
