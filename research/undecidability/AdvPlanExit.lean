import AdvPlanTerm

/-! The extra register has a literal implementation. An initial
callback escapes immediately to the outer observer, keeping its
first argument in scope while the plan runs. -/
namespace Matching.Adversary.Arena.Code

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}
open Powers (Counts numeral)
variable {Γ Δ : Ctx} {a b : Ty}
variable {T : Ty} {e : Engine D T} {r : Row D n}

abbrev Outer (T : Ty) := [Obs,Step T,Step T,Step T,Halt T,T]
abbrev Inner (T : Ty) := Obs :: T :: T :: Outer T

def startFrame (T : Ty) : Frame (Inner T) T 1 where
  finish := .vs (.vs (.vs (.vs (.vs (.vs (.vs .vz))))))
  command
    | .get => .vs (.vs (.vs (.vs .vz)))
    | .put false => .vs (.vs (.vs (.vs (.vs .vz))))
    | .put true => .vs (.vs (.vs (.vs (.vs (.vs .vz)))))
  slot := begin (.vs (.vs .vz)) (.vs (.vs (.vs (.vs (.vs (.vs (.vs (.vs .vz))))))))

def firstCall (T : Ty) (p : Plan 1) : Tm (Outer T) (Child T) :=
  .lam (.lam (.lam (.app (program (startFrame T) p) (.var (.vs (.vs (.vs .vz)))))))

def initialSlot (T : Ty) : Tm (Outer T) T := .var (.vs (.vs (.vs (.vs (.vs .vz)))))

def witness (T : Ty) (p : Plan 1) : Tm [] (Goal T) :=
  .lam (.lam (.lam (.lam (.lam (.lam
    (.app (.app (.app (.app (.var (.vs .vz)) (initialSlot T)) (initialSlot T))
      (firstCall T p)) (.var .vz)))))))

def outerEnv (e : Engine D T) (w : Row D 1) (k : Model Obs) : Assignment Counts (Outer T) :=
  let g := w.slots none
  extend k (extend (e.action w.mode g .get) (extend (e.action w.mode g (.put false))
    (extend (e.action w.mode g (.put true)) (extend (endCall e w)
    (extend (e.token w.mode (w.slots (some 0))) nil)))))

def innerEnv (e : Engine D T) (w : Row D 1) (k l : Model Obs) : Assignment Counts (Inner T) :=
  let g := e.token w.mode (w.slots none)
  extend l (extend g (extend g (outerEnv e w k)))

theorem assigned_start (e : Engine D T) (w : Row D 1) (k l : Model Obs) :
    Assigned e w (startFrame T) (innerEnv e w k l) := by
  refine ⟨rfl,?_,?_⟩
  · rintro (_|_)
    · next b => cases b <;> rfl
    · rfl
  · rintro (_|j)
    · rfl
    · have a : j = 0 := Subsingleton.elim _ _
      subst j
      rfl

theorem run_witness (e : Engine D T) (p : Plan 1) (w : Row D 1) (k : Model Obs) :
    execute e (eval dark nil (witness T p)) w k = k (interpret e p w) := by
  apply e.escapes w.mode (w.slots none) .get (e.token w.mode (w.slots (some 0)))
    (e.token w.mode (w.slots (some 0))) (eval dark (outerEnv e w k) (firstCall T p)) k
  intro l
  exact eval_program p (assigned_start e w k l) k

end Matching.Adversary.Arena.Code
