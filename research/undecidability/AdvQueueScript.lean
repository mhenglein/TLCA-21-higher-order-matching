import AdvColourFold

/-! A straight-line script. A write binds a fresh register. A read
may compute its argument by any typed term over the registers in scope.
This is a restriction on witnesses, separate from ordinary matching. -/
namespace Matching.Adversary.Queue

open Trim
open Colours (P Profile Scope context value)

abbrev Result (S : Ty) := S ⇒ A
abbrev ReadOp (S : Ty) := P ⇒ Result S ⇒ Result S
abbrev WriteOp (S : Ty) := (P ⇒ Result S) ⇒ Result S
abbrev Params (S : Ty) := [Result S,ReadOp S,WriteOp S,WriteOp S]
abbrev X (S : Ty) := Interpolation.domains (Params S) (Result S)

inductive Script : Nat → Type where
  | stop {n} : Script n
  | write {n} (b : Bool) (w : Script (n+1)) : Script n
  | read {n} (t : Tm (Scope n) P) (w : Script n) : Script n

variable {n : Nat} {Γ : Ctx} {a S : Ty}

def front : {n : Nat} → Ren (Scope n) (context n Γ)
  | _+1, _, .vz => .vz
  | n+1, _, .vs i => .vs (front (n := n) i)

def back : (n : Nat) → Ren Γ (context n Γ)
  | 0, _, i => i
  | n+1, _, i => .vs (back n i)

def writer (S : Ty) : Bool → Var (Params S) (WriteOp S)
  | false => .vs (.vs .vz)
  | true => .vs (.vs (.vs .vz))

def render (S : Ty) : {n : Nat} → Script n → Tm (context n (Params S)) (Result S)
  | n, .stop => .var (back n .vz)
  | n, .write b w => .app (.var (back n (writer S b))) (.lam (render S w))
  | n, .read t w => .app (.app (.var (back n (.vs .vz))) (ren front t)) (render S w)

def program (S : Ty) (w : Script 0) : Tm [] (X S) :=
  Interpolation.close (Γ := Params S) (render S w)

structure Ops (S : Ty) where
  stop : Tm [] (Result S)
  take : Tm [] (ReadOp S)
  put : Bool → Tm [] (WriteOp S)

def params (g : Ops S) : Sub (Params S) [] :=
  push g.stop (push g.take (push (g.put false) (push (g.put true) empty)))

def supply (g : Ops S) (x : Profile n) : Sub (context n (Params S)) [] :=
  Colours.feed (fun i => Colours.code (x i)) (params g)

def run (g : Ops S) (w : Script n) (x : Profile n) := sub (supply g x) (render S w)

def extendBy {α : Type} (m : α) (x : Fin n → α) : Fin (n+1) → α :=
  fun i => Fin.cases (motive := fun _ => α) m x i

theorem extend_tail {α : Type} (x : Fin (n+1) → α) :
    extendBy (x 0) (fun i : Fin n => x i.succ) = x := by
  funext i
  cases i using Fin.cases <;> rfl

theorem front_row (g : Ops S) (x : Profile n) (i : Var (Scope n) a) :
    supply g x (front i) = Colours.row x i := by
  induction n with
  | zero => cases i
  | succ n ih =>
    cases i with
    | vz => rfl
    | vs i => exact ih (fun j => x j.succ) i

theorem back_row (g : Ops S) (x : Profile n) (i : Var (Params S) a) :
    supply g x (back n i) = params g i := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih (fun j => x j.succ)

theorem run_stop (g : Ops S) (x : Profile n) : run g .stop x = g.stop :=
  back_row g x .vz

theorem run_read (g : Ops S) (x : Profile n) (t : Tm (Scope n) P) (w : Script n) :
    run g (.read t w) x = .app (.app g.take (value t x)) (run g w x) := by
  unfold run
  erw [render,sub,sub,sub,back_row,sub_ren]
  have h : (fun {a} (i : Var (Scope n) a) => supply g x (front i)) = @Colours.row n x := by
    funext _ i
    exact front_row g x i
  rw [h]
  rfl

def callback (g : Ops S) (x : Profile n) (w : Script (n+1)) : Tm [] (P ⇒ Result S) :=
  sub (supply g x) (.lam (render S w))

theorem run_write (g : Ops S) (x : Profile n) (b : Bool) (w : Script (n+1)) :
    run g (.write b w) x = .app (g.put b) (callback g x w) := by
  unfold run
  erw [render,sub,sub,back_row]
  cases b <;> rfl

theorem enter (g : Ops S) (x : Profile n) (m : Colours.Mask) (w : Script (n+1)) :
    Conv (.app (callback g x w) (Colours.code m)) (run g w (extendBy m x)) :=
  Branch.lam_row (supply g x) (render S w) _

def invoke (g : Ops S) (v : Tm Γ (X S)) : Tm Γ (Result S) :=
  .app (sub empty (Interpolation.pack (Result S) (params g))) v

theorem initial (g : Ops S) (w : Script 0) :
    Conv (invoke g (program S w)) (run g w Fin.elim0) := by
  rw [invoke,empty_unique empty vars,sub_id]
  exact Interpolation.unpack (Γ := Params S) (render S w) (params g)

theorem invoke_sub (g : Ops S) (v : Tm Γ (X S)) (σ : Sub Γ []) :
    sub σ (invoke g v) = invoke g (sub σ v) := by
  rw [invoke,sub,Powers.closed_sub,invoke,empty_unique empty vars,sub_id]

end Matching.Adversary.Queue
