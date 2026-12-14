import AdvQueueRun

/-! Table lookup at arbitrary arity. The finite states are represented
by ordinary simply typed projections. -/
namespace Matching.Adversary.Queue

open Trim
open Powers (vector)
open Interpolation (domains feed close)

abbrev State (N : Nat) := domains (vector N) C

structure Representation (α : Type) (N : Nat) where
  pack : α → Fin N
  unpack : Fin N → α
  left : ∀ x, unpack (pack x) = x

variable {Γ Δ : Ctx} {N : Nat} {α : Type}

def port : {N : Nat} → Fin N → Var (vector N) C
  | N+1,i => Fin.cases .vz (fun j => .vs (port (N := N) j)) i

def atState (i : Fin N) : Tm [] (State N) :=
  close (Tm.var (port i))

def putC : {N : Nat} → (Fin N → Tm Γ C) → Sub (vector N) Γ
  | 0,_ => empty
  | N+1,f => push (f 0) (putC (N := N) (fun i => f i.succ))

theorem putC_port (f : Fin N → Tm Γ C) (i : Fin N) : putC f (port i) = f i := by
  induction N with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact ih (fun j => f j.succ) i

theorem putC_sub (f : Fin N → Tm Γ C) (σ : Sub Γ Δ) {a : Ty} (j : Var (vector N) a) :
    sub σ (putC f j) = putC (fun i => sub σ (f i)) j := by
  induction N with
  | zero => cases j
  | succ n ih =>
    cases j with
    | vz => rfl
    | vs j => exact ih (fun i => f i.succ) j

def dispatch (s : Tm Γ (State N)) (f : Fin N → Tm Γ C) : Tm Γ C :=
  feed (putC f) s

theorem dispatch_sub (s : Tm Γ (State N)) (f : Fin N → Tm Γ C) (σ : Sub Γ Δ) :
    sub σ (dispatch s f) = dispatch (sub σ s) (fun i => sub σ (f i)) := by
  unfold dispatch
  rw [Interpolation.feed_sub]
  have k : (fun {a} (j : Var (vector N) a) => sub σ (putC f j)) =
      @putC Δ N (fun i => sub σ (f i)) := by funext _ j; exact putC_sub f σ j
  rw [k]

theorem dispatch_at (i : Fin N) (f : Fin N → Tm [] C) :
    Conv (dispatch (atState i) f) (f i) := by
  apply (Interpolation.feed_close (.var (port i)) (putC f)).trans
  rw [sub,putC_port]
  exact .refl _

def table (r : Representation α N) (s : Tm Γ (State N)) (f : α → Tm Γ C) :=
  dispatch s (fun i => f (r.unpack i))

theorem table_at (r : Representation α N) (s : α) (f : α → Tm Γ C) (σ : Sub Γ [])
    (t : Tm Γ (State N)) (e : sub σ t = atState (r.pack s)) :
    Conv (sub σ (table r t f)) (sub σ (f s)) := by
  unfold table
  rw [dispatch_sub,e]
  apply (dispatch_at _ _).trans
  rw [r.left]
  exact .refl _

end Matching.Adversary.Queue
