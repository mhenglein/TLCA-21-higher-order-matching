import AdvTraceShape
import AdvProtocol

/-! Pointwise data in the numerical proof must be definable. Outside
the closed world we allow one unary successor and one zero endpoint.
There is no quantification over arbitrary set-theoretic numerals. -/
namespace Matching.Adversary.Probe

open Trim
open Powers (Model dark nil Counts up power count)
open Trace (Bits Word Base Ops emit insert)
variable {a b : Ty} {Γ : Ctx} {J : Type}

def realizes (e : Assignment Counts Γ) (v : Model a) :=
  ∃ t : Tm Γ a, eval dark e t = v

def actual : Assignment Counts [o,U] :=
  extend (D := Counts) (a := o) (some 0) (extend (D := Counts) (a := U) up nil)

def regular (a : Ty) (v : Model a) := realizes actual v
def closed (a : Ty) (v : Model a) := realizes nil v

theorem realizes.app {e : Assignment Counts Γ} {f : Model (a ⇒ b)} {x : Model a}
    (h : realizes e f) (p : realizes e x) : realizes e (f x) := by
  obtain ⟨t,rfl⟩ := h
  obtain ⟨u,rfl⟩ := p
  exact ⟨.app t u,rfl⟩

theorem closed_regular {v : Model a} (h : closed a v) : regular a v := by
  obtain ⟨t,rfl⟩ := h
  refine ⟨sub empty t,?_⟩
  rw [eval_sub]
  congr 1
  funext _ i
  cases i

theorem regular_ground (v : Base) : regular o v := by
  cases v with
  | none => exact ⟨.con 0,rfl⟩
  | some n =>
    induction n with
    | zero => exact ⟨.var .vz,rfl⟩
    | succ n ih =>
      obtain ⟨t,h⟩ := ih
      exact ⟨.app (.var (.vs .vz)) t,congrArg up h⟩

theorem count_closed (n : Nat) : closed C (count n) :=
  ⟨Powers.numeral n,funext fun f => funext (Powers.eval_numeral dark nil n f)⟩

def symbols (f : Base → Base) : Ops := insert f (fun _ => up)

theorem zero_before (s : Bits J) (w : Word J) (v : Base)
    (h : emit s (symbols id) w v = some 0) : v = some 0 := by
  induction w generalizing v with
  | empty => exact h
  | letter i =>
    cases i with
    | zero => exact h
    | succ i =>
      change up v = some 0 at h
      cases v <;> cases h
  | seq _ _ p q => exact q _ (p _ h)
  | gate i w k =>
    rw [emit] at h
    split at h
    · exact k _ h
    · exact h

theorem power_sum (f : Base → Base) (n m : Nat) (v : Base) :
    power f n (power f m v) = power f (n+m) v := by
  induction n with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih => rw [power,ih,Nat.succ_add,power]

theorem free_iterator (s : Bits J) (w : Word J)
    (h : emit s (symbols id) w (some 0) = some 0) :
    ∃ n, ∀ f x, emit s (symbols f) w x = power f n x := by
  induction w with
  | empty => exact ⟨0,fun _ _ => rfl⟩
  | letter i =>
    cases i with
    | zero => exact ⟨1,fun _ _ => rfl⟩
    | succ i => cases h
  | seq a b p q =>
    have k := zero_before s a _ h
    obtain ⟨m,u⟩ := q k
    rw [emit,k] at h
    obtain ⟨n,v⟩ := p h
    exact ⟨n+m,fun f x => by rw [emit,u,v,power_sum]⟩
  | gate i w k =>
    cases e : s i
    · exact ⟨0,fun f x => by rw [emit,e]; rfl⟩
    · rw [emit,e,if_pos rfl] at h
      obtain ⟨n,p⟩ := k h
      exact ⟨n,fun f x => by rw [emit,e,if_pos rfl,p]⟩

end Matching.Adversary.Probe
