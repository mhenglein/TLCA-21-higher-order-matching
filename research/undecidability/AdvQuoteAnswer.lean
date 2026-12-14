import AdvQuoteToken

/-! Interpret the finite recipes directly as output syntax. -/
namespace Matching.Adversary.Run.Print

open Source Run
open Arena Arena.Code Probe Arena.Paths
open Trim (C U A o)
open Powers (numeral)
open Run.Tree (node nil)
variable {I J X Y : Type} {s : I → Run.Tree} {d m n k : Nat} {Γ Δ : Ctx} {a b : Ty}

def opsR (k : Nat) (l r : Raw) (u : Both d → Raw) : Algebra (Fin d) Raw :=
  ⟨unitR k,closed (numeral 2) k,multR k,feed l,feed r,fun i x => app (u i) x⟩

theorem raw_use (e : Names Γ) (l r : StateTm d Γ) (u : RepliesTm d Γ) (x : Tm Γ C)
    (p : Recipe (Fin d)) :
    raw (use (syntaxOps l r u) x p) e k =
      use (opsR k (raw l e k) (raw r e k) (fun j => raw (u j) e k)) (raw x e k) p := by
  let R : Tm Γ C → Raw → Prop := fun v z => raw v e k = z
  have a : Related R (syntaxOps l r u)
      (opsR k (raw l e k) (raw r e k) (fun j => raw (u j) e k)) := by
    constructor
    · rfl
    · rfl
    · rintro _ _ _ _ rfl rfl
      rfl
    · intro f g h
      have eq : (fun j => raw (f j) e k) = g := funext h
      exact (raw_supply l f e).trans (congrArg _ eq)
    · intro f g h
      have eq : (fun j => raw (f j) e k) = g := funext h
      exact (raw_supply r f e).trans (congrArg _ eq)
    · rintro _ _ _ rfl
      rfl
  exact a.use (x := x) rfl p

def bodyR (k : Nat) (l r : Raw) (u : Both d → Raw) (p : Recipe (Fin d)) :=
  lam C (use (opsR (k+1) l r u) (name k) p)

def keepR (k : Nat) (v t : Raw) :=
  lam C (app (app (closed (watchTm 1) (k+1)) v) (app t (name k)))

def sampleR (d k : Nat) (v : Raw) := feed (d := d) v (fun _ => unitR k)

def identityR (k : Nat) := lam C (name k)

theorem raw_body (e : Names Γ) (l r : StateTm d Γ) (u : RepliesTm d Γ)
    (p : Recipe (Fin d)) :
    raw (bodyTm l r u p) e k =
      bodyR k (raw l e (k+1)) (raw r e (k+1)) (fun j => raw (u j) e (k+1)) p := by
  rw [bodyTm,raw,raw_use,raw_shift,raw_shift]
  simp only [raw_shift]
  rfl

theorem raw_keep (e : Names Γ) (v : Tm Γ C) (t : Tm Γ A) :
    raw (keepTm v t) e k = keepR k (raw v e (k+1)) (raw t e (k+1)) := by
  rw [keepTm,passTm,raw,raw,raw,raw_shift]
  simp only [raw,raw_shift]
  rfl

theorem raw_sample (e : Names Γ) (v : StateTm d Γ) :
    raw (sampleTm v) e k = sampleR d k (raw v e k) := raw_supply _ _ _

def doneR (B : Board (Fin d)) (w : Mode (Fin d)) (k : Nat) (s : Raw) :=
  guardRaw 1 k (keepR (k+1) (sampleR d (k+2) s)
    (bodyR (k+2) s s (fun _ => identityR (k+3)) (Arena.Code.finish B w)))

def joinR (B : Board (Fin d)) (P : Palette (Fin d)) (w : Mode (Fin d)) (a : Act)
    (k : Nat) (s t : Raw) (u : Both d → Nat → Raw) :=
  guardRaw 1 k (keepR (k+1) (sampleR d (k+2) s) (keepR (k+2) (sampleR d (k+3) t)
    (keepR (k+3) (app (u (B.ghost,B.ghost) (k+4)) (unitR (k+4)))
      (bodyR (k+4) s t (fun j => u j (k+5)) (visit B P a w)))))

theorem raw_done (B : Board (Fin d)) (w : Mode (Fin d)) (x : Var Γ (Box d)) (e : Names Γ) :
    raw (doneTm B w (.var x)) e k = doneR B w k (e x) := by
  erw [doneTm,raw_guard (d := 1),raw_keep,raw_sample,raw_body]
  rfl

theorem raw_join (B : Board (Fin d)) (P : Palette (Fin d)) (w : Mode (Fin d)) (a : Act)
    (x y : Var Γ (Box d)) (u : RepliesTm d Γ) (e : Names Γ) :
    raw (joinTm B P w a (.var x) (.var y) u) e k =
      joinR B P w a k (e x) (e y) (fun j n => raw (u j) e n) := by
  erw [joinTm,raw_guard (d := 1),raw_keep,raw_sample,raw_keep,raw_sample,raw_keep,raw_body]
  rfl

end Matching.Adversary.Run.Print
