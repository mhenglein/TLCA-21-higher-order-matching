import AdvSerialize
import AdvReduction

/-! A fully explicit binary-tree code for Church-style matching problems.
Free variables occupy the first levels in the order of the unknown context.
A binder at depth k uses level k, so weakening preserves old names. -/
namespace Matching.Adversary.Run.Print

open Source Run
open Arena Arena.Code Probe Arena.Paths
open Trim (C U A o)
open Powers (numeral)
open Run.Tree (node nil)
variable {I J X Y : Type} {s : I → Run.Tree} {d m n k : Nat} {Γ Δ : Ctx} {a b : Ty}

abbrev Raw := Run.Tree

def ty : Ty → Raw
  | .atom i => node nil (num i)
  | a ⇒ b => node (ty a) (ty b)

def name (k : Nat) : Raw := node nil (num k)
def rigid (a : Ty) (i : Nat) : Raw := node (num 1) (node (ty a) (num i))
def app (t u : Raw) : Raw := node (num 2) (node t u)
def lam (a : Ty) (t : Raw) : Raw := node (num 3) (node (ty a) t)

abbrev Names (Γ : Ctx) := ∀ {a}, Var Γ a → Raw

def add (v : Raw) (e : Names Γ) : Names (a :: Γ)
  | _, .vz => v
  | _, .vs i => e i

def env : {Γ : Ctx} → Nat → Names Γ
  | [], _, _, i => nomatch i
  | _ :: _, k, _, .vz => name k
  | _ :: _, k, _, .vs i => env (k+1) i

def raw : {Γ : Ctx} → {a : Ty} → Tm Γ a → Names Γ → Nat → Raw
  | _, _, .var j, e, _ => e j
  | _, t, .con i, _, _ => rigid t i
  | _, _, .app f x, e, k => app (raw f e k) (raw x e k)
  | _, _, @Tm.lam a _ _ t, e, k => lam a (raw t (add (name k) e) (k+1))

def closed (t : Tm [] a) (k : Nat) := raw t (env 0) k

def encode (p : Problem) :=
  node (cells ty p.unknowns) (node (ty p.result)
    (node (raw p.lhs (env 0) p.unknowns.length) (closed p.rhs 0)))

theorem raw_ren (t : Tm Γ a) (ρ : Ren Γ Δ) (e : Names Δ) (g : Names Γ)
    (h : ∀ {b} (i : Var Γ b), e (ρ i) = g i) (k : Nat) :
    raw (ren ρ t) e k = raw t g k := by
  induction t generalizing Δ k with
  | var i => exact h i
  | con => rfl
  | app _ _ l r => rw [ren,raw,l _ _ _ h,r _ _ _ h,raw]
  | lam _ ih =>
    rw [ren,raw,raw,ih]
    intro _ i
    cases i with
    | vz => rfl
    | vs i => exact h i

theorem raw_shift (t : Tm Γ a) (e : Names Γ) (v : Raw) (k : Nat) :
    raw (ren (shift (a := b)) t) (add v e) k = raw t e k :=
  raw_ren _ _ _ _ (fun _ => rfl) _

theorem raw_closed (t : Tm [] a) (e : Names Γ) (k : Nat) :
    raw (sub empty t) e k = closed t k := by
  let ρ : Ren [] Γ := fun i => nomatch i
  have h := raw_ren t ρ e (env 0) (fun i => nomatch i) k
  rw [← sub_id (ren ρ t),sub_ren,empty_unique (fun i => vars (ρ i)) empty] at h
  exact h

end Matching.Adversary.Run.Print
