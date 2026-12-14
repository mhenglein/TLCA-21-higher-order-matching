import AdvQuoteBuild

/-! Quotation formulas for a variable number of Church binders.
Both currying and application enumerate the same finite indices. -/
namespace Matching.Adversary.Run.Print

open Source Run
open Arena Arena.Code Probe Arena.Paths
open Trim (C U A o)
open Powers (numeral)
open Run.Tree (node nil)
variable {I J X Y : Type} {s : I → Run.Tree} {d m n k : Nat} {Γ Δ : Ctx} {a b : Ty}

def feed (v : Raw) (x : Fin d → Raw) : Raw :=
  (List.finRange d).foldl (fun h i => app h (x i)) v

def marks (k : Nat) (x : Fin d → Raw) (t : Raw) : Raw :=
  (List.finRange d).foldr (fun i r => app (app (closed (watchTm 3) k) (x i)) r) t

theorem raw_supply (v : Tm Γ (Box d)) (x : Inputs d Γ) (e : Names Γ) :
    raw (supply v x) e k = feed (raw v e k) (fun i => raw (x i) e k) := by
  unfold feed
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [supply,ih,List.finRange_succ,List.foldl_cons,List.foldl_map]
    rfl

theorem raw_marks (x : Inputs d Γ) (t : Tm Γ C) (e : Names Γ) :
    raw (marksTm x t) e k = marks k (fun i => raw (x i) e k) (raw t e k) := by
  unfold marks
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [marksTm,testTm,raw,ih,List.finRange_succ,List.foldr_cons,List.foldr_map]
    rfl

def params (d k : Nat) : Fin d → Raw := fun i => name (k + i.val)

theorem raw_pack (f : Arena.Code.Body d Γ) (e : Names Γ) (k : Nat)
    (v : Nat → (Fin d → Raw) → Raw)
    (h : ∀ {Δ} (ρ : Ren Γ Δ) (x : Inputs d Δ) (u : Names Δ) (j : Nat),
      (∀ {b} (i : Var Γ b), u (ρ i) = e i) →
      raw (f ρ x) u j = v j (fun i => raw (x i) u j)) :
    raw (pack f) e k = Nat.repeat (lam C) d (v (k+d) (params d k)) := by
  induction d generalizing Γ k with
  | zero =>
    apply (h (fun i => i) Fin.elim0 e k (fun i => rfl)).trans
    exact congrArg (v k) (funext fun i => i.elim0)
  | succ d ih =>
    let g : Arena.Code.Body d (C :: Γ) := fun ρ x =>
      f (fun i => ρ (.vs i)) (Fin.cases (.var (ρ .vz)) x)
    have q := ih g (add (name k) e) (k+1) (fun j ys => v j (Fin.cases (name k) ys)) (by
      intro Δ ρ x u j a
      apply (h (fun i => ρ (.vs i)) (Fin.cases (.var (ρ .vz)) x)
        u j (fun i => a (.vs i))).trans
      apply congrArg (v j)
      funext i
      cases i using Fin.cases with
      | zero => exact a .vz
      | succ => rfl)
    have p : Fin.cases (name k) (params d (k+1)) = params (d+1) k := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        change name (k + 1 + i.val) = name (k + (i.val+1))
        exact congrArg name (by omega)
    rw [p,show k + 1 + d = k + (d+1) by omega] at q
    exact congrArg (lam C) q

def guardRaw (d k : Nat) (t : Raw) :=
  let z := params d k
  Nat.repeat (lam C) d (marks (k+d) z (app (closed cleanTm (k+d)) (feed t z)))

theorem raw_guard (t : Tm Γ (Box d)) (e : Names Γ) :
    raw (guardTm t) e k = guardRaw d k (raw t e (k+d)) := by
  apply raw_pack _ e k (fun j z => marks j z (app (closed cleanTm j) (feed (raw t e j) z)))
  intro Δ ρ x u j a
  rw [raw_marks,raw,raw_supply,raw_ren _ _ _ e a]
  rfl

end Matching.Adversary.Run.Print
