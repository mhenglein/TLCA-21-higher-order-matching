import StretchCone

namespace Matching.StretchOps

open Callback (O D K H G Iter Vec Block feed raise closeBlock)
open Visibility
open TraceCut (Fits)
open Callback (PartialFit)

variable {Γ Δ : Ctx} {n i r m : Nat}

def widen (w : Tm Γ (K i)) (r : Nat) : Tm Γ (Multi i r) :=
  .lam (.app (ren shift w) (diagonal .vz))

theorem eval_widen (w : Tm Γ (K i)) (e : Assignment Tree Γ) (r : Nat) :
    eval rigid e (widen w r) = (fun b => eval rigid e w (fun z => runG (i := i) b (fun _ => z))) := by
  funext b
  rw [widen,eval]
  dsimp only
  rw [eval,eval_lift]
  apply congrArg (eval rigid e w)
  funext z
  exact eval_duplicate (extend z (extend b e)) (.vs .vz) (.var .vz)

theorem diagonal_body (t : Tm (D i :: Γ) (O i)) (r : Nat) :
    Conv (widen (.lam t) (r+1)) (.lam (sub (diagonals i r Γ) t)) := by
  apply converted
  intro e
  funext b
  rw [eval_widen,eval]
  dsimp only
  rw (config := { transparency := .default }) [eval]
  dsimp only
  rw (config := { transparency := .default }) [eval_sub]
  congr 1
  funext _ x
  cases x with
  | vz =>
    funext z
    exact (eval_duplicate (extend z (extend b e)) (.vs .vz) (.var .vz)).symm
  | vs j => rfl

theorem widen_fit {w : Tm Γ (K i)} (r : Nat) (h : Fits n w) :
    ∃ u, Conv (widen w (r+1)) u ∧ Fits n u := by
  obtain ⟨l,q⟩ := h
  cases l with
  | @lam _ _ _ t l =>
    obtain ⟨u,g,v,s⟩ := (spread t (diagonals_ok _ r _) ((Bool.and_eq_true _ _).mp q).2).1 l
    have z := lambda_refs (t := t) (u := u) rfl s
    exact ⟨_,(diagonal_body _ _).trans (.lam g),.lam v.1,(Bool.and_eq_true _ _).mpr
      ⟨decide_eq_true (Nat.le_trans (narrower z) (Live.root q)),v.2⟩⟩

theorem lift_unary (y : Var Γ (Signal i r m)) (ρ : Ren Γ Δ) (x : Vec m (Tm Δ (K i))) :
    Conv (feed (ren ρ (unary y)) x)
      (feed (.var (ρ y)) (fun j => widen (x j) r)) := by
  apply converted
  intro e
  rw (config := { transparency := .default })
    [eval_feed,eval_ren,eval_unary,collapsed,poured,eval_feed]
  apply congrArg (play (i := i) (r := r) (m := m) (e (ρ y)))
  exact funext (fun j => (eval_widen (x j) e r).symm)

theorem partial_all {a b : Ty} {f : Tm Γ (Iter a b m)} (p : PartialFit n f)
    (v : Vec m (Tm Γ a)) (q : ∀ j, ∃ u, Conv (v j) u ∧ Fits n u) :
    PartialFit n (feed f v) := by
  induction m with
  | zero => exact p
  | succ m ih =>
    obtain ⟨u,e,h⟩ := q 0
    exact ih (f := .app f (v 0)) ((p u h).congr (.app (.refl _) e))
      (fun j => v j.succ) (fun j => q _)

theorem Plug.thin (y : Var Γ (Signal i (r+1) m)) : Plug (unary y) := by
  intro Δ ρ n h
  apply partial_feed (a := K i) (b := O i)
  intro v q
  have f := Plug.direct y ρ h
  exact (partial_all f _ (fun j => widen_fit r (q j))).congr (lift_unary _ _ _)

end Matching.StretchOps
