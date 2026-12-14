import StretchAlter

namespace Matching.StretchOps

open Callback (O D K H G Iter Vec Block feed raise closeBlock)
open Visibility

def enterBlock {a : Ty} {Γ : Ctx} : {m : Nat} →
    Assignment Tree Γ → Vec m (Obj a) → Assignment Tree (Block a m Γ)
  | 0, e, _ => e
  | _+1, e, v => enterBlock (extend (v 0) e) (fun j => v j.succ)

variable {Γ Δ : Ctx} {a b : Ty} {m i : Nat}

theorem eval_feed (e : Assignment Tree Γ) (f : Tm Γ (Iter a b m))
    (v : Vec m (Tm Γ a)) :
    eval rigid e (feed f v) =
      pour (a := a) (b := b) (eval rigid e f) (fun j => eval rigid e (v j)) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [feed,pour,ih];rfl

theorem eval_close (e : Assignment Tree Γ) (v : Vec m (Obj a)) (t : Tm (Block a m Γ) b) :
    pour (a := a) (b := b) (eval rigid e (closeBlock m t)) v =
      eval rigid (enterBlock e v) t := by
  induction m generalizing Γ with
  | zero => rfl
  | succ m ih =>
    exact ih (extend (v 0) e) (fun j => v j.succ) t

theorem eval_outer (e : Assignment Tree Γ) (v : Vec m (Obj a)) (x : Var Γ b) :
    eval rigid (enterBlock e v) (.var (raise a m x)) = e x := by
  induction m generalizing Γ with
  | zero => rfl
  | succ m ih => exact ih (extend (v 0) e) (fun j => v j.succ) (.vs x)

theorem eval_inner (e : Assignment Tree Γ) (v : Vec m (Obj a)) (j : Fin m) :
    eval rigid (enterBlock e v) (.var (Callback.bound a m j)) = v j := by
  induction m generalizing Γ with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    cases j using Fin.cases with
    | zero => exact eval_outer (extend (v 0) e) (fun j : Fin m => v j.succ) .vz
    | succ j => exact ih (extend (v 0) e) (fun j => v j.succ) j

theorem eval_lift (e : Assignment Tree Γ) (t : Tm Γ a) (x : Obj b) :
    eval rigid (extend x e) (ren shift t) = eval rigid e t := by
  rw [eval_ren];rfl

theorem converted {t u : Tm Γ a}
    (h : ∀ e : Assignment Tree Γ, eval rigid e t = eval rigid e u) : Conv t u := by
  apply conv_iff.mpr
  rw [nf,nf,h]

end Matching.StretchOps
