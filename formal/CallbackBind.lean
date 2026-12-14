import CallbackSplice
import CompleteHeadNormalize

/-! Leading lambdas with identical domains. Their parameters
are numbered from the outside in. -/
namespace Matching.Callback

open CompleteHead (Clean)

def Block (a : Ty) : Nat → Ctx → Ctx
  | 0, Γ => Γ
  | m+1, Γ => Block a m (a :: Γ)

def raise (a : Ty) : (m : Nat) → Ren Γ (Block a m Γ)
  | 0 => fun x => x
  | m+1 => fun x => raise a m (.vs x)

def bound (a : Ty) : (m : Nat) → Vec m (Var (Block a m Γ) a)
  | 0 => Fin.elim0
  | m+1 => Fin.cases (raise a m .vz) (bound a m)

def closeBlock {a b : Ty} : (m : Nat) → Tm (Block a m Γ) b → Tm Γ (Iter a b m)
  | 0, t => t
  | m+1, t => .lam (closeBlock m t)

def pushAll {a : Ty} {Γ : Ctx} : {m : Nat} → Env Γ → Vec m (Point a) → Env (Block a m Γ)
  | 0, e, _ => e
  | _+1, e, v => pushAll (extendBy (v 0) e) (fun i => v i.succ)

variable {Γ Δ : Ctx} {a b : Ty} {m : Nat} {c : Bool} {A : Sig}

theorem raised (e : Env Γ) (v : Vec m (Point a)) (x : Var Γ b) :
    pushAll e v (raise a m x) = e x := by
  induction m generalizing Γ with
  | zero => rfl
  | succ m ih => rw [raise,pushAll,ih]; rfl

theorem at_bound (e : Env Γ) (v : Vec m (Point a)) (j : Fin m) :
    pushAll e v (bound a m j) = v j := by
  induction m generalizing Γ with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    cases j using Fin.cases with
    | zero => exact raised (extendBy (v 0) e) (fun j : Fin m => v j.succ) .vz
    | succ j => exact ih (extendBy (v 0) e) (fun j => v j.succ) j

theorem opened (e : Env Γ) (v : Vec m (Point a)) (t : Tm (Block a m Γ) b) :
    applyAll (a := a) (b := b) (value c e (closeBlock m t)) v =
      value c (pushAll e v) t := by
  induction m generalizing Γ with
  | zero => rfl
  | succ m ih =>
    exact (congrArg (fun f => applyAll (a := a) (b := b) f (fun j : Fin m => v j.succ))
      (value_lam (c := c) e (closeBlock (a := a) (Γ := a :: Γ) m t) (v 0))).trans
      (ih (extendBy (v 0) e) (fun j => v j.succ) t)

theorem clean_close {t : Tm (Block a m Γ) b} (u : Clean A true t) :
    Clean A true (closeBlock (a := a) (Γ := Γ) m t) := by
  induction m generalizing Γ with
  | zero => exact u
  | succ m ih => exact ih u

theorem clean_feed {f : Tm Γ (Iter a b m)} {v : Vec m (Tm Γ a)}
    (h : Clean A false f) (p : ∀ j, Clean A true (v j)) :
    Clean A false (feed f v) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    exact ih (f := .app f (v 0)) (v := fun j => v j.succ)
      ⟨⟨.inl rfl,h.1,(p 0).1⟩,h.2,(p 0).2⟩ (fun j => p j.succ)

end Matching.Callback
