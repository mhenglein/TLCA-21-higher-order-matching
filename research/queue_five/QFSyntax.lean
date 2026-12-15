import QFPorts

/-! # Type and order checks, including temporary subterms -/

namespace Matching.Adversary.Five

def mono : Ty → Bool
  | .atom i => i == 0
  | .arr a b => mono a && mono b

theorem mono_iff (a : Ty) : mono a = true ↔ Arena.Pure a := by
  induction a with
  | atom => simp [mono,Arena.Pure]
  | arr a b l r => simp [mono,Arena.Pure,l,r]

abbrev Limit (n : Nat) (a : Ty) := mono a = true ∧ a.order ≤ n

variable {Γ Δ : Ctx} {a b : Ty} {M E : Type}

theorem widen (h : Limit 4 a) : Limit 5 a := ⟨h.1,Nat.le.step h.2⟩

theorem limit_arrow (ha : Limit 4 a) (hb : Limit 5 b) : Limit 5 (a ⇒ b) :=
  ⟨Bool.and_eq_true_iff.mpr ⟨ha.1,hb.1⟩,Nat.max_le.mpr ⟨Nat.succ_le_succ ha.2,hb.2⟩⟩

theorem port_small (p : Port M E) : Limit 4 (portTy p) := by cases p <;> rw [portTy] <;> decide

theorem unknown_limit (l : List (Port M E)) : Limit 5 (unknown l) := by
  induction l with
  | nil => rw [unknown]; decide
  | cons a l ih => exact limit_arrow (port_small a) ih

theorem unknown_order {l : List (Port M E)} {a : M} (h : Port.put a ∈ l) :
    (unknown l).order = 5 := by
  apply Nat.le_antisymm (unknown_limit l).2
  induction l with
  | nil => cases h
  | cons p l ih =>
    rcases List.mem_cons.mp h with rfl|e
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih e) (Nat.le_max_right _ _)

/-- Maximum over all subterms, including function and argument. -/
def peak : {Γ : Ctx} → {a : Ty} → Tm Γ a → Nat
  | _, a, .var _ | _, a, .con _ => a.order
  | _, a, .app f x => max a.order (max (peak f) (peak x))
  | _, .arr a b, .lam t => max (a ⇒ b).order (peak t)

def everyPure : {Γ : Ctx} → {a : Ty} → Tm Γ a → Prop
  | _, a, .var _ | _, a, .con _ => Arena.Pure a
  | _, a, .app f x => Arena.Pure a ∧ everyPure f ∧ everyPure x
  | _, .arr a b, .lam t => Arena.Pure (a ⇒ b) ∧ everyPure t

theorem type_peak (t : Tm Γ a) : a.order ≤ peak t := by
  cases t with
  | var | con => exact Nat.le_refl _
  | app | lam => exact Nat.le_max_left _ _

theorem app_peak (f : Tm Γ (a ⇒ b)) (x : Tm Γ a) :
    peak f ≤ peak (.app f x) :=
  Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)

theorem lam_peak (x : Tm (a :: Γ) b) : peak x ≤ peak (.lam x) :=
  Nat.le_max_right _ _

inductive Printed : {Γ : Ctx} → {a : Ty} → Tm Γ a → Prop where
  | var {Γ : Ctx} {a : Ty} (x : Var Γ a) (bound : Limit 5 a) : Printed (.var x)
  | lam {Γ : Ctx} {a b : Ty} {t : Tm (a :: Γ) b} (bound : Limit 4 a) (body : Printed t) : Printed (.lam t)
  | app {Γ : Ctx} {a b : Ty} {f : Tm Γ (a ⇒ b)} {x : Tm Γ a} (fn : Printed f) (arg : Printed x) : Printed (.app f x)

theorem Printed.limit {t : Tm Γ a} (h : Printed t) : Limit 5 a := by
  induction h with
  | var _ h => exact h
  | lam a _ ih => exact limit_arrow a ih
  | app _ _ pf _ => exact ⟨(Bool.and_eq_true_iff.mp pf.1).2,(Nat.max_le.mp pf.2).2⟩

theorem Printed.pure {t : Tm Γ a} (h : Printed t) : everyPure t := by
  induction h with
  | var _ p => exact (mono_iff _).mp p.1
  | lam a h ih => exact ⟨(mono_iff _).mp (limit_arrow a h.limit).1,ih⟩
  | app p q ih k => exact ⟨(mono_iff _).mp (Printed.app p q).limit.1,ih,k⟩

theorem Printed.bound {t : Tm Γ a} (h : Printed t) : peak t ≤ 5 := by
  induction h with
  | var _ h => exact h.2
  | lam a h ih => exact Nat.max_le.mpr ⟨(limit_arrow a h.limit).2,ih⟩
  | app p q ih k => exact Nat.max_le.mpr ⟨(Printed.app p q).limit.2,Nat.max_le.mpr ⟨ih,k⟩⟩

theorem Printed.no_constants {t : Tm Γ a} (h : Printed t) : symbols t = [] := by
  induction h with
  | var => rfl
  | lam _ _ ih => exact ih
  | app _ _ l r => simp [symbols,l,r]

theorem Printed.rename {t : Tm Γ a} (h : Printed t) (ρ : Ren Γ Δ) :
    Printed (ren ρ t) := by
  induction h generalizing Δ with
  | var x b => exact .var _ b
  | lam b _ ih => exact .lam b (ih _)
  | app _ _ l r => exact .app (l _) (r _)

/-- Terms bundled with the invariant. Only variables, applications
and abstractions are needed in the generated instance. -/
structure Piece (Γ : Ctx) (a : Ty) where
  term : Tm Γ a
  ok : Printed term

def vr (x : Var Γ a) (h : Limit 5 a := by decide) : Piece Γ a :=
  ⟨.var x,.var x h⟩

def absP (t : Piece (a :: Γ) b) (h : Limit 4 a := by decide) : Piece Γ (a ⇒ b) :=
  ⟨.lam t.term,.lam h t.ok⟩

def ap (f : Piece Γ (a ⇒ b)) (x : Piece Γ a) : Piece Γ b :=
  ⟨.app f.term x.term,.app f.ok x.ok⟩

def wk (t : Piece Γ a) : Piece (b :: Γ) a :=
  ⟨ren shift t.term,t.ok.rename shift⟩

def nilRen : Ren [] Γ := fun x => nomatch x

def liftP (t : Piece [] a) : Piece Γ a :=
  ⟨ren nilRen t.term,t.ok.rename nilRen⟩

def valP (e : Assignment Nats Γ) (t : Piece Γ a) : Value a := eval failAt e t.term

theorem val_ap (e : Assignment Nats Γ) (f : Piece Γ (a ⇒ b)) (x : Piece Γ a) :
    valP e (ap f x) = valP e f (valP e x) := rfl

theorem val_wk (e : Assignment Nats Γ) (x : Value b) (t : Piece Γ a) :
    valP (extend x e) (wk (b := b) t) = valP e t := eval_ren _ _ _ _

theorem val_lift (e : Assignment Nats Γ) (t : Piece [] a) :
    valP e (liftP t) = valP blank t := by
  unfold valP liftP
  rw [eval_ren]
  congr 1
  funext _ j
  cases j

end Matching.Adversary.Five
