import Absorb

/-! A certified contraction pass. A trial substitution removes an unused
    binder only when conversion confirms that weakening gives back the body.
    A successful rule stops descent into that application. -/
namespace Matching.Focus
variable {i : Nat} {Γ : Ctx} {a b c : Ty}

structure Change (i : Nat) (t : Tm Γ a) where
  out : Tm Γ a
  toNew : Compare i t out
  toOld : Compare i out t

def keep (i : Nat) (t : Tm Γ a) : Change i t :=
  ⟨t,fun _ _ ok => term ok t,fun _ _ ok => term ok t⟩

def pairUp {f : Tm Γ (a ⇒ b)} {t : Tm Γ a} (l : Change i f) (r : Change i t) :
    Change i (.app f t) where
  out := .app l.out r.out
  toNew := by
    intro w m ok e g z
    have h := l.toNew w m ok e g z
    rw [Rel] at h
    exact h _ _ (r.toNew w m ok e g z)
  toOld := by
    intro w m ok e g z
    have h := l.toOld w m ok e g z
    rw [Rel] at h
    exact h _ _ (r.toOld w m ok e g z)

def bindUp {t : Tm (a :: Γ) b} (p : Change i t) : Change i (.lam t) where
  out := .lam p.out
  toNew := by
    intro w m ok e g z
    rw [Rel]
    exact fun x y h => p.toNew w m ok _ _ (add z h)
  toOld := by
    intro w m ok e g z
    rw [Rel]
    exact fun x y h => p.toOld w m ok _ _ (add z h)

theorem repeated (k : Tm Γ (R b i)) (t : Tm (b :: Γ) (.atom i)) (x : Tm Γ (D b i))
    (h : Conv t (ren shift (.app k x))) (e : Assignment Tree Γ) :
    eval rigid e (.app k (.lam t)) =
      eval rigid e k (fun _ => eval rigid e k (eval rigid e x)) := by
  change eval rigid e k (fun u => eval rigid (extend u e) t) = _
  apply congrArg (show Obj (D b i) → Spine from eval rigid e k)
  funext u
  rw [h.semantic,eval_ren]
  rfl

def contract (k : Tm Γ (R b i)) (t : Tm (b :: Γ) (.atom i)) (x : Tm Γ (D b i))
    (h : Conv t (ren shift (.app k x))) : Change i (.app k (.lam t)) where
  out := .app k x
  toNew := by
    intro w m ok e g z
    subst i
    rw [repeated k t x h]
    exact (absorb _ _ _ _ (term ok k _ _ z) (term ok x _ _ z)).1
  toOld := by
    intro w m ok e g z
    subst i
    rw [repeated k t x h]
    exact (absorb _ _ _ _ (term ok k _ _ z) (term ok x _ _ z)).2

def extract (t : Tm (b :: Γ) (.atom i)) : Option (Tm Γ (D b i)) :=
  match t with
  | .app (a := a) _ x =>
    if p : a = D b i then some (sub (single (spare Γ b)) (p ▸ x)) else none
  | _ => none

def atLambda (k : Tm Γ (R b i)) (u : Tm Γ (D b i)) : Option (Change i (.app k u)) :=
  match u with
  | .lam t =>
    match extract t with
    | some x =>
      if h : check t (ren shift (.app k x)) then some (contract k t x (check_iff.mp h))
      else none
    | none => none
  | _ => none

def atApp (i : Nat) (f : Tm Γ (a ⇒ c)) (x : Tm Γ a) : Option (Change i (.app f x)) :=
  if m : c = .atom i then by
    subst c
    cases a with
    | atom => exact none
    | arr b z =>
      exact if h : z = .atom i then by subst z; exact atLambda f x else none
  else none

def simplify (i : Nat) : {Γ : Ctx} → {a : Ty} → (t : Tm Γ a) → Change i t
  | _, _, .var v => keep i (.var v)
  | _, _, .con r => keep i (.con r)
  | _, _, .lam t => bindUp (simplify i t)
  | _, _, .app f x =>
    match atApp i f x with
    | some p => p
    | none => pairUp (simplify i f) (simplify i x)

end Matching.Focus
