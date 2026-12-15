import TraceCutSites

/-! Stop on a given set of labels. Compare the first one
encountered with j. The resulting term is a binary gate. -/
namespace Matching.TraceCut

open Cellular (Bits V zero off raw)

variable {Γ : Ctx} {i : Nat} {a : Ty} {S : Nat → Bool} {j k : Nat} {b : Bool}

def Scans (f : List Nat → Bool) : (a : Ty) → Tape a → V a → Prop
  | .atom _, w, q => q = f w
  | .arr a b, g, u => ∀ x y, Scans f a x y → Scans f b (g x) (u y)

theorem quiet_zero {f : List Nat → Bool} (h : f [] = false) (a : Ty) :
    Scans f a (quiet a) (zero a) := by
  induction a with
  | atom => exact h.symm
  | arr _ _ _ ih => exact fun _ _ _ => ih

theorem scan {f : List Nat → Bool} (z : f [] = false)
    (t : Tm Γ a) (e : Assignment Word Γ) (d : Assignment Bits Γ)
    (h : ∀ {b} (j : Var Γ b), Scans f b (e j) (d j)) :
    Scans f a (eval mute e t) (eval off d t) := by
  induction t with
  | var j => exact h j
  | con => exact quiet_zero z _
  | app _ _ l r =>
    have q := l e d h
    rw [Scans] at q
    exact q _ _ (r e d h)
  | lam _ ih =>
    intro x y q
    apply ih (extend x e) (extend y d)
    intro _ j
    cases j with
    | vz => exact q
    | vs j => exact h j

def checkFirst (S : Nat → Bool) (j : Nat) (b : Bool) (w : List Nat) : Bool :=
  match w.find? S with
  | none => false
  | some k => (k == j) == b

def step (S : Nat → Bool) (j : Nat) : {a : Ty} → Key i Γ a → Tm (Pair Γ i) a
  | _, .ordinary x => .var (.vs (.vs x))
  | _, .tag k =>
    if S k then
      if k == j then .lam (.var (.vs .vz)) else .lam (.var (.vs (.vs .vz)))
    else .lam (.var .vz)

def gate (t : Marked Γ i) (S : Nat → Bool) (j : Nat) : Gate Γ i :=
  sub (fun x => step S j (t.key x)) t.body

theorem scan_key (p : Trial Γ) (r : Key i Γ a) :
    Scans (checkFirst S j b) a (read p r) (Cellular.run (step S j r) (lamp p i b)) := by
  cases r with
  | ordinary x =>
    have z : checkFirst S j b [] = false := rfl
    exact scan z (p.give x) silent (raw dark) (fun _ => quiet_zero z _)
  | tag k =>
    intro w y h
    change List Nat at w
    change Bool at y
    change y = checkFirst S j b w at h
    by_cases l : S k = true
    · by_cases e : (k == j) = true
      · rw [step,ite_eq_left l,ite_eq_left e]
        change b = checkFirst S j b (k :: w)
        rw [checkFirst,List.find?_cons_of_pos l]
        cases b <;> simp [e]
      · rw [step,ite_eq_left l,ite_eq_right e]
        change (!b) = checkFirst S j b (k :: w)
        rw [checkFirst,List.find?_cons_of_pos l]
        cases b <;> simp_all
    · rw [step,ite_eq_right l]
      change y = checkFirst S j b (k :: w)
      rw [h]
      unfold checkFirst
      rw [List.find?_cons_of_neg l]

theorem takes {t : Marked Γ i} {p : Trial Γ} (j : Nat)
    (e : (visits p t).find? S = some k) :
    Takes (gate t S j) p (k == j) := by
  unfold Takes Cellular.run gate
  rw [eval_sub]
  have q := scan (f := checkFirst S j (k == j)) rfl t.body
    (fun x => read p (t.key x))
    (fun x => Cellular.run (step S j (t.key x)) (lamp p i (k == j)))
    (fun x => scan_key p (t.key x))
  refine Eq.trans (show _ = checkFirst S j (k == j) (visits p t) from q) ?_
  simp [checkFirst,e]
  rfl

end Matching.TraceCut
