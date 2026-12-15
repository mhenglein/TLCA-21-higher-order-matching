import Carried

/-! A rigid head pays separately for every argument. A change of
    result atom at an ordinary head costs at most k plus the largest
    block in a subtype of the original unknowns. -/
namespace Matching.StretchWidth
open Visibility Live

def bill (k : Nat) : Ty → Nat
  | .atom _ => 0
  | a ⇒ b => bill k b + (k + block a)

def price (k : Nat) : Tally.Price := fun l => bill k l.1

def ceiling : Ty → Nat
  | .atom _ => 0
  | a ⇒ b => max (block (a ⇒ b)) (max (ceiling a) (ceiling b))

variable {Γ : Ctx} {a b : Ty} {m : Mark} {r : Roles Γ} {k c : Nat} {q : Bool}

def Ready (r : Roles Γ) (c : Nat) :=
  ∀ {a} (x : Var Γ a), r x = false → ceiling a ≤ c

theorem block_le (a : Ty) : block a ≤ ceiling a := by
  cases a with
  | atom => exact Nat.le_refl _
  | arr => exact Nat.le_max_left _ _

theorem smaller (h : ceiling (a ⇒ b) ≤ c) : ceiling a ≤ c ∧ ceiling b ≤ c :=
  Nat.max_le.mp (Nat.max_le.mp h).2

theorem ready_more (p : Ready r c) (e : q = false → ceiling (a ⇒ b) ≤ c) :
    Ready (more (a := a) r q) c := by
  intro t x
  cases x with
  | vz => exact fun h => (smaller (e h)).1
  | vs x => exact p x

theorem ready_head {t : Tm Γ a} (l : Head t) (p : Ready r c) (ord : fixed r t = false) :
    ceiling a ≤ c := by
  induction t with
  | var x => exact p x ord
  | con => cases ord
  | lam => cases l
  | app f t ih _ =>
    cases l with
    | app hf _ => exact (smaller (ih hf p ord)).2

def credit (k : Nat) (r : Roles Γ) (t : Tm Γ a) := if fixed r t then bill k a else 0

def cost (k c : Nat) (r : Roles Γ) (q : Bool) (t : Tm Γ a) :=
  Tally.count (price k) r q t + AtomPath.changes a.result (code t) * (k + c)

theorem charge_left (k : Nat) {t : Tm Γ a} (l : Head t) (r : Roles Γ) :
    credit k r t ≤ Tally.charge (price k) r t := by
  induction t with
  | var | con => exact Nat.le_refl _
  | lam => cases l
  | app f t ih _ =>
    cases l with
    | app hf _ =>
      apply Nat.le_trans _ (ih hf r)
      cases e : fixed r f <;> simp [credit,fixed,bill,e]

theorem enough (k c : Nat) {t : Tm Γ a} (l : Head t) (r : Roles Γ) :
    credit k r t ≤ cost k c r false t :=
  Nat.le_trans (charge_left k l r)
    (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))

theorem sum (k : Nat) (r : Roles Γ) (q : Bool) (f : Tm Γ (a ⇒ b)) (t : Tm Γ a) :
    Tally.count (price k) r q (.app f t) = Tally.count (price k) r false f +
      Tally.count (price k) r (fixed r f) t := by
  simp only [Tally.count,Tally.below,Tally.charge,fixed,code,Tally.label]
  omega

theorem left (k c : Nat) (r : Roles Γ) (f : Tm Γ (a ⇒ b)) (t : Tm Γ a) :
    cost k c r false f ≤ cost k c r false (.app f t) ∧
    credit k r (.app f t) ≤ credit k r f := by
  constructor
  · unfold cost
    rw [sum,code,AtomPath.changes]
    exact Nat.add_le_add (Nat.le_add_right _ _) (Nat.mul_le_mul_right _ (Nat.le_max_left _ _))
  · cases e : fixed r f <;> simp [credit,fixed,bill,e]

theorem right {f : Tm Γ (a ⇒ b)} {t : Tm Γ a} (p : Ready r c)
    (h : Local k r q m (.app f t)) (l : Head f) :
    old (enter r m f) t + skip (enter r m f) a +
      cost k c r (fixed r f) t + credit k r (.app f t) ≤
    old m (.app f t) + cost k c r false (.app f t) := by
  have u := old_reset h
  have d := charge_left k l r
  have z := Nat.mul_le_mul_right (k+c)
    (Nat.le_max_right (AtomPath.changes b.result (code f))
      (AtomPath.gap b.result a.result + AtomPath.changes a.result (code t)))
  rw [Nat.add_mul] at z
  unfold cost
  rw [sum,code,AtomPath.changes]
  have due : credit k r f ≤ Tally.count (price k) r false f :=
    Nat.le_trans d (Nat.le_add_left _ _)
  cases e : fixed r f with
  | true =>
    simp only [enter,e,true_or,ite_true,skip,credit,fixed,bill] at due ⊢
    omega
  | false =>
    have sm := Nat.le_trans (block_le a) (smaller (ready_head l p e)).1
    by_cases eq : a.result = b.result
    · have y := old_right m f t
      simp only [enter,e,Bool.false_eq_true,eq,ne_eq,not_true_eq_false,or_self,
        ite_false,skip,credit,fixed] at z ⊢
      omega
    · have eq' : AtomPath.gap b.result a.result = 1 := ite_eq_right (Ne.symm eq)
      rw [eq',Nat.one_mul] at z
      rw [enter,ite_eq_left (Or.inr eq),eq']
      simp only [skip,credit,fixed,e,Bool.false_eq_true,ite_false]
      omega

end Matching.StretchWidth
