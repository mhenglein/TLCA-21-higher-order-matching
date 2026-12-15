import Restore

/-! Try the first ground argument of the right sort at each rigid
    symbol in the target. To rebuild, apply the target to the current
    ground result in every matching slot and to spares elsewhere.
    The checks in Restore decide whether this candidate suffices. -/
namespace Matching.Project

open Relabel Restore
variable {Γ : Ctx} {a b : Ty} {P : Problem} {k : Nat} {r : Bool}

def slot (Γ : Ctx) (d : Ty) (i : Nat) : Option (Tm (d :: Γ) (.atom i)) :=
  if h : d = .atom i then by subst d; exact some (.var .vz) else none

def select (Γ : Ctx) (a : Ty) (s : Option (Tm Γ (.atom a.result))) : Option (Tm Γ a) :=
  match a with
  | .atom _ => s
  | .arr d b =>
    let x := match s with
      | some u => some (ren (shift (a := d)) u)
      | none => slot Γ d b.result
    (select (d :: Γ) b x).map Tm.lam

def image (P : Problem) : Image := fun a n =>
  if (a,n) ∈ symbols P.rhs then (select [] a none).getD (.con n) else .con n

def argument (d : Ty) {i : Nat} (x : Tm Γ (.atom i)) : Tm Γ d :=
  if h : d = .atom i then h.symm ▸ x else spare Γ d

def plug {i : Nat} (x : Tm Γ (.atom i)) (a : Ty) (t : Tm Γ a) :
    Tm Γ (.atom a.result) :=
  match a with
  | .atom _ => t
  | .arr d b => plug x b (.app t (argument d x))

def lift (t : Tm [] b) {Γ : Ctx} (a : Ty) (v : Tm Γ a) : Tm Γ a :=
  match a with
  | .atom i =>
    if h : b.result = i then h ▸ plug v b (sub empty t) else v
  | .arr d c => .lam (lift t (Γ := d :: Γ) c (.app (ren shift v) (.var .vz)))

def rebuild (P : Problem) : Tm [] (P.result ⇒ P.result) :=
  .lam (lift P.rhs P.result (.var .vz))

def change (P : Problem) : Sub P.unknowns P.unknowns :=
  fun {a} x => lift P.rhs a (.var x)

def reduced (P : Problem) := act (image P) P

def accepts (P : Problem) := covered P (image P) (rebuild P) (change P)

theorem exact_test (e : accepts P = true) :
    Cellular.solve (reduced P) = true ↔ Solvable P :=
  decision e

/-- Collapse symbols not in the right side to test independence. -/
def mask (P : Problem) : Image := fun a n =>
  if (a,n) ∈ symbols P.rhs then .con n else spare [] a

def conflict (P : Problem) := Cellular.conflict (act (mask P) P)

theorem impossible (p : conflict P = true) : ¬ Solvable P :=
  fun s => Cellular.conflict_no p (forward (mask P) s)

def try? (P : Problem) (k : Nat) :=
  if conflict P then some false else attempt P (image P) (rebuild P) (change P) k

theorem result (e : try? P k = some r) : r = true ↔ Solvable P := by
  unfold try? at e
  split at e
  · next p => cases e; exact iff_of_false Bool.false_ne_true (impossible p)
  · exact sound e

def answer? (P : Problem) (k : Nat) :=
  match try? P k with
  | some b => some b
  | none => Cellular.test P k

theorem verdict (e : answer? P k = some r) : r = true ↔ Solvable P := by
  unfold answer? at e
  split at e
  · next m => cases e; exact result m
  · exact Cellular.result e

theorem keeps (e : try? P k = some r) : answer? P k = some r := by
  rw [answer?,e]

theorem retains (e : Cellular.test P k = some r) : answer? P k = some r := by
  unfold answer?
  split
  · next m => exact congrArg some (Bool.eq_iff_iff.mpr ((result m).trans (Cellular.result e).symm))
  · exact e

theorem stops (e : accepts P = true) (k : Nat) :
    ∃ b, answer? P k = some b ∧ (b = true ↔ Solvable P) := by
  by_cases m : conflict P = true
  · exact ⟨false,keeps (by rw [try?,ite_eq_left m]),iff_of_false Bool.false_ne_true (impossible m)⟩
  obtain ⟨b,h,z⟩ := total e k
  exact ⟨b,keeps (by rw [try?,ite_eq_right m]; exact h),z⟩

end Matching.Project
