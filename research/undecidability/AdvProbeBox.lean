import AdvProbeRead

/-! A box takes a fixed finite list of Church arguments. Extracting
all arguments at once gives equivalent tests under reindexing. -/
namespace Matching.Adversary.Probe

open Trim
open Powers (Model dark Counts nil offset Tape count power)
open Trace (Base)
open Arena (Data Language Row)
variable {R I J D : Type} {G : Gates R} {a b : Ty} {n d : Nat} {Γ Δ : Ctx}

def Box : Nat → Ty
  | 0 => C
  | k+1 => C ⇒ Box k

abbrev VectorC (d : Nat) := Fin d → Model C

def offer : {d : Nat} → Model (Box d) → VectorC d → Model C
  | 0, h, _ => h
  | _+1, h, x => offer (h (x 0)) (fun i => x i.succ)

def curry : (d : Nat) → (VectorC d → Model C) → Model (Box d)
  | 0, f => f Fin.elim0
  | k+1, f => fun x => curry k (fun v => f (Fin.cases x v))

theorem offer_curry (h : VectorC d → Model C) (x : VectorC d) :
    offer (curry d h) x = h x := by
  induction d with
  | zero =>
    exact congrArg h (funext fun i => i.elim0)
  | succ k ih =>
    apply (ih (fun v => h (Fin.cases (x 0) v)) (fun i => x i.succ)).trans
    exact congrArg h (funext fun i => by cases i using Fin.cases <;> rfl)

theorem safe_offer {h : Family R I (Box d)} (a : Safe G (Box d) h)
    (x : Fin d → Family R I C) (p : ∀ i, Safe G C (x i)) :
    Safe G C (fun z t => offer (h z t) (fun i => x i z t)) := by
  induction d with
  | zero => exact a
  | succ k ih =>
    have b : Safe G (C ⇒ Box k) h := a
    exact ih (b.app (p 0)) (fun i => x i.succ) (fun _ => p _)

theorem good_box {h : Family R I (Box d)}
    (p : ∀ (ρ : Nat → Nat) (x : Fin d → Family R I C), (∀ i, Safe G C (x i)) →
      Good G C (fun z t => offer (h z (t ∘ ρ)) (fun i => x i z t))) :
    Good G (Box d) h := by
  induction d with
  | zero => exact p id Fin.elim0 (fun i => i.elim0)
  | succ k ih =>
    intro ρ u l g
    apply ih
    intro τ x b
    have q : Safe G C u := ⟨l,g⟩
    let y := Fin.cases (motive := fun _ : Fin (k+1) => Family R I C) (fun z t => u z (t ∘ τ)) x
    have r (i) : Safe G C (y i) := by
      cases i using Fin.cases with
      | zero => exact q.rename τ
      | succ j => exact b j
    exact p (τ ∘ ρ) y r

def counts (x : I → Pos) : I → Model C := fun i => count (x i).val

def ValueAt (v : R → Model (Box d)) (r : R) (x : Fin d → Pos) := offer (v r) (counts x)

def Failed (v : R → Model (Box d)) := ∀ r x y, ValueAt v r x id y = none
def Zeroed (v : R → Model (Box d)) := ∀ r x, ValueAt v r x = count 0
def Positive (v : R → Model (Box d)) (f : Formula R (Fin d)) :=
  ∀ r x, ∃ y : Pos, ValueAt v r x = count y.val ∧ grade y = f r (grades x)

def View (G : Gates R) (v : R → Model (Box d)) :=
  Failed v ∨ Zeroed v ∨ ∃ f, Circuit G f ∧ Positive v f

theorem closed_offer {h : Model (Box d)} (p : closed (Box d) h) (x : Fin d → Pos) :
    closed C (offer h (counts x)) := by
  induction d with
  | zero => exact p
  | succ k ih =>
    have q : closed (C ⇒ Box k) h := p
    exact ih (realizes.app q (count_closed (x 0).val)) (fun i => x i.succ)

end Matching.Adversary.Probe
