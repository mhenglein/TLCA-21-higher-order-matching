import TraceCutMix

/-! Evaluate a divider twice. On a diagonal both copies choose
the same side. Mixing the two copies independently can destroy
that agreement. -/
namespace Matching.TraceCut

open Cellular (Env run off raw)
open Choice (left right)

variable {Γ Δ : Ctx} {i : Nat}

def feedGate (g : Gate Γ i) (ρ : Ren Γ Δ) (x y : Tm Δ (.atom i)) :=
  sub (push x (push y (Live.asSub ρ))) g

theorem fed (g : Gate Γ i) (p : Trial Γ) (ρ : Ren Γ Δ)
    (e : Env Δ) (m : ∀ {b} (j : Var Γ b), e (ρ j) = p.light j)
    (x y : Tm Δ (.atom i)) {b : Bool}
    (r : run x e = b) (s : run y e = (!b)) :
    run (feedGate g ρ x y) e = run g (lamp p i b) := by
  unfold feedGate run
  rw [eval_sub]
  congr 1
  funext c j
  cases j with
  | vz => exact r
  | vs j =>
    cases j with
    | vz => exact s
    | vs j => exact congrArg Subtype.val (m j)

def zipEnv : {Γ : Ctx} → Env Γ → Env Δ → Env (Γ ++ Δ)
  | [], _, e => e
  | _ :: _, d, e => fun x => match x with
    | .vz => d .vz
    | .vs j => zipEnv (fun k => d (.vs k)) e j

theorem zip_left (d : Env Γ) (e : Env Δ) {a : Ty} (j : Var Γ a) :
    zipEnv d e (left Δ j) = d j := by
  induction j with
  | vz => rfl
  | vs j ih => exact ih (fun k => d (.vs k))

theorem zip_right (d : Env Γ) (e : Env Δ) {a : Ty} (j : Var Δ a) :
    zipEnv d e (right Γ j) = e j := by
  induction Γ with
  | nil => rfl
  | cons _ _ ih => exact ih (fun k => d (.vs k))

theorem either_side {a : Ty} (j : Var (Γ ++ Δ) a) :
    (∃ x : Var Γ a, j = left Δ x) ∨ (∃ y : Var Δ a, j = right Γ y) := by
  induction Γ with
  | nil => exact .inr ⟨j,rfl⟩
  | cons _ _ ih =>
    cases j with
    | vz => exact .inl ⟨.vz,rfl⟩
    | vs j =>
      rcases ih j with ⟨x,rfl⟩ | ⟨x,rfl⟩
      · exact .inl ⟨.vs x,rfl⟩
      · exact .inr ⟨x,rfl⟩

abbrev Twins (Γ : Ctx) (i : Nat) := Ty.atom i :: (Γ ++ Γ)

def duo (i : Nat) (p q : Trial Γ) : Env (Twins Γ i) :=
  Cellular.add (a := .atom i) ⟨true,.bit _ _⟩ (zipEnv p.light q.light)

theorem crossed {ps : List (Trial Γ)} {p q : Trial Γ} (r : p ∈ ps) (s : q ∈ ps) :
    Mixed ps (fun u => duo i u u) (duo i p q) := by
  intro _ j
  cases j with
  | vz => exact .inl (fun _ _ => rfl)
  | vs j =>
    rcases either_side j with ⟨x,rfl⟩ | ⟨x,rfl⟩
    · exact .inr ⟨x,p,r,zip_left _ _ _,fun _ _ => zip_left _ _ _⟩
    · exact .inr ⟨x,q,s,zip_right _ _ _,fun _ _ => zip_right _ _ _⟩

end Matching.TraceCut
