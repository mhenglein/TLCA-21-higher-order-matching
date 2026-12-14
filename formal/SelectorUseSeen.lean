import SelectorUseLeaf

namespace Matching.SelectorUse

open Profile (Mask Keeps full)
open Visit (size positive both_sizes)

/-- At the first enclosing call, remember which of its children
is being visited. None inside some denotes a different atom. -/
abbrev Seen (Γ : Ctx) := ∀ {a}, Var Γ a → Option (Option (Pick a))

def clear : Seen Γ := fun _ => none

def lift (s : Seen Γ) : Seen (a :: Γ)
  | _, .vz => none
  | _, .vs x => s x

def put {V : Ty → Type} (f : ∀ {a}, Var Γ a → V a) (x : Var Γ a) (v : V a) :
    ∀ {b}, Var Γ b → V b :=
  fun {b} y => if p : a = b ∧ x.level = y.level then p.1 ▸ v else f y

def mark (s : Seen Γ) (x : Var Γ a) (p : Option (Pick a)) : Seen Γ :=
  put (V := fun b => Option (Option (Pick b))) s x (some p)

def freeze (e : Env Γ Δ) (x : Var Γ a) (t : Tm Δ a) : Env Γ Δ :=
  fun m => put (V := Tm Δ) (e m) x t

def gate (j : Nat) (p : Option (Pick a)) (v : Family Γ a) : Family Γ a :=
  fun m => if m j then v m else value Γ p

structure Ready (s : Seen Γ) (e : Env Γ Δ) : Prop where
  all : ∀ {a} (x : Var Γ a), Safe 1 a (fun m => e m x)
  openAt : ∀ {a} (x : Var Γ a) (p : Option (Pick a)), s x = some p →
    ∀ j, Safe 1 a (gate j p (fun m => e m x))

variable {Γ Δ Ξ : Ctx} {a b : Ty} {s : Seen Γ} {e : Env Γ Δ}
  {x : Var Γ a} {t : Tm Δ a}

theorem Ready.under (h : Ready s e) {v : Family Ξ a} (ρ : Ren Δ Ξ) (p : Safe 1 a v) :
    Ready (Γ := a :: Γ) (lift s) (Δ := Ξ)
      (fun m => push (v m) (fun x => ren ρ (e m x))) := by
  constructor
  · intro b y
    cases y with
    | vz => exact p
    | vs z => exact (h.all z).weaken ρ
  · intro b y u k j
    cases y with
    | vz => contradiction
    | vs z =>
      apply ((h.openAt z u k j).weaken ρ).change
      intro m
      simp only [gate]
      split
      · exact .refl _
      · rw [ren_value]
        exact .refl _

end Matching.SelectorUse
