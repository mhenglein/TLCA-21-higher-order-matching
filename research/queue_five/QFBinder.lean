import QFSyntax

/-! # Syntax for four fields, the child lambdas and their calls -/

namespace Matching.Adversary.Five

variable {Γ Δ : Ctx} {a b : Ty}

abbrev Units (Γ : Ctx) := Un :: Un :: Un :: Un :: Γ
abbrev OneMore (Γ : Ctx) := Bi :: Units Γ
abbrev TwoMore (Γ : Ctx) := Bi :: OneMore Γ
abbrev Bundle (Γ : Ctx) := Slot → Piece Γ Un

abbrev bindVal (x : Value a) (e : Assignment Nats Γ) : Assignment Nats (a :: Γ) := extend x e

def added (e : Assignment Nats Γ) (p : Frame Nat) : Assignment Nats (Units Γ) :=
  bindVal (a := Un) (p .s) (bindVal (a := Un) (p .d) (bindVal (a := Un) (p .g)
    (bindVal (a := Un) (p .a) e)))

def jumps : Ren Γ (Units Γ) := fun i => .vs (.vs (.vs (.vs i)))
def acrossOne : Ren Γ (OneMore Γ) := fun i => .vs (jumps i)
def acrossTwo : Ren Γ (TwoMore Γ) := fun i => .vs (acrossOne i)

def bundle (Γ : Ctx) : Slot → Var (Units Γ) Un
  | .a => .vs (.vs (.vs .vz))
  | .g => .vs (.vs .vz)
  | .d => .vs .vz
  | .s => .vz

def bundleOne (Γ : Ctx) : Slot → Var (OneMore Γ) Un := fun i => .vs (bundle Γ i)
def bundleTwo (Γ : Ctx) : Slot → Var (TwoMore Γ) Un := fun i => .vs (bundleOne Γ i)

def bundleAt (e : Assignment Nats Γ) (u : Slot → Var Γ Un) : Frame Nat := fun j => e (u j)

theorem added_one (e : Assignment Nats Γ) (p : Frame Nat) (x : B Nat) :
    bundleAt (bindVal (a := Bi) x (added e p)) (bundleOne Γ) = p := by
  funext j
  cases j <;> rfl

theorem added_two (e : Assignment Nats Γ) (p : Frame Nat) (x y : B Nat) :
    bundleAt (bindVal (a := Bi) y (bindVal (a := Bi) x (added e p))) (bundleTwo Γ) = p := by
  funext j
  cases j <;> rfl

def varsAt (u : Slot → Var Γ Un) : Bundle Γ := fun i => vr (u i)

def fourLam (t : Piece (Units Γ) a) : Piece Γ (Four a) := absP (absP (absP (absP t)))
def oneLam (t : Piece (OneMore Γ) Gnd) : Piece Γ OneChild := fourLam (absP t)
def twoLam (t : Piece (TwoMore Γ) Gnd) : Piece Γ TwoChild := fourLam (absP (absP t))

def give (k : Piece Γ (Four a)) (u : Bundle Γ) : Piece Γ a :=
  ap (ap (ap (ap k (u .a)) (u .g)) (u .d)) (u .s)

theorem val_give (e : Assignment Nats Γ) (k : Piece Γ (Four a)) (u : Bundle Γ) :
    valP e (give k u) = invoke (valP e k) (fun i => valP e (u i)) := rfl

theorem val_oneLam (e : Assignment Nats Γ) (t : Piece (OneMore Γ) Gnd)
    (p : Frame Nat) (x : B Nat) :
    invoke (valP e (oneLam t)) p x = valP (bindVal (a := Bi) x (added e p)) t := rfl

theorem val_twoLam (e : Assignment Nats Γ) (t : Piece (TwoMore Γ) Gnd)
    (p : Frame Nat) (x y : B Nat) :
    invoke (valP e (twoLam t)) p x y =
      valP (bindVal (a := Bi) y (bindVal (a := Bi) x (added e p))) t := rfl

variable {M E : Type} {l : List (Port M E)}

def Shelf (l : List (Port M E)) (Γ : Ctx) :=
  ∀ p : Port M E, p ∈ l → Var Γ (portTy p)

def shelfShift (s : Shelf l Γ) (d : Ren Γ Δ) : Shelf l Δ := fun p e => d (s p e)

def Holds (s : Shelf l Γ) (e : Assignment Nats Γ) (o : Ops M E Nat) :=
  ∀ (p : Port M E) (h : p ∈ l), e (s p h) = assignment o p

theorem shelf_one {s : Shelf l Γ} {e : Assignment Nats Γ} {o : Ops M E Nat}
    (h : Holds s e o) (p : Frame Nat) (x : B Nat) :
    Holds (shelfShift s acrossOne) (bindVal (a := Bi) x (added e p)) o :=
  fun a h' => h a h'

theorem shelf_two {s : Shelf l Γ} {e : Assignment Nats Γ} {o : Ops M E Nat}
    (h : Holds s e o) (p : Frame Nat) (x y : B Nat) :
    Holds (shelfShift s acrossTwo) (bindVal (a := Bi) y (bindVal (a := Bi) x (added e p))) o :=
  fun a h' => h a h'

def label (s : Shelf l Γ) (p : Port M E) (h : p ∈ l) : Piece Γ (portTy p) :=
  vr (s p h) (widen (port_small _))

theorem val_label {s : Shelf l Γ} {e : Assignment Nats Γ} {o : Ops M E Nat}
    (h : Holds s e o) (a : Port M E) (m : a ∈ l) :
    valP e (label s a m) = assignment o a := h a m

end Matching.Adversary.Five
