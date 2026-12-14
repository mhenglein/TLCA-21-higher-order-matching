import AdvTable

/-! Compute a game cell on any pair of slots. An invalid lookup gives
the unit numeral. A valid one calls the stored answers in branch order. -/
namespace Matching.Adversary.Run.Print

open Source Run
open Arena Arena.Code Probe Arena.Paths
open Trim (C U A o)
open Powers (numeral)
open Run.Tree (node nil)
variable {I J X Y : Type} {s : I → Run.Tree} {d m n k : Nat} {Γ Δ : Ctx} {a b : Ty}
variable {f g t : I → Raw} {u v : I → Ty} {k' d' : I → Nat}
variable {c : I → Controller}
variable {x y : Channel (width c)} {u' : ∀ i, Both (width c i) → Raw}
open Colours (Hue)

def cellR (k : Nat) (z : Raw) (u : Both d → Raw) : Option (Bool → Both d) → Raw
  | none => unitR k
  | some f => app (u (f true)) (app (u (f false)) z)

theorem use_cell (l r z : Raw) (u : Both d → Raw) (p : Option (Bool → Both d)) :
    use (opsR k l r u) z (cell p) = cellR k z u p := by cases p <;> rfl

theorem bSome {z : I → Raw} (k : I → Nat) (p : ∀ i, Bool → Both (width c i))
    (b : Builds s z) (t : Table s (width c) u')
    (e : ∀ v, Builds s (fun i => pairCode (p i v))) :
    Builds s (fun i => cellR (k i) (z i) (u' i) (some (p i))) :=
  bApp (t id (Builds.input _) (fun i => p i true) (e true))
    (bApp (t id (Builds.input _) (fun i => p i false) (e false)) b)

def getR (m k : Nat) (z : Raw) (u : Both (m+9) → Raw) (f : Hue → Slot m) :
    Option Hue → Raw
  | none => unitR k
  | some a => cellR k z u (some (fun _ => (ghostSlot m,f a)))

theorem bGet {z : I → Raw} (h : Control s c) (k : Num s k') (b : Builds s z)
    (t : Table s (width c) u') (p : Pixel s y) (f : ∀ i, Hue → Slot (c i).size)
    (q : ∀ a, Num s (fun i => (f i a).val)) :
    Builds s (fun i => getR (c i).size (k' i) (z i) (u' i) (f i) (decodeHue (y i))) := by
  apply bHue h p (fun i => getR (c i).size (k' i) (z i) (u' i) (f i))
  intro v
  cases v with
  | none => exact bUnit k
  | some a =>
    exact bSome k' (fun i _ => (ghostSlot (c i).size,f i a)) b t
      (fun _ => (ghostPixel h).node (q a))

def stepR {α : Type} {m : Nat} (r : Queue.Representation α (m+5)) (g : Queue.Game α)
    (j : α) (a : Act) (y : Slot m) (k : Nat) (z : Raw) (u : Both (m+9) → Raw) : Raw :=
  match a with
  | .put b => cellR k z u (some (fun v =>
      (hueCode m (g.put j b v).1,stateCode r (g.put j b v).2)))
  | .get => getR m k z u (fun v => stateCode r (g.get j v)) (decodeHue y)

theorem stepR_if {α : Type} {m : Nat} (r : Queue.Representation α (m+5)) (g : Queue.Game α)
    {x' : Slot m} (j : α) (hj : ∀ h : x'.val < m+5, r.unpack ⟨x'.val,h⟩ = j)
    (a : Act) (y : Slot m) (k : Nat) (z : Raw) (u : Both (m+9) → Raw) :
    cellR k z u ((queueGame r g).next a x' y) =
      if x'.val < m+5 then stepR r g j a y k z u else unitR k := by
  by_cases e : x'.val < m+5
  · cases a with
    | put b => simp [queueGame,decodeState,e,hj,stepR]
    | get =>
      simp only [queueGame,decodeState,e,↓reduceDIte,hj,↓reduceIte,stepR]
      cases decodeHue y <;> rfl
  · cases a <;> simp [queueGame,decodeState,e,cellR]

end Matching.Adversary.Run.Print
