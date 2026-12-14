import AdvBuildMode

/-! Turn a mode and a colour into the code of a guarded register. -/
namespace Matching.Adversary.Run.Print

open Source Run
open Arena Arena.Code Probe Arena.Paths
open Trim (C U A o)
open Powers (numeral)
open Run.Tree (node nil)
variable {I J X Y : Type} {s : I → Run.Tree} {d m n k : Nat} {Γ Δ : Ctx} {a b : Ty}
variable {f g t : I → Raw} {u v : I → Ty} {k' d' : I → Nat}
variable {w : Modes d'} {x y : Channel d'}

def unitR (k : Nat) := closed (numeral 1) k
def multR (k : Nat) (v u : Raw) := app (app (closed Powers.mult k) v) u

def payload (m : Mode (Fin d)) (i : Fin d) (k : Nat) (u : Fin d → Raw) :=
  (List.finRange d).foldr (fun j t =>
    multR k (if Arena.Paths.bit m i j then u j else unitR k) t) (unitR k)

def tokenR (m : Mode (Fin d)) (i : Fin d) (k : Nat) : Raw :=
  guardRaw d k (Nat.repeat (lam C) d (payload m i (k+d+d) (params d (k+d))))

theorem raw_fold (u : X → Tm Γ C) (l : List X) (e : Names Γ) :
    raw (Arena.Code.fold Powers.join (numeral 1) u l) e k =
      l.foldr (fun i t => multR k (raw (u i) e k) t) (unitR k) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [Arena.Code.fold,Powers.join,raw,ih]
    rfl

theorem raw_token (m : Mode (Fin d)) (i : Fin d) (e : Names Γ) :
    raw (tokenTm m i) e k = tokenR m i k := by
  rw [tokenTm,raw_guard]
  apply congrArg (guardRaw d k)
  apply raw_pack _ e (k+d) (payload m i)
  intro Δ ρ z b j _
  rw [raw_fold]
  unfold payload
  congr 1
  funext v t
  by_cases h : Arena.Paths.bit m i v = true <;> simp [select,h] <;> rfl

theorem bUnit (k : Num s k') : Builds s (fun i => unitR (k' i)) :=
  bClosed (numeral 1) k

theorem bMult (k : Num s k') (l : Builds s f) (r : Builds s g) :
    Builds s (fun i => multR (k' i) (f i) (g i)) :=
  bApp (bApp (bClosed Powers.mult k) l) r

theorem bPayload {v : ∀ i, Fin (d' i) → Raw} (n : Num s d') (k : Num s k')
    (h : ModeOK s d' w) (a : Pixel s x) (p : Vector s d' v) :
    Builds s (fun i => payload (w i) (x i) (k' i) (v i)) := by
  let r := scanEnv s d'
  let base := fun j : Σ i, Raw × Fin (d' i) => j.1
  have z := Builds.input r
  have pos : Pixel r (d := fun j => d' j.1) (fun j => j.2.2) := z.right.right
  have check := (h.pull base z.left).bit_ok (a.pull base z.left) pos
  have time := k.pull base z.left
  have term := check.cond (coord p) (bUnit time)
  exact n.finRange.foldr (B := fun _ => Raw) (fun _ => id) (fun i => unitR (k' i))
    (fun i j t => multR (k' i) (if Arena.Paths.bit (w i) (x i) j then v i j else unitR (k' i)) t)
    (bUnit k) (bMult time term z.right.left)

theorem bToken (n : Num s d') (k : Num s k') (h : ModeOK s d' w) (a : Pixel s x) :
    Builds s (fun i => tokenR (w i) (x i) (k' i)) :=
  bGuard n k (bBoxRepeat n (bPayload n ((k.add n).add n) h a (bParams d' (k.add n))))

end Matching.Adversary.Run.Print
