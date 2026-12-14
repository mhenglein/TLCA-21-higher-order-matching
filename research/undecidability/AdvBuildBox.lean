import AdvQuoteBox

/-! Supply and bind a computed number of arguments. A single
program for one computed index suffices for a whole vector. -/
namespace Matching.Adversary.Run.Print

open Source Run
open Arena Arena.Code Probe Arena.Paths
open Trim (C U A o)
open Powers (numeral)
open Run.Tree (node nil)
variable {I J X Y : Type} {s : I → Run.Tree} {d m n k : Nat} {Γ Δ : Ctx} {a b : Ty}
variable {f g t : I → Raw} {u v : I → Ty} {k' d' : I → Nat}

abbrev lookupEnv (s : I → Raw) (d : I → Nat) :=
  mapInput s (fun i (j : Fin (d i)) => num j.val)

abbrev Vector (s : I → Raw) (d : I → Nat) (x : ∀ i, Fin (d i) → Raw) :=
  Builds (lookupEnv s d) (fun j => x j.1 j.2)

def scanEnv (s : I → Raw) (d : I → Nat) :=
  foldInput s (fun i (j : Fin (d i)) => num j.val) (fun _ => id)

theorem coord {x : ∀ i, Fin (d' i) → Raw} (l : Vector s d' x) :
    Builds (scanEnv s d') (fun j => x j.1 j.2.2) :=
  l.along (fun j : Σ i, Raw × Fin (d' i) => ⟨j.1,j.2.2⟩)
    ((Builds.input (scanEnv s d')).left.node (Builds.input (scanEnv s d')).right.right)

theorem bFeed {x : ∀ i, Fin (d' i) → Raw}
    (n : Num s d') (b : Builds s f) (a : Vector s d' x) :
    Builds s (fun i => feed (f i) (x i)) := by
  have src := Builds.input (scanEnv s d')
  exact n.finRange.foldl (B := fun _ => Raw) (fun _ => id) f
    (fun i h j => app h (x i j)) b (bApp src.right.left (coord a))

theorem bMarks {x : ∀ i, Fin (d' i) → Raw} (n : Num s d') (j : Num s k')
    (b : Builds s f) (a : Vector s d' x) :
    Builds s (fun i => marks (k' i) (x i) (f i)) := by
  have src := Builds.input (scanEnv s d')
  have k := j.along (fun m : Σ i, Raw × Fin (d' i) => m.1) src.left
  exact n.finRange.foldr (B := fun _ => Raw) (fun _ => id) f
    (fun i v r => app (app (closed (watchTm 3) (k' i)) (x i v)) r)
    b (bApp (bApp (bClosed (watchTm 3) k) (coord a)) src.right.left)

theorem bParams (d' : I → Nat) (k : Num s k') :
    Vector s d' (fun i => params (d' i) (k' i)) := by
  let e := lookupEnv s d'
  have atIndex : Num e (fun j => j.2.val) := (Builds.input e).right
  have first : Num e (fun j => k' j.1) := k.along (fun j : Σ i, Fin (d' i) => j.1) (Builds.input e).left
  exact bName (first.add atIndex)

theorem bGuard (n : Num s d') (k : Num s k') (b : Builds s f) :
    Builds s (fun i => guardRaw (d' i) (k' i) (f i)) := by
  have x := bParams d' k
  exact bBoxRepeat n (bMarks n (k.add n) (bApp (bClosed cleanTm (k.add n)) (bFeed n b x)) x)

end Matching.Adversary.Run.Print
