import AdvQuoteWalk

/-! Ordered pairs of colours, with exact left-to-right numbering. -/
namespace Matching.Adversary.Run.Print

open Source Run
open Arena Arena.Code Probe Arena.Paths
open Trim (C U A o)
open Powers (numeral)
open Run.Tree (node nil)
variable {I J X Y : Type} {s : I → Run.Tree} {d m n k : Nat} {Γ Δ : Ctx} {a b : Ty}
variable {f g t : I → Raw} {u v : I → Ty} {k' d' : I → Nat}
variable {w : Modes d'} {x y : Channel d'}

def pairCode (p : Both d) := node (num p.1.val) (num p.2.val)
def indexCode (p : Both d × Nat) := node (pairCode p.1) (num p.2)

abbrev Pairs (s : I → Raw) (d : I → Nat) (l : ∀ i, List (Both (d i))) :=
  Series s (fun _ => pairCode) l

abbrev Indexed (s : I → Raw) (d : I → Nat) (l : ∀ i, List (Both (d i) × Nat)) :=
  Series s (fun _ => indexCode) l

theorem bPair (a : Pixel s x) (b : Pixel s y) :
    Builds s (fun i => pairCode (x i,y i)) := a.node b

theorem bPairs (n : Num s d') :
    Pairs s d' (fun i => (List.finRange (d' i)).flatMap
      fun a => (List.finRange (d' i)).map fun b => (a,b)) := by
  apply n.finRange.flatMap
  let r := lookupEnv s d'
  have h := Builds.input r
  apply (n.finRange.pull (fun j : Σ i, Fin (d' i) => j.1) h.left).map
  have src := Builds.input (lookupEnv r (fun j => d' j.1))
  exact src.left.right.node src.right

theorem bIndexed {l : ∀ i, List (Both (d' i))} (a : Pairs s d' l) (h : Num s k') :
    Indexed s d' (fun i => (l i).zipIdx (k' i)) := by
  have b : Series s (fun _ => num) (fun i => List.range' (k' i) (l i).length) := by
    have q := a.length.range.map (fun _ => num) (fun i x => k' i + x) (by
      let r := mapInput s (fun _ => num)
      have src := Builds.input r
      have idx : Num r (fun j => j.2) := src.right
      exact (h.pull (fun j : Σ _ : I, Nat => j.1) src.left).add idx)
    exact q.congr fun i => by simp only [List.range'_eq_map_range]
  exact (a.zip b (fun i => by simp)).congr fun i => by simp only [List.zipIdx_eq_zip_range']; rfl

theorem pairEq {x y : ∀ i, Both (d' i)}
    (a : Builds s (fun i => pairCode (x i))) (b : Builds s (fun i => pairCode (y i))) :
    Bit s (fun i => decide (x i = y i)) := by
  have l := pixel_eq (a := fun i => (x i).1) (b := fun i => (y i).1) a.left b.left
  have r := pixel_eq (a := fun i => (x i).2) (b := fun i => (y i).2) a.right b.right
  exact (l.and r).congr (fun i => by simp [Prod.ext_iff])

abbrev Table (s : I → Raw) (d : I → Nat) (u : ∀ i, Both (d i) → Raw) :=
  ∀ {J : Type} {t : J → Raw} (r : J → I), Builds t (fun j => s (r j)) →
    ∀ (p : ∀ j, Both (d (r j))), Builds t (fun j => pairCode (p j)) →
      Builds t (fun j => u (r j) (p j))

theorem bSaved {l : ∀ i, List (Both (d' i) × Nat)} (a : Indexed s d' l) (h : Num s k') :
    Table s d' (fun i j => savesR (fun _ => identityR) (l i) j (k' i)) := by
  intro J t r env p entry
  let z := foldInput t (fun j (p : Both (d' (r j)) × Nat) => indexCode p) (fun _ => @id Raw)
  have src := Builds.input z
  let base := fun v : Σ j, Raw × (Both (d' (r j)) × Nat) => v.1
  have test := pairEq (x := fun v => p (base v)) (y := fun v => v.2.2.1)
    (entry.along base src.left) src.right.right.left
  have level : Num z (fun v => v.2.2.2) := src.right.right.right
  apply (a.pull r env).foldl (B := fun _ => Raw) (fun _ => id)
    (fun j => identityR (k' (r j)))
    (fun j v z => if p j = z.1 then name z.2 else v) (bBind C (bName (h.pull r env)))
  exact (test.cond (bName level) src.right.left).congr (fun i => by simp [base])

end Matching.Adversary.Run.Print
