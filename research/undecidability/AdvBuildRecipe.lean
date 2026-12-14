import AdvBuildGame

/-! Two folds over the child table and two tests on an input vector. -/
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

theorem tablePull (t : Table s (width c) u') {e : J → Raw} (r : J → I)
    (h : Builds e (fun j => s (r j))) :
    Table e (width (fun j => c (r j))) (fun j => u' (r j)) := by
  intro K w a p x z
  exact t (fun j => r (a j)) (h.along a p) x z

theorem bSupply {q : ∀ i, Fin (d' i) → Raw} (n : Num s d') (p : Builds s f)
    (a : ∀ {J : Type} {r : J → Raw} (x : J → I), Builds r (fun j => s (x j)) →
      ∀ y : Channel (fun j => d' (x j)), Pixel r y → Builds r (fun j => q (x j) (y j))) :
    Builds s (fun i => feed (f i) (q i)) := by
  have src := Builds.input (lookupEnv s d')
  exact bFeed n p (a (fun j : Σ i, Fin (d' i) => j.1) src.left (fun j => j.2) src.right)

def outsideR (k : Nat) (l : Raw) (x : Fin d) :=
  feed l (fun y => if y = x then unitR k else closed (numeral 2) k)

def bothR (k : Nat) (l : Raw) (x : Fin d) :=
  feed l (fun y => if y = x then outsideR k l x else unitR k)

theorem bOutside {x : Channel d'} (n : Num s d') (k : Num s k') (l : Builds s f)
    (p : Pixel s x) :
    Builds s (fun i => outsideR (k' i) (f i) (x i)) := by
  unfold outsideR
  apply bSupply n l
  intro J r a h y v
  have j := k.pull a h
  exact ((pixel_eq v (p.pull a h)).cond (bUnit j) (bClosed (numeral 2) j)).congr
    (fun _ => by simp)

theorem bBoth {x : Channel d'} (n : Num s d') (k : Num s k') (l : Builds s f)
    (p : Pixel s x) :
    Builds s (fun i => bothR (k' i) (f i) (x i)) := by
  unfold bothR
  apply bSupply n l
  intro J r a h y v
  exact ((pixel_eq v (p.pull a h)).cond ((bOutside n k l p).along a h)
    (bUnit (k.pull a h))).congr (fun _ => by simp)

theorem use_outside (l r z : Raw) (u : Both d → Raw) (x : Fin d)
    (b : (Fin d → Recipe (Fin d)) → Recipe (Fin d)) (v : Raw)
    (h : ∀ p, use (opsR k l r u) z (b p) =
      feed v (fun i => use (opsR k l r u) z (p i))) :
    use (opsR k l r u) z (outside b x) = outsideR k v x := by
  rw [outside,h]
  apply congrArg (feed v (d := d))
  funext i
  by_cases e : i = x <;> simp [e] <;> rfl

theorem use_both (l r z : Raw) (u : Both d → Raw) (x : Fin d)
    (b : (Fin d → Recipe (Fin d)) → Recipe (Fin d)) (v : Raw)
    (h : ∀ p, use (opsR k l r u) z (b p) =
      feed v (fun i => use (opsR k l r u) z (p i))) :
    use (opsR k l r u) z (both b x) = bothR k v x := by
  rw [both,h]
  apply congrArg (feed v (d := d))
  funext i
  by_cases e : i = x
  · simp only [e,↓reduceIte]
    exact use_outside _ _ _ _ _ _ _ h
  · simp [e]
    rfl

theorem use_chain (l r z : Raw) (u : Both d → Raw) (p : List (Both d)) :
    use (opsR k l r u) z (chain .seed p) = p.foldr (fun i v => app (u i) v) z := by
  induction p with
  | nil => rfl
  | cons i p ih => exact congrArg (app (u i)) ih

theorem use_all (l r z : Raw) (u : Both d → Raw) (p : List (Both d)) :
    use (opsR k l r u) z (Arena.Code.all p) =
      p.foldr (fun i v => multR k (app (u i) z) v) (unitR k) := by
  induction p with
  | nil => rfl
  | cons i p ih => exact congrArg (multR k (app (u i) z)) ih

end Matching.Adversary.Run.Print
