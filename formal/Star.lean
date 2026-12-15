import CallRepeat
import LimitTest

/-! One baseline and independent changes in a single common derivation. -/
namespace Matching.Star

open Rows

variable {F : Frame} {K : Sig} {d k m l i n : Nat} {a b : Ty}
  {h : 2 ≤ d} {hk : 2 ≤ k} {fit : m+1 ≤ d} {big : l+1 ≤ k}
  {x y : F.Value a} {c : Code}

abbrev Point (m : Nat) := Fin (m+1)

def switch {X : Type} (x y : X) (r : Nat) (j : Point m) :=
  if j.val = r then y else x

inductive Given (F : Frame) (K : Sig) (h : 2 ≤ d) (m : Nat) (a : Ty)
    (x y : F.Value a) : (b : Ty) → (Point m → F.Value b) → Prop
  | fixed {b : Ty} {z : F.Value b} (p : Inside F K h b z) :
      Given F K h m a x y b (fun _ => z)
  | change {r : Nat} (p : 0 < r) (q : r ≤ m) :
      Given F K h m a x y a (switch x y r)

def world (F : Frame) (K : Sig) (h : 2 ≤ d) (fit : m+1 ≤ d)
    (a : Ty) (x y : F.Value a) : World F.Base d :=
  ⟨m+1,fit,Given F K h m a x y⟩

def Flips (F : Frame) (n : Nat) (c : Code) (v : Point m → F.Base i) :=
  ∀ j : Point m, 0 < j.val → ¬ (F.read (v 0) n = some c ↔ F.read (v j) n = some c)

def Witness (F : Frame) (K : Sig) (h : 2 ≤ d) (fit : m+1 ≤ d) (a : Ty)
    (x y : F.Value a) (i n : Nat) (c : Code) (v : Point m → F.Base i) :=
  Der K F.interp d (world F K h fit a x y) (.atom i) v true ∧ Flips (i := i) F n c v

theorem supply {v : Point m → F.Value b} (p : Given F K h m a x y b v) :
    Der K F.interp d (world F K h fit a x y) b v true :=
  (reflect_reify K F.interp d b).2 _ _ ((reflect_reify K F.interp d b).1 _ _ (.var p))

/-- Select a baseline and its changed rows in any larger derivation. -/
theorem restrict {w : World F.Base k} {v : Fin w.n → F.Value (.atom i)}
    (le : d ≤ k) (p : Der K F.interp k w (.atom i) v true)
    (r : Point m → Fin w.n)
    (g : ∀ {t} {u : Fin w.n → F.Value t}, w.given t u →
      Given F K h m a x y t (fun j => u (r j)))
    (e : Flips (i := i) F n c (fun j => v (r j))) :
    Witness F K h fit a x y i n c (fun j => v (r j)) :=
  ⟨transfer le p r (fun z => supply (g z)), e⟩

theorem decrease {v : Point l → F.Base i} (vx : Inside F K hk a x)
    (le : d ≤ k) (size : m ≤ l) (p : Witness F K hk big a x y i n c v) :
    Witness F K h fit a x y i n c (fun j => v ⟨j.val,by omega⟩) := by
  apply restrict le p.1 (fun j => (⟨j.val,by omega⟩ : Point l))
  · intro t u g
    change Given F K hk l a x y t u at g
    cases g with
    | fixed e => exact .fixed (inside_decrease le e)
    | @change r hr _ =>
      by_cases sm : r ≤ m
      · exact .change hr sm
      · have eq : (fun j : Point m => switch (m := l) x y r ⟨j.val,by omega⟩) =
            fun _ => x := by
          funext j
          exact ite_eq_right (show j.val ≠ r by omega)
        rw [eq]
        exact .fixed (inside_decrease le vx)
  · intro j hj
    exact p.2 ⟨j.val,by omega⟩ hj

/-- Fix one ground column for all budgets. No effective stabilization index. -/
theorem permanent
    (vx : ∀ d, ∀ h : 2 ≤ d, Inside F K h a x)
    (all : ∀ d, ∀ h : 2 ≤ d, ∀ fit : m+1 ≤ d,
      ∃ v, Witness F K h fit a x y i n c v) :
    ∃ v, ∀ d, ∀ h : 2 ≤ d, ∀ fit : m+1 ≤ d, Witness F K h fit a x y i n c v := by
  let R := fun d (v : Point m → F.Base i) =>
    ∀ h : 2 ≤ d, ∀ fit : m+1 ≤ d, Witness F K h fit a x y i n c v
  have dec : ∀ d k, d ≤ k → ∀ v, R k v → R d v := by
    intro d k le v p h fit
    have z := Nat.le_trans h le
    exact decrease (vx k z) le (Nat.le_refl m) (p z (Nat.le_trans fit le))
  let T := OneWorld.columns F m (.atom i)
  have each : ∀ d, ∃ v ∈ T.rows, R d v := by
    intro d
    obtain ⟨v,p⟩ := all (d+m+2) (by omega) (by omega)
    exact ⟨v,T.covers v,dec d (d+m+2) (by omega) v (fun _ _ => p)⟩
  obtain ⟨v,_,p⟩ := LimitTest.fixed T.rows R dec each
  exact ⟨v,p⟩

end Matching.Star
