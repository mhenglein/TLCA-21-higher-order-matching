import Star

/-! A full product test pulls back along any derivable column on one line.
Use explicit numberings of the two products. The map of letters may identify
inputs, so the cardinalities of the two row sets may differ. -/
namespace Matching.Star

open Rows

variable {F : Frame} {K : Sig} {a b : Ty} {d m s t r i n : Nat}
  {h : 2 ≤ d} {c : Code}

structure Grid (m s d : Nat) where
  rows : Nat
  fit : rows ≤ d
  decode : Fin rows → Fin m → Fin s
  encode : (Fin m → Fin s) → Fin rows
  exactRow : ∀ v, decode (encode v) = v

inductive Offered (F : Frame) (K : Sig) (h : 2 ≤ d) (a : Ty)
    (X : Fin m → Fin r → F.Value a) : (b : Ty) → (Fin r → F.Value b) → Prop
  | fixed {b : Ty} {z : F.Value b} (p : Inside F K h b z) :
      Offered F K h a X b (fun _ => z)
  | axis (k : Fin m) : Offered F K h a X a (X k)

def space (F : Frame) (K : Sig) (h : 2 ≤ d) (a : Ty) (fit : r ≤ d)
    (X : Fin m → Fin r → F.Value a) : World F.Base d :=
  ⟨r,fit,Offered F K h a X⟩

def line (F : Frame) (K : Sig) (h : 2 ≤ d) (a : Ty) (l : s ≤ d)
    (X : Fin s → F.Value a) : World F.Base d :=
  space F K h a l (fun _ : Fin 1 => X)

def power (F : Frame) (K : Sig) (h : 2 ≤ d) (a : Ty) (G : Grid m s d)
    (X : Fin s → F.Value a) : World F.Base d :=
  space F K h a G.fit (fun k j => X (G.decode j k))

def row (G : Grid m s d) (x y : Fin s) (j : Point m) :=
  G.encode (fun k => switch x y (k.val+1) j)

def Full (F : Frame) (K : Sig) (h : 2 ≤ d) (a : Ty) (G : Grid m s d)
    (X : Fin s → F.Value a) (i n : Nat) (c : Code) :=
  ∃ x y, X x ≠ X y ∧ ∃ v : Fin G.rows → F.Base i,
    Der K F.interp d (power F K h a G X) (.atom i) v true ∧
    Flips (i := i) F n c (fun j => v (row G x y j))

variable {G : Grid m s d} {T : Grid m t d} {X : Fin s → F.Value a}
  {Y : Fin t → F.Value b} {l : s ≤ d} {f : Fin s → Fin t}

def liftRows (G : Grid m s d) (T : Grid m t d) (f : Fin s → Fin t) (j : Fin G.rows) :=
  T.encode (fun k => f (G.decode j k))

theorem lift_change (G : Grid m s d) (T : Grid m t d) (f : Fin s → Fin t)
    (x y : Fin s) (j : Point m) :
    liftRows G T f (row G x y j) = row T (f x) (f y) j := by
  unfold liftRows row
  rw [G.exactRow]
  apply congrArg T.encode
  funext k
  simp only [switch]
  split <;> rfl

theorem copy_axis {v : Fin s → F.Value b}
    (p : Der K F.interp d (line F K h a l X) b v true) (k : Fin m) :
    Der K F.interp d (power F K h a G X) b (fun j => v (G.decode j k)) true := by
  apply reindex (z := power F K h a G X) p (fun j => G.decode j k)
  intro u z g
  change Offered F K h a (fun _ : Fin 1 => X) u z at g
  cases g with
  | fixed e => exact .fixed e
  | axis => exact .axis k

theorem pull_power (p : Der K F.interp d (line F K h a l X) b (fun j => Y (f j)) true)
    {v : Fin T.rows → F.Base i}
    (q : Der K F.interp d (power F K h b T Y) (.atom i) v true) :
    Der K F.interp d (power F K h a G X) (.atom i) (fun j => v (liftRows G T f j)) true := by
  apply substitute (z := power F K h a G X) q (liftRows G T f)
  intro u z g
  change Offered F K h b (fun k j => Y (T.decode j k)) u z at g
  cases g with
  | fixed e =>
    exact (reflect_reify K F.interp d _).2 _ _
      ((reflect_reify K F.interp d _).1 _ _ (.var (.fixed e)))
  | axis k =>
    simp only [liftRows,T.exactRow]
    exact copy_axis p k

/-- A test on the image gives a test on the original set at identical
dimension, budget, atom, slot and code. -/
theorem image (p : Der K F.interp d (line F K h a l X) b (fun j => Y (f j)) true)
    (onto : ∀ v, ∃ u, f u = v) (consistent : ∀ u v, X u = X v → f u = f v)
    (q : Full F K h b T Y i n c) : Full F K h a G X i n c := by
  obtain ⟨x,y,ne,v,e,z⟩ := q
  obtain ⟨u,rfl⟩ := onto x
  obtain ⟨w,rfl⟩ := onto y
  refine ⟨u,w,fun eq => ne (congrArg Y (consistent u w eq)),_,pull_power p e,?_⟩
  simp only [lift_change]
  exact z

end Matching.Star
