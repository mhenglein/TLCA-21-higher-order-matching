import GroupSolve

/-! Doubling a unary argument changes no leaf test. It can spoil
a prescribed application of a bound variable. -/
namespace Matching.Group

open Rows CallDemand

variable {F : Frame} {K : Sig} {i d n k : Nat} {h : 2 ≤ d} {r : 1 ≤ k}
  {a b : Ty} {c : Code}

theorem here (l : Leaf c) {j m : Nat} {z : Code}
    (p : CallCode.Reach i n c j m z) : j = i ∧ m = n ∧ z = c := by
  obtain ⟨g,e|e⟩ := CallCode.path p
  · exact e
  · exact (Nat.lt_irrefl _ ((l z g) ▸ e : c.parts.length < c.parts.length)).elim

theorem once_more {f : F.Value (Star.U i)} {x : F.Base i}
    (p : Inside F K h (Star.U i) f) (u : Inside F K h (.atom i) x) (n : Nat)
    (l : Leaf c) : F.read (f x) n = some c ↔ F.read (f (f x)) n = some c := by
  let D := CallCode.focus i n c
  have mono {y z : F.Base i} (s : Inside F K h (.atom i) y) (t : Inside F K h (.atom i) z)
      (e : F.read y n = some c → F.read z n = some c) :
      F.read (f y) n = some c → F.read (f z) n = some c := by
    have rel : CallCode.Rel D F K h (.atom i) y z := by
      refine ⟨s,t,?_⟩
      intro m w q
      obtain ⟨_,rfl,rfl⟩ := here l (i := i) (n := n) q
      exact e
    exact ((CallCode.self D p).2.2 _ _ rel).2.2 n c .here
  have t := inside_app p u
  constructor
  · exact fun g => mono u t (fun _ => g) g
  · intro g
    exact Classical.byContradiction (fun miss => miss (mono t u (fun e => (miss e).elim) g))

theorem square {f : F.Value (Star.U i)}
    (p : Inside F K h (Star.U i) f) (n : Nat) (l : Leaf c) :
    let D := CallCode.focus i n c
    let g : F.Value (Star.U i) := fun x => f (f x)
    CallCode.Rel D F K h (Star.U i) f g ∧ CallCode.Rel D F K h (Star.U i) g f := by
  have w := inside_app (Star.two_in F K h i) p
  constructor
  · apply CallCode.compare p w
    rintro ⟨x,m⟩ t z a
    obtain ⟨_,e,rfl⟩ := here l a
    change m = n at e
    subst m
    exact (once_more p t.1 n l).mp
  · apply CallCode.compare w p
    rintro ⟨x,m⟩ t z a
    obtain ⟨_,e,rfl⟩ := here l a
    change m = n at e
    subst m
    exact (once_more p t.1 n l).mpr

theorem pass_ap {f : F.Value (a ⇒ b)} {x : F.Value a}
    (u : Pass K F.interp r (a ⇒ b) f) (p : Pass K F.interp r a x) :
    Pass K F.interp r b (f x) := application u p

abbrev U := Star.U 0
abbrev B (a : Ty) := (a ⇒ a) ⇒ U ⇒ Ty.atom 0

def replace (F : Frame) (a : Ty) (v : F.Value (B a)) : F.Value (B a) :=
  fun x f => v x (fun y => f (f y))

theorem replace_pass {v : F.Value (B a)} (p : Pass K F.interp r (B a) v) :
    Pass K F.interp r (B a) (replace F a v) := by
  let t : Tm [] (B a ⇒ B a) :=
    .lam (.lam (.lam (.app (.app (.var (.vs (.vs .vz))) (.var (.vs .vz)))
      (.lam (.app (.var (.vs .vz)) (.app (.var (.vs .vz)) (.var .vz)))))))
  exact pass_ap (passes_named ⟨t,⟨⟨trivial,trivial⟩,trivial,trivial,trivial⟩,rfl⟩ _) p

theorem replace_same {v : F.Value (B a)} (p : Inside F K h (B a) v) :
    SameLeaves F K h (B a) v (replace F a v) := by
  rintro ⟨x,f,n⟩ u c l
  have s := CallCode.self (CallCode.focus 0 n c) (inside_app p u.1)
  obtain ⟨z,y⟩ := square u.2.1 n l
  exact ⟨(s.2.2 _ _ z).2.2 n c .here,(s.2.2 _ _ y).2.2 n c .here⟩

end Matching.Group
