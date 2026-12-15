import StarDrive

/-! A test returning its ground argument cannot separate one and two.
The code of a rigid leaf suffices to see this, at any atom. -/
namespace Matching.Star

open Rows CallDemand CallCode

abbrev U (i : Nat) := Ty.atom i ⇒ Ty.atom i
abbrev N (i : Nat) := U i ⇒ U i

def once (i : Nat) : Tm [] (N i) :=
  .lam (.lam (.app (.var (.vs .vz)) (.var .vz)))

def twice (i : Nat) : Tm [] (N i) :=
  .lam (.lam (.app (.var (.vs .vz)) (.app (.var (.vs .vz)) (.var .vz))))

def leaf (i n r : Nat) : Closed where
  test j m c := j = i ∧ m = n ∧ c = .con r
  body := by rintro _ _ _ ⟨_,_,e⟩; cases e
  parts := by rintro _ _ _ _ _ ⟨_,_,e⟩; cases e

variable {F : Frame} {K : Sig} {d i n r : Nat} {h : 2 ≤ d}

theorem one_in (F : Frame) (K : Sig) (h : 2 ≤ d) (i : Nat) :
    Inside F K h (N i) (F.denote (once i)) :=
  Ceiling.denoted (by exact ⟨trivial,trivial⟩)

theorem two_in (F : Frame) (K : Sig) (h : 2 ≤ d) (i : Nat) :
    Inside F K h (N i) (F.denote (twice i)) :=
  Ceiling.denoted (by exact ⟨trivial,trivial,trivial⟩)

theorem at_leaf {x y : F.Base i} (u : Inside F K h (.atom i) x)
    (v : Inside F K h (.atom i) y)
    (e : F.read x n = some (.con r) → F.read y n = some (.con r)) :
    CallCode.Rel (leaf i n r) F K h (.atom i) x y := by
  refine ⟨u,v,?_⟩
  rintro _ _ ⟨_,rfl,rfl⟩
  exact e

theorem twice_bit {x : F.Base i} {f : F.Value (U i)}
    (p : Inside F K h (U i) f) (u : Inside F K h (.atom i) x) (n r : Nat) :
    F.read (f x) n = some (.con r) ↔ F.read (f (f x)) n = some (.con r) := by
  have s := CallCode.self (leaf i n r) p
  have t := inside_app p u
  constructor
  · intro e
    exact (s.2.2 _ _ (at_leaf u t (fun _ => e))).2.2 n _ ⟨rfl,rfl,rfl⟩ e
  · intro e
    apply Classical.byContradiction
    intro no
    exact no ((s.2.2 _ _ (at_leaf t u (fun z => (no z).elim))).2.2 n _ ⟨rfl,rfl,rfl⟩ e)

theorem same_leaf (F : Frame) (K : Sig) (h : 2 ≤ d) (i n r : Nat) :
    CallCode.Rel (leaf i n r) F K h (N i) (F.denote (once i)) (F.denote (twice i)) ∧
    CallCode.Rel (leaf i n r) F K h (N i) (F.denote (twice i)) (F.denote (once i)) := by
  constructor
  · apply CallCode.compare (one_in _ _ _ _) (two_in _ _ _ _)
    rintro ⟨f,x,m⟩ v _ ⟨_,e,rfl⟩
    change m = n at e
    subst m
    exact (twice_bit v.1 v.2.1 n r).mp
  · apply CallCode.compare (two_in _ _ _ _) (one_in _ _ _ _)
    rintro ⟨f,x,m⟩ v _ ⟨_,e,rfl⟩
    change m = n at e
    subst m
    exact (twice_bit v.1 v.2.1 n r).mpr

def PreservesInput (F : Frame) (K : Sig) (h : 2 ≤ d) (i : Nat) (f : F.Value (U i)) :=
  ∀ x, Inside F K h (.atom i) x → f x = x

theorem by_bit {f g : F.Value (U i)} {a : F.Base i}
    (size : (queries F (U i)).length ≤ d)
    (p : CallCode.Rel (leaf i n r) F K h (U i) f g)
    (q : CallCode.Rel (leaf i n r) F K h (U i) g f)
    (u : Inside F K h (.atom i) a) (hit : F.read a n = some (.con r))
    (id : PreservesInput F K h i f) : PreservesInput F K h i g := by
  have pos : n < F.limit := by
    by_cases e : n < F.limit
    · exact e
    · simp [Frame.read,e] at hit
  have mem : Code.con r ∈ F.pool := by
    simp only [Frame.read,dite_eq_left pos] at hit
    cases e : a ⟨n,pos⟩ with
    | none => rw [e] at hit; cases hit
    | some z =>
      rw [e] at hit
      have eq : z.val = Code.con r := Option.some.inj hit
      exact eq ▸ z.property
  have bad : ¬ Determined F K h (U i) g := by
    intro yes
    obtain ⟨z,v,empty⟩ := CallHead.blank F K h i
    have ha : F.read (f a) n = some (.con r) := by rw [id a u,hit]
    have ga := (p.2.2 _ _ (CallCode.self _ u)).2.2 n _ ⟨rfl,rfl,rfl⟩ ha
    have gz := yes _ mem (a,n) (z,n) ⟨u,pos⟩ ⟨v,pos⟩ rfl
      (by intro b x y t w vw c hc ne; simp [Code.parts] at hc; exact (ne hc).elim) ga
    have fz := (q.2.2 _ _ (CallCode.self _ v)).2.2 n _ ⟨rfl,rfl,rfl⟩ gz
    rw [id z v,empty] at fz
    cases fz
  obtain ⟨b,_,k,w,e⟩ := CallHead.route p.2.1 bad size
  intro x vx
  cases k with
  | first => exact CallHead.whole e vx
  | next t => cases t

theorem no_separator {H : F.Value (N i ⇒ U i)} {a : F.Base i}
    (size : (queries F (U i)).length ≤ d) (p : Inside F K h (N i ⇒ U i) H)
    (u : Inside F K h (.atom i) a) (hit : F.read a n = some (.con r)) :
    PreservesInput F K h i (H (F.denote (once i))) ↔
    PreservesInput F K h i (H (F.denote (twice i))) := by
  have v := CallCode.self (leaf i n r) p
  have w := same_leaf F K h i n r
  have s := v.2.2 _ _ w.1
  have t := v.2.2 _ _ w.2
  exact ⟨by_bit size s t u hit,by_bit size t s u hit⟩

end Matching.Star
