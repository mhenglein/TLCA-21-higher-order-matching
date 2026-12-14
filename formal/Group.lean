import Meet
import NeutralChoice

/-! A different leaf and slot at each row, with common ground atom.
Only inside arguments are used, at every order. -/
namespace Matching.Group

open Rows CallDemand CallCode

structure Arena where
  F : Frame
  K : Sig
  d : Nat
  h : 2 ≤ d
  fit : 3 ≤ d
  i : Nat

abbrev O (P : Arena) := Ty.atom P.i

def D (P : Arena) (a : Ty) := {v : P.F.Value a // Inside P.F P.K P.h a v}

structure Obs (P : Arena) where
  slot : Nat
  code : Code
  leaf : ∀ t ∈ code.parts, t = code
  yes : D P (O P)
  ok : P.F.read yes.val slot = some code

variable {P : Arena} {a b : Ty}

def ap (f : D P (a ⇒ b)) (x : D P a) : D P b := ⟨f.val x.val,inside_app f.property x.property⟩

def name (t : Tm [] a) (p : Uses P.K t) : D P a :=
  ⟨P.F.denote t,Ceiling.denoted p⟩

def Hit (r : Obs P) {j : Nat} (x : D P (.atom j)) := P.F.read x.val r.slot = some r.code

def tests (r : Obs P) : Closed where
  test i n c := i = P.i ∧ n = r.slot ∧ c = r.code
  body := by
    rintro _ _ t ⟨_,_,e⟩
    have m : t ∈ r.code.parts := e ▸ (show t ∈ (Code.lam t).parts from
      List.mem_cons_of_mem _ (Code.held t))
    have v := (r.leaf _ m).trans e.symm
    have q := congrArg (fun z => z.parts.length) v
    simp [Code.parts] at q
  parts := by
    rintro _ _ a f t ⟨_,_,e⟩
    have m : f ∈ r.code.parts := e ▸ (show f ∈ (Code.app a f t).parts from
      List.mem_cons_of_mem _ (List.mem_append_left _ (Code.held f)))
    have v := (r.leaf _ m).trans e.symm
    have q := congrArg (fun z => z.parts.length) v
    simp only [Code.parts,List.length_cons,List.length_append] at q
    omega

def Le (r : Obs P) (x y : D P a) := CallCode.Rel (tests r) P.F P.K P.h a x.val y.val

theorem refl (r : Obs P) (x : D P a) : Le r x x := self _ x.property

theorem trans {r : Obs P} {x y z : D P a} (p : Le r x y) (q : Le r y z) : Le r x z :=
  CallCode.trans p q

theorem apply_le {r : Obs P} {f g : D P (a ⇒ b)} {x y : D P a}
    (u : Le r f g) (v : Le r x y) : Le r (ap f x) (ap g y) := u.2.2 _ _ v

theorem promote {r : Obs P} {f g : D P (a ⇒ b)}
    (p : ∀ x, Le r (ap f x) (ap g x)) : Le r f g := by
  refine ⟨f.property,g.property,?_⟩
  intro x y u
  exact CallCode.trans (p ⟨x,(CallCode.entries u).1⟩) ((self (tests r) g.property).2.2 _ _ u)

theorem ground {r : Obs P} {j : Nat} {x y : D P (.atom j)} :
    Le r x y ↔ (j = P.i → Hit r x → Hit r y) := by
  constructor
  · intro p e
    exact p.2.2 _ _ ⟨e,rfl,rfl⟩
  · intro p
    refine ⟨x.property,y.property,?_⟩
    rintro _ _ ⟨g,rfl,rfl⟩
    exact p g

theorem move {r : Obs P} {x y : D P (O P)} (p : Le r x y) : Hit r x → Hit r y :=
  ground.mp p rfl

def Trio (r : Obs P) (x y z : D P a) :=
  Neutral.Choice P.F r.code a x.val y.val z.val

theorem same (r : Obs P) (x : D P a) : Trio r x x x :=
  Neutral.choose_fixed P.fit x.property

theorem mixed {r : Obs P} {x y z : D P (O P)} (p : x = y ∨ x = z) :
    Trio r x y z := by
  intro n
  constructor
  · rcases p with rfl | rfl
    · exact .inl Iff.rfl
    · exact .inr Iff.rfl
  · intro t m u
    rw [r.leaf _ m] at u
    exact (Nat.lt_irrefl _ u).elim

theorem no (r : Obs P) : ∃ z : D P (O P), ¬ Hit r z := by
  obtain ⟨z,u,e⟩ := CallHead.blank P.F P.K P.h P.i
  exact ⟨⟨z,u⟩,fun v => by have w := (e r.slot).symm.trans v; cases w⟩

noncomputable def light (r : Obs P) (s : Prop) : D P (O P) :=
  open Classical in if s then r.yes else Classical.choose (no r)

theorem lit (r : Obs P) (s : Prop) : Hit r (light r s) ↔ s := by
  unfold light
  split
  · next p => exact iff_of_true r.ok p
  · next p => exact iff_of_false (Classical.choose_spec (no r)) p

end Matching.Group
