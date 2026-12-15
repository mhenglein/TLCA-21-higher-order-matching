import TargetTypes
import PathCases

/-! Returning to a later atom, skipping an intervening atom,
    and the case with no change of atom at all. -/
namespace Matching.TargetTypes
open PathWords Examples

theorem again (a : Ty) (p : Paths) :
    PathWords.trim p (PathWords.trim p a) = PathWords.trim p a := by
  induction a generalizing p with
  | atom => rfl
  | arr a b l r =>
    rw [arrow]
    split
    · next m => rw [arrow,result,result,ite_eq_left m,l,r]
    · exact r _

theorem intact {i : Nat} {p : Paths} {a : Ty}
    (h : Within (· = i) a) (m : live p i = true) : PathWords.trim p a = a := by
  induction a generalizing p with
  | atom => rfl
  | arr a b l r =>
    have x : a.result = i := last h.1
    have y : b.result = i := last h.2
    rw [arrow,x,y,ite_eq_left (stay m),l h.1 (stay m),r h.2 m]

abbrev back := (A ⇒ B) ⇒ A

theorem returns : tree (ident back []) = [[0],[0,1],[0,1,0]] ∧
    restrictTo back back = back ∧ Retract back back ∧ ¬ Retract back (B ⇒ A) := by
  refine ⟨rfl,rfl,self _,?_⟩
  rintro ⟨Γ,f,g,h⟩
  let e : Assignment Cellular.Bits Γ := fun {a} _ => Cellular.zero a
  let u := eval Cellular.off e f
  let v := eval Cellular.off e g
  have y (x : (Bool → Bool) → Bool) : v (u x) = x := by
    have k := congrFun (h.semantic Cellular.off e) x
    simp only [composite,ident,eval,eval_ren,shift,extend] at k
    exact k
  apply collision (fun f => u (fun t => f (t false) (t true)))
    (fun p a b => v p (fun z => cond z b a))
  intro f
  funext a b
  exact congrFun (y (fun t => f (t false) (t true))) (fun z => cond z b a)

abbrev C := Ty.atom 2
abbrev Op := (C ⇒ A) ⇒ C ⇒ A

def across (Γ : Ctx) : Tm Γ (C ⇒ A) :=
  .lam (.app (.con (a := B ⇒ A) 1) (.app (.con 2) (.var .vz)))

def skip : Problem where
  unknowns := [Op]
  result := C ⇒ A
  lhs := .lam (.app (.app (.var (.vs .vz)) (across _)) (.var .vz))
  rhs := across []

def chopped : Paths := [[0],[0,1],[1,2]]

def broken : Problem :=
  ⟨[PathWords.trim chopped Op],C ⇒ A,sub (restore chopped [Op]) skip.lhs,skip.rhs⟩

theorem needed :
    budget skip = [[0],[0,1],[0,1,2]] ∧ Solvable skip ∧
    PathWords.trim (budget skip) Op = Op ∧
    PathWords.trim chopped Op = A ⇒ A ∧ ¬ Solvable broken := by
  refine ⟨rfl,⟨push (.lam (.var .vz) : Tm [] Op) empty,conv_iff.mpr rfl⟩,rfl,rfl,?_⟩
  rintro ⟨σ,h⟩
  let model : Constants Cellular.Bits := fun a =>
    match a with
    | .arr (.atom _) (.atom _) => fun _ z => z
    | a => fun _ => Cellular.zero a
  have k := h.semantic model (Cellular.raw Cellular.nil)
  have q : ∀ z : Bool, eval model (Cellular.raw Cellular.nil) (σ .vz) false = z := by
    intro z
    have u := congrFun k z
    change eval model (extend (D := Cellular.Bits) (a := C) z (Cellular.raw Cellular.nil))
      (ren shift (σ .vz)) false = z at u
    rw [eval_ren] at u
    exact u
  exact Bool.false_ne_true ((q false).symm.trans (q true))

end Matching.TargetTypes
