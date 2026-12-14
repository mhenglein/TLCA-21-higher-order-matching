import TraceCutDecision
import ChoiceSignals

/-! Reentry defeats the analogous rule for tests in which the
parameter values can contain the very input being tested. -/
namespace Matching.TraceCut

open Examples
open Choice (Mark Row mean)

abbrev Binary := A ⇒ A ⇒ A
abbrev Request := Binary ⇒ A ⇒ A

def proj (b : Bool) : Tm Γ Binary :=
  if b then .lam (.lam (.var (.vs .vz))) else .lam (.lam (.var .vz))

def runPair (b : Bool) : Row Request :=
  ⟨(show Choice.Frame Request [Request,A] from fun {_} j => match j with
     | .vz => .ask
     | .vs .vz => .name (fun _ => .var 0)
     | .vs (.vs j) => nomatch j),
   (.app (.app (.var .vz) (proj b))
     (.app (.app (.var .vz) (proj (!b))) (.var (.vs .vz))) : Tm [Request,A] A),1⟩

def checkSide : Tm [A,A] Request :=
  .lam (.lam (.app (.app (.var (.vs .vz)) (.var (.vs (.vs .vz))))
    (.var (.vs (.vs (.vs .vz))))))

def splitSide (x y : Spine) : Obj Request :=
  eval rigid (extend (a := A) (D := Tree) x (extend (a := A) (D := Tree) y reflectVars)) checkSide

def identitySide : Tm [] Request := .lam (.lam (.var .vz))
def constantSide : Tm [] Request := .lam (.lam (.con 0))

theorem separately :
    Choice.Open (runPair true) ∧ Choice.Open (runPair false) ∧
    (∀ x y, (runPair true).read (splitSide x y) = x 1 ∧
      (runPair false).read (splitSide x y) = y 1) ∧
    (runPair true).read (mean identitySide) = .var 0 ∧
    (runPair false).read (mean constantSide) = .con 0 :=
  ⟨⟨⟨0,rfl,rfl⟩,fun _ => rfl⟩,⟨⟨0,rfl,rfl⟩,fun _ => rfl⟩,
    fun _ _ => ⟨rfl,rfl⟩,rfl,rfl⟩

theorem forward (t : Tm [] Request) (b : Bool) {x : Spine}
    (h : Mark 1 0 (mean t (mean (proj b)) x)) :
    Mark 1 0 x ∧ ∀ y : Spine, mean t (mean (proj b)) y = y := by
  have r (Q : Spine → Prop) (y : Spine) (q : Mark 1 0 x → Q y) :
      Q (mean t (mean (proj b)) y) := by
    have l := Choice.through (n := 1) (m := 0) (Q := Q) t reflectVars reflectVars (fun i => nomatch i)
    exact l _ _ (Choice.through (proj b : Tm [] Binary) reflectVars reflectVars (fun i => nomatch i)) _ _ q h
  exact ⟨r (fun _ => Mark 1 0 x) x id,fun y => r (fun z => z = y) y (fun _ => rfl)⟩

theorem reverse_side (t : Tm [] Request)
    (h : (runPair true).read (mean t) = .var 0) :
    (runPair false).read (mean t) = .var 0 := by
  let d : Spine := fun _ => .var 0
  obtain ⟨p,l⟩ := forward t true (x := mean t (mean (proj false)) d) h
  obtain ⟨_,r⟩ := forward t false (x := d) p
  change mean t (mean (proj false)) (mean t (mean (proj true)) d) 1 = _
  rw [l,r]

theorem reentry : ¬∃ t : Tm [] Request,
    (runPair true).read (mean t) = .var 0 ∧ (runPair false).read (mean t) = .con 0 := by
  rintro ⟨t,u,v⟩
  cases (reverse_side t u).symm.trans v

end Matching.TraceCut
