import ChoicePair

/-! Remove the two-callback parameter. The first trial alone
now forces a unique long body. On the second trial this body
supplies two copies of g. -/
namespace Matching.Choice

open Examples
open Counting (R From start once finish)

variable {Γ : Ctx} {a : Ty} {t : Tm Γ A} {u : Tm Γ a}

theorem follow (h : From t u) (e : Assignment Tree Γ) (P : Spine → Prop)
    (q : Each P a (eval rigid e u)) : P (eval rigid e t) := by
  induction h with
  | done => exact q
  | @step b c v z _ _ ih => exact ih (q (eval rigid e z))

theorem source (p : Long t) (e : Assignment Tree Γ) (i : Nat)
    (h : root (eval rigid e t 3) = .var i) : ∃ a, ∃ j : Var Γ a, From t (.var j) := by
  cases p with
  | base q =>
    rcases start q .done with ⟨a,r,k⟩ | z
    · have m := follow k e (fun s => root (s 3) = .con r)
        (from_name _ (fun _ => .con r) 3)
      cases m.symm.trans h
    · exact z

def old : Assignment Tree [R,R] := extend k₁ (extend l reflectVars)
def oneX : Assignment Tree [A,R,R] := extend (a := A) (D := Tree) x old
def twoX : Assignment Tree [A,A,R,R] := extend (a := A) (D := Tree) d oneX

theorem last_form {t : Tm [A,A,R,R] A} (p : Long t)
    (h : eval rigid twoX t 3 = x 3) : t = .var (.vs .vz) := by
  obtain ⟨_,j,q⟩ := source p twoX 2 (congrArg root h)
  cases j with
  | vz => rw [Counting.finish q] at h; cases h
  | vs j =>
    cases j with
    | vz => exact Counting.finish q
    | vs j =>
      cases j with
      | vz => obtain ⟨_,_,rfl⟩ := once q; cases h
      | vs j =>
        cases j with
        | vz => obtain ⟨_,_,rfl⟩ := once q; cases h
        | vs j => cases j

def middle : Tm [A,R,R] A := .app (.var (.vs (.vs .vz))) (.lam (.var (.vs .vz)))
def forced : Tm [R,R] A := .app (.var .vz) (.lam middle)

theorem middle_form {t : Tm [A,R,R] A} (p : Long t)
    (h : eval rigid oneX t 3 = g x 3) : t = middle := by
  obtain ⟨_,j,q⟩ := source p oneX 1 (congrArg root h)
  cases j with
  | vz => rw [Counting.finish q] at h; cases h
  | vs j =>
    cases j with
    | vz => obtain ⟨_,_,rfl⟩ := once q; cases h
    | vs j =>
      cases j with
      | vs j => cases j
      | vz =>
        obtain ⟨_,b,rfl⟩ := once q
        cases b with
        | lam u =>
          rw [last_form u (Code.app.inj h).2.2]
          rfl

theorem forced_form {t : Tm [R,R] A} (p : Long t) (h : eval rigid old t 3 = f (g x) 3) :
    t = forced := by
  obtain ⟨_,j,q⟩ := source p old 0 (congrArg root h)
  cases j with
  | vs j =>
    cases j with
    | vz => obtain ⟨_,_,rfl⟩ := once q; cases h
    | vs j => cases j
  | vz =>
    obtain ⟨_,b,rfl⟩ := once q
    cases b with
    | lam u =>
      rw [middle_form u (Code.app.inj h).2.2]
      rfl

def new : Assignment Tree [R,R] := extend k₂ (extend l reflectVars)

theorem double (t : Tm [R,R] A) (h : eval rigid old t 3 = f (g x) 3) :
    eval rigid new t 3 = g (g x) 3 := by
  obtain ⟨v,e,k,_⟩ := normal_exists t
  rw [e.semantic] at h ⊢
  rw [forced_form k h]
  rfl

end Matching.Choice
