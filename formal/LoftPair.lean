import LoftExamples

namespace Matching.Loft

open Cellular (Bits)
open Matching.Examples (A)
open Matching.Callback (pack)

abbrev B := Ty.atom 1
abbrev Operand := A ⇒ B ⇒ A
abbrev Operation := Operand ⇒ A
abbrev K := Operation ⇒ Operation ⇒ A ⇒ A
abbrev Y := K ⇒ A
abbrev Want := Y ⇒ A
abbrev Input := [A,A,A,Want]
abbrev Output := A ⇒ A ⇒ A ⇒ A

def action (x : Var Input A) (i : Option Nat) : Tm (K :: Input) Operation :=
  .lam (let t : Tm (Operand :: K :: Input) A :=
          .app (.app (.var .vz) (.var (.vs (.vs x)))) (.con 0)
        match i with
        | none => t
        | some n => .app (.con n : Tm _ (A ⇒ A)) t)

def test (x y : Var Input A) (i j : Option Nat) : Tm Input A :=
  .app (.var (.vs (.vs (.vs .vz)))) (.lam
    (.app (.app (.app (.var .vz) (action x i)) (action y j)) (.con 0)))

/-- λk. k (λf. k (λ_. F (f x b)) (λg. g x b) a) (λh. G (h y b)) a -/
def recur : Tm Input A :=
  let f : Tm (Operand :: K :: Input) A :=
    .app (.app (.var .vz) (.var (.vs (.vs (.vs (.vs .vz)))))) (.con 0)
  let inner : Tm (Operand :: K :: Input) A :=
    .app (.app (.app (.var (.vs .vz)) (.lam (.app (.con 1 : Tm _ (A ⇒ A)) (ren shift f))))
      (ren shift (action (.vs (.vs .vz)) none))) (.con 0)
  .app (.var (.vs (.vs (.vs .vz)))) (.lam
    (.app (.app (.app (.var .vz) (.lam inner)) (action (.vs .vz) (some 2))) (.con 0)))

def equation (z : Var [A,A,A] A) : Problem :=
  ⟨[Want],Output,.lam (.lam (.lam (pack
    recur
    (test (.vs .vz) (.vs (.vs .vz)) none none)))),
    .lam (.lam (.lam (pack (.app (.con 1 : Tm _ (A ⇒ A))
      (.app (.con 2 : Tm _ (A ⇒ A)) (.var (.vs (.vs .vz))))) (.var z))))⟩

def yes := equation (.vs .vz)
def no := equation .vz

/-- λy. y (λu v z. u (λa b. v (λc d. a))) -/
def witness : Tm [] Want :=
  .lam (.app (.var .vz) (.lam (.lam (.lam
    (.app (.var (.vs (.vs .vz))) (.lam (.lam
      (.app (.var (.vs (.vs (.vs .vz)))) (.lam (.lam
        (.var (.vs (.vs (.vs .vz))))))))))))))

theorem feasible : Solvable yes := ⟨push witness empty,conv_iff.mpr rfl⟩

theorem infeasible : ¬ Solvable no := by
  rintro ⟨σ,h⟩
  let e : Assignment Bits [] := fun x => nomatch x
  have eq := h.semantic Side.rightmost e
  change eval Side.rightmost e (sub σ no.lhs) = eval Side.rightmost e no.rhs at eq
  erw [eval_sub] at eq
  let t := eval Side.rightmost e (σ (.vz : Var [Want] Want))
  have z (w : Bool) : t (fun k => k (fun f => f false false) (fun f => f false false) false) = w :=
    congrFun (congrFun (congrFun eq false) false) w
  exact Bool.false_ne_true ((z false).symm.trans (z true))

def outside (P : Problem) := StretchOps.outside P ∧ StretchOps.guard P = false ∧
  Side.guard P = false

theorem verdicts :
    Want.order = 6 ∧ outside yes ∧ outside no ∧ guard yes = true ∧ guard no = true ∧
    answer? yes = some true ∧ answer? no = some false := by
  have y : guard yes = true := rfl
  have n : guard no = true := rfl
  refine ⟨rfl,⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl⟩,⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl⟩,y,n,?_,?_⟩
  · rw [answer?,Rank.answer?,ite_eq_left y,← solve,(auto y).mpr feasible]
  · rw [answer?,Rank.answer?,ite_eq_left n,← solve,Bool.eq_false_iff.mpr (fun e => infeasible ((auto n).mp e))]

end Matching.Loft
