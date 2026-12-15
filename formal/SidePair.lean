import SideExamples

namespace Matching.Side

open Matching.Examples Counting Cellular
open Matching.Callback (pack)

abbrev Top := tower 1
abbrev Want := ask 1
abbrev Context (Γ : Ctx) := A :: A :: Into :: Back :: Γ
abbrev Output := Back ⇒ Into ⇒ A ⇒ A ⇒ A

/-- λk s. k (λu. F (s (λ_. w))) -/
def side : Tm (Context Γ) Top :=
  .lam (.lam (.app (.var (.vs .vz)) (.lam
    (.app (.var (.vs (.vs (.vs (.vs (.vs (.vs .vz)))))))
      (.app (.var (.vs .vz)) (.lam (.var (.vs (.vs (.vs (.vs .vz)))))))))))

def direct : Tm Γ Top :=
  .lam (.lam (.app (.var (.vs .vz)) (.lam (.var .vz))))

def nested : Tm Γ Top :=
  .lam (.lam (.app (.var (.vs .vz))
    (.lam (.app (.var (.vs (.vs .vz))) (.lam (.var .vz))))))

def test (y : Tm (Context [Want]) Top) : Tm (Context [Want]) A :=
  .app (.app (.app (.var (.vs (.vs (.vs (.vs .vz))))) y)
    (.var (.vs (.vs .vz)))) (.var (.vs .vz))

def equation (last : Var (Context []) A) : Problem :=
  ⟨[Want],Output,.lam (.lam (.lam (.lam
    (pack (test side) (pack (test direct) (test nested)))))),
    .lam (.lam (.lam (.lam
      (pack (.app (.var (.vs (.vs (.vs .vz)))) (.app (.var (.vs (.vs .vz))) (.var .vz)))
        (pack (.var (.vs .vz)) (.var last))))))⟩

def yes := equation (.vs .vz)
def no := equation .vz

/-- λy g z. y (λh. h z) (λp. g (p (λ_. z))) -/
def witness : Tm [] Want :=
  .lam (.lam (.lam (.app (.app (.var (.vs (.vs .vz)))
    (.lam (.app (.var .vz) (.var (.vs .vz)))))
    (.lam (.app (.var (.vs (.vs .vz)))
      (.app (.var .vz) (.lam (.var (.vs (.vs .vz))))))))))

theorem feasible : Solvable yes := ⟨push witness empty,conv_iff.mpr rfl⟩

def rightmost : Constants Bits
  | (.atom 0 ⇒ .atom 0 ⇒ .atom 0), 5 => fun _ x => x
  | a, _ => Cellular.zero a

theorem infeasible : ¬ Solvable no := by
  rintro ⟨σ,h⟩
  let e : Assignment Bits [] := fun x => nomatch x
  have eq := h.semantic rightmost e
  change eval rightmost e (sub σ no.lhs) = eval rightmost e no.rhs at eq
  erw [eval_sub] at eq
  let t := eval rightmost e (σ (.vz : Var [Want] Want))
  have z (w : Bool) : t (fun k _ => k (fun _ => k (fun a => a))) (fun x => x) false = w := by
    exact congrFun (congrFun (congrFun (congrFun eq (fun x => x)) (fun x => x)) false) w
  exact Bool.false_ne_true ((z false).symm.trans (z true))

theorem verdicts :
    Want.order = 7 ∧ StretchOps.outside yes ∧ StretchOps.outside no ∧
    StretchOps.guard yes = false ∧ StretchOps.guard no = false ∧
    guard yes = true ∧ guard no = true ∧
    answer? yes = some true ∧ answer? no = some false := by
  have y : guard yes = true := rfl
  have n : guard no = true := rfl
  refine ⟨rfl,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,y,n,?_,?_⟩
  · rw [answer?,ite_eq_left y,(solve_iff y).mpr feasible]
  · rw [answer?,ite_eq_left n,Bool.eq_false_iff.mpr (fun e => infeasible ((solve_iff n).mp e))]

end Matching.Side
