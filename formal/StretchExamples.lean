import StretchDecide
import CallbackExamples

namespace Matching.StretchOps

open Callback
open Matching.Examples

abbrev Two := Signal 0 2 2
abbrev Want := Two ⇒ A ⇒ A ⇒ A

def first : Tm Γ Two :=
  .lam (.lam (.app (.var (.vs .vz))
    (.lam (.lam (.app (.var (.vs (.vs .vz))) (.lam (.lam (.var (.vs (.vs (.vs .vz)))))))))))

def second : Tm Γ Two :=
  .lam (.lam (.app (.var (.vs .vz))
    (.lam (.lam (.app (.var (.vs (.vs .vz))) (.lam (.lam (.var (.vs (.vs .vz))))))))))

def again : Tm Γ Two :=
  .lam (.lam (.app (.var (.vs .vz))
    (.lam (.lam (.app (.var (.vs (.vs .vz))) (.lam (.lam
      (.app (.var (.vs (.vs (.vs (.vs (.vs .vz)))))) (.lam (.lam (.var (.vs .vz))))))))))))

def test (y : Tm [A,A,Want] Two) : Tm [A,A,Want] A :=
  .app (.app (.app (.var (.vs (.vs .vz))) y) (.var (.vs .vz))) (.var .vz)

def yes : Problem :=
  ⟨[Want],A ⇒ A ⇒ A,.lam (.lam (pack (test first) (test second))),
    .lam (.lam (pack (.app (.con 1 : Tm _ (A ⇒ A)) (.var (.vs .vz)))
      (.app (.con 1 : Tm _ (A ⇒ A)) (.var .vz))))⟩

def witness : Tm [] Want :=
  .lam (.lam (.lam (.app (.con 1 : Tm _ (A ⇒ A)) (.app (.app (.var (.vs (.vs .vz)))
    (.lam (.app (.app (.var .vz) (.var (.vs (.vs .vz)))) (.var (.vs .vz)))))
    (.lam (.app (.app (.var .vz) (.var (.vs .vz))) (.var (.vs (.vs .vz)))))))))

theorem feasible : Solvable yes := ⟨push witness empty,conv_iff.mpr rfl⟩

def no : Problem :=
  ⟨[Want],A ⇒ A ⇒ A,.lam (.lam (pack (test first) (test again))),
    .lam (.lam (pack (.var (.vs .vz)) (.app (.con 1 : Tm _ (A ⇒ A)) (.var (.vs .vz)))))⟩

def used : Obj Two := fun k l => k (fun z _ => l (fun _ _ => z))
def repeated : Obj Two := fun k l => k (fun _ _ => l (fun _ _ => k (fun a _ => a)))

theorem carried (P Q : Spine → Prop) : Choice.Flow P Q Two used repeated := by
  intro k k' h l l' g
  let convert (f : Obj (Multi 0 2)) : Obj (K 0) := fun q => f (fun x _ => q x)
  have v (f f' : Obj (Multi 0 2)) (d : Choice.Flow P Q (Multi 0 2) f f') :
      Choice.Flow P Q (K 0) (convert f) (convert f') :=
    fun q q' b => d _ _ (fun _ _ e _ _ _ => b _ _ e)
  exact Choice.duo (convert k) (convert k') (v _ _ h) (convert l) (convert l') (v _ _ g)

theorem infeasible : ¬ Solvable no := by
  rintro ⟨σ,h⟩
  have eq := h.same_nf
  change nf (sub σ no.lhs) = nf no.rhs at eq
  unfold nf at eq
  erw [eval_sub] at eq
  let x : Spine := fun _ => .var 0
  let y : Spine := fun _ => .var 1
  let t : Tm [] Want := σ .vz
  change Code.lam (.lam (.app A (.app A (.con 5) (Choice.mean t used x y 2))
    (Choice.mean t repeated x y 2))) = Code.lam (.lam (.app A (.app A (.con 5) (.var 0))
      (.app A (.con 1) (.var 0)))) at eq
  have p := Code.app.inj (Code.lam.inj (Code.lam.inj eq))
  have k := Choice.through (n := 2) (m := 0) (Q := Choice.Mark 2 0)
    t reflectVars reflectVars (fun j => nomatch j)
  have q : Choice.mean t repeated x y 2 = .var 0 :=
    k _ _ (carried _ _) x x (fun r => r) y y (fun r => r) (Code.app.inj p.2.1).2.2
  cases q.symm.trans p.2.2

def outside (p : Problem) := Callback.guard p = false ∧
  CompleteHead.guard p CompleteHead.flat = false ∧ Relay.guard p = false ∧
  Cellular.shells p = false

theorem verdicts :
    Want.order = 5 ∧ outside yes ∧ outside no ∧
    guard yes = true ∧ guard no = true ∧
    answer? yes = some true ∧ answer? no = some false := by
  have y : guard yes = true := rfl
  have n : guard no = true := rfl
  refine ⟨rfl,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,y,n,?_,?_⟩
  · rw [answer?,ite_eq_left y,(dispatched y).mpr feasible]
  · rw [answer?,ite_eq_left n,Bool.eq_false_iff.mpr (fun e => infeasible ((dispatched n).mp e))]

theorem growing (n : Nat) : guard (Recall.instanceAt n) = true ∧
    n+1 ≤ budget (Recall.instanceAt n) ∧ answer? (Recall.instanceAt n) = some true :=
  ⟨rfl,(Recall.exact_live n _).mp ((auto (P := Recall.instanceAt n) rfl).mpr
    (Recall.unbounded n).1),retains (Callback.growing n).2.2⟩

theorem reentry : guard Demand.Reentry.problem = true ∧
    answer? Demand.Reentry.problem = some true := ⟨rfl,retains Callback.reentry.2⟩

theorem excluded :
    accepts (StirlingBound.X StirlingBound.Z) = false ∧
    accepts (StirlingBound.X StirlingBound.U) = false ∧
    kind ((D 0 ⇒ D 0 ⇒ O 0) ⇒ (D 0 ⇒ D 0 ⇒ O 0) ⇒ O 0) = false :=
  ⟨rfl,rfl,rfl⟩

end Matching.StretchOps
