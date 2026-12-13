import Requests

/-! Local merging is repeated after each parent is assembled. The semantic
    calls on the rebuilt function and argument need not use the same paths. -/
namespace Matching.Demand
open Saturation Live
variable {F : Frame} {P : Problem} {a b : Ty} {Γ : Ctx} {k n : Nat} {q : Bool}

def bound (F : Frame) (P : Problem) (k : Nat) := (profiles F P.palette k).length

def Built (F : Frame) (P : Problem) (k : Nat) (q : Bool)
    (t : Tm Γ a) (js : List (Job F Γ a)) :=
  ∃ u, Form u q ∧ Uses P.alphabet u ∧ narrow (bound F P k) u = true ∧
    Same (run F t) (run F u) js

theorem finish (t u : Tm Γ a) (js : List (Job F Γ a)) (len : js.length ≤ k)
    (ctx : Γ ⊆ P.palette) (l : Form u q) (g : Uses P.alphabet u)
    (d : Below (bound F P k) u) (p : Same (run F t) (run F u) js) : Built F P k q t js := by
  have le : (js.map (@Prod.fst (Assignment F.Base Γ) (Path F a))).length ≤ k := by
    rwa [List.length_map]
  obtain ⟨v,m,h,w,e⟩ := merge F _ le ctx u l g d
  refine ⟨v,m,h,w,?_⟩
  intro j r
  rw [← p j r,run,run,e j.1 (List.mem_map.mpr ⟨j,r,rfl⟩)]

theorem rebuild (t : Tm Γ a) (ctx : Γ ⊆ P.palette)
    (ad : Admitted (problemMenu P n) t) (l : Form t q) (g : Uses P.alphabet t)
    (js : List (Job F Γ a)) (h : Legal F q t js) (cost : costs (run F t) js ≤ k) :
    Built F P k q t js := by
  induction t generalizing q with
  | var | con => exact finish _ _ _ (length _ _ h cost) ctx l g trivial (fun _ _ => rfl)
  | @lam a Γ b t ih =>
    cases q with
    | false => cases (show Head (.lam t) from l)
    | true =>
      cases (show Long (.lam t) from l) with
      | lam z =>
        have ctx' : a :: Γ ⊆ P.palette := List.cons_subset.mpr
          ⟨(palette_closed (Ground.menu_type ad)).1,ctx⟩
        obtain ⟨p,budget,keep⟩ := body t js h
        obtain ⟨v,u,y,w,e⟩ := ih (q := true) ctx' ad.2 z g _ p (by rwa [budget])
        exact finish _ _ _ (length _ _ h cost) ctx (Long.lam u) y w (keep v e)
  | @app Γ a b f t left right =>
    have d : Head (.app f t) := by
      cases q with
      | false => exact l
      | true => cases (show Long (.app f t) from l); assumption
    cases d with
    | app hf ht =>
      obtain ⟨ks,p,le,keep⟩ := argument f t hf js h
      obtain ⟨v,u,y,w,e⟩ := right (q := true) ctx ad.2.2 ht g.2 ks p (Nat.le_trans le cost)
      obtain ⟨z,budget,doneRight⟩ := function f t v js h (keep v e)
      obtain ⟨r,m,j,c,both⟩ := left (q := false) ctx ad.2.1 hf g.1 _ z (by rwa [budget])
      have shape : Form (.app r v) q := by
        cases q with
        | false => exact Head.app m u
        | true =>
          cases (show Long (.app f t) from l)
          exact Long.base (.app m u)
      exact finish _ _ _ (length _ _ h cost) ctx shape ⟨j,y⟩ ⟨c,w⟩ (doneRight r both)

end Matching.Demand
