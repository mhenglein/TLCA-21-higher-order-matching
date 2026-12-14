import TraceCutSingle

/-! At an ordinary parameter a cell that succeeds on every
trial must pick the same coordinate everywhere, provided no
one parameter separates the trials. -/
namespace Matching.TraceCut

open Cellular (D Kit Recipe ask cap run off raw chooses)
open Ground (higher)

variable {Γ : Ctx} {a : Ty} {i : Nat} {ps : List (Trial Γ)}
  {I : Type} {g : Recipe I [a] (.atom i)}

def colour (a : Ty) (i : Nat) (b : Bool) : Tm (Pair [a] i) (.atom i) :=
  if b then .var .vz else .var (.vs .vz)

theorem paint (x : Var Γ a) (k : Kit i [a] (.atom i) (cap a) true g)
    (f : I → Bool) : ∃ u : Gate [a] i, ∀ (p : Trial Γ) (b : Bool),
      run u (lamp (singleTrial p x) i b) = ask g (p.light x) (fun j => f j == b) := by
  let ρ : Ren [a] (Pair [a] i) := point (.vs (.vs .vz))
  let t := fun j => colour a i (f j)
  let n := (higher (Pair [a] i)).length + cap a
  have ht (j) : Long (t j) ∧ Live.narrow n (t j) = true := by
    unfold t colour
    split <;> exact ⟨.base (.var _),ground_var _ _⟩
  obtain ⟨u,_,_,h⟩ := k.build ρ t (Nat.le_refl _) ht
  refine ⟨u,?_⟩
  intro p b
  let e := @raw _ (lamp (singleTrial p x) i b)
  have y : (fun j => eval off e (t j)) = (fun j => f j == b) := by
    funext j
    unfold t colour
    cases f j <;> cases b <;> rfl
  have q : @Cellular.pull _ _ ρ e = @Cellular.one _ (p.light x) := by
    funext c j
    cases j with
    | vz => rfl
    | vs j => cases j
  have w := h e
  rw [y,q] at w
  exact w

theorem coordinate (x : Var Γ a) (k : Kit i [a] (.atom i) (cap a) true g)
    {p : Trial Γ} {v : I → Bool} (s : ask g (p.light x) v = true) :
    ∃ j, ∀ u, ask g (p.light x) u = u j := by
  rcases chooses k (p.light x) with ⟨b,q⟩ | m
  · obtain ⟨u,h⟩ := paint x k (fun _ => true)
    have z (b : Bool) : Takes u (singleTrial p x) b :=
      (h p b).trans ((q _).trans ((q v).symm.trans s))
    exact False.elim (clash _ (z true) (z _))
  exact m

theorem at_cell (h : Single i ps) (x : Var Γ a) (k : Kit i [a] (.atom i) (cap a) true g)
    {v : Trial Γ → I → Bool} (s : ∀ p ∈ ps, ask g (p.light x) (v p) = true)
    {r : Trial Γ} (m : r ∈ ps) :
    ∃ j, ∀ p ∈ ps, ∀ u, ask g (p.light x) u = u j := by
  classical
  obtain ⟨j,q⟩ := coordinate x k (s r m)
  let f := fun l => decide (l = j)
  obtain ⟨u,y⟩ := paint x k f
  let b := fun p : Trial Γ => ask g (p.light x) f
  have yes : b r = true := by simp [b,q,f]
  have tested (p) (l : p ∈ ps) : Takes u (singleTrial p x) (b p) := by
    obtain ⟨z,e⟩ := coordinate x k (s p l)
    unfold Takes b
    rw [y,e,e]
    exact BEq.rfl
  refine ⟨j,?_⟩
  intro p l
  obtain ⟨z,e⟩ := coordinate x k (s p l)
  have r : b p = true := by
    cases d : b p with
    | true => rfl
    | false => exact False.elim (h x u b tested ⟨⟨_,m,yes⟩,p,l,d⟩)
  unfold b at r
  rw [e] at r
  exact (show z = j from of_decide_eq_true r) ▸ e

end Matching.TraceCut
