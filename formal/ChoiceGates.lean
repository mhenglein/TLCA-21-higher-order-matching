import ChoiceSingle

/-! Even with an arbitrary finite list of gates, higher-order
postprocessing, and free use of both callbacks, a first-order
selection interface is insufficient for the pair. -/
namespace Matching.Choice

open Examples
open Counting (R)

inductive Available : (a : Ty) → Obj a → Obj a → Prop
  | arg : Available R k₁ k₂
  | last : Available R l l
  | gate {a : Ty} (t : Tm Inputs a) (h : Fires a (eval rigid first t)) :
      Available a (eval rigid first t) (eval rigid second t)

variable {a : Ty} {v w : Obj a} {Γ : Ctx}

theorem simulate (h : Available a v w) :
    ∃ u : Tm [R,R] a, eval rigid old u = v ∧ eval rigid new u = w := by
  cases h with
  | arg => exact ⟨.var .vz,rfl,rfl⟩
  | last => exact ⟨.var (.vs .vz),rfl,rfl⟩
  | gate t h =>
    have p := from_test t h
    obtain ⟨u,e⟩ := projection_term p
    have z (r : Assignment Tree [R,R]) :
        eval rigid r (ren (Γ := []) (fun j => nomatch j) u) = mean u := by
      rw [eval_ren]
      unfold mean
      congr 1
      funext _ j; cases j
    rw [gate t p]
    exact ⟨_,(z old).trans e,(z new).trans e⟩

theorem transfer (e r : Assignment Tree Γ)
    (h : ∀ {a} (j : Var Γ a), Available a (e j) (r j)) (t : Tm Γ A) :
    eval rigid e t 3 = f (g x) 3 → eval rigid r t 3 = g (g x) 3 := by
  let σ : Sub Γ [R,R] := fun j => Classical.choose (simulate (h j))
  have z := double (sub σ t)
  have s : (fun b (j : Var Γ b) => eval rigid old (σ j)) = @e :=
    funext fun _ => funext fun j => (Classical.choose_spec (simulate (h j))).1
  have q : (fun b (j : Var Γ b) => eval rigid new (σ j)) = @r :=
    funext fun _ => funext fun j => (Classical.choose_spec (simulate (h j))).2
  simp only [eval_sub,s,q] at z
  exact z

def ThroughGates (t : Tm [] Want) :=
  ∃ (Γ : Ctx) (e r : Assignment Tree Γ) (u : Tm Γ A),
    (∀ {a} (j : Var Γ a), Available a (e j) (r j)) ∧
    mean t Y k₁ l 3 = eval rigid e u 3 ∧ mean t Z k₂ l 3 = eval rigid r u 3

theorem necessary (t : Tm [] Want)
    (p : Conv (call t leftDuo kTerm) outer) (q : Conv (call t rightDuo kAgain) inner) :
    ¬ThroughGates t := by
  rintro ⟨Γ,e,r,u,h,b,c⟩
  have a := p.same_nf
  have d := q.same_nf
  rw [open_call] at a d
  have z := transfer e r h u (b.symm.trans a)
  have bad : g (g x) 3 = g x 3 := z.symm.trans (c.symm.trans d)
  cases bad

theorem separation :
    Want.order = 5 ∧
    (∃ t, Conv (call t leftDuo kTerm) outer ∧ Conv (call t rightDuo kAgain) inner) ∧
    ¬∃ t, Conv (call t leftDuo kTerm) outer ∧ Conv (call t rightDuo kAgain) inner ∧
      ThroughGates t :=
  ⟨rfl,⟨useBoth,works⟩,fun ⟨t,h,k,w⟩ => necessary t h k w⟩

end Matching.Choice
