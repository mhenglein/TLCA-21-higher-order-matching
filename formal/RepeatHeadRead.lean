import RepeatHeadSwitch

/-! Evaluate the auxiliary syntax using the ordinary support
invariant. The controls have no rigid symbols of their own. -/
namespace Matching.RepeatHead

open Relay
open Profile (Mask full Keeps)
open Visibility (heads)

variable {Γ Δ : Ctx} {a : Ty}

theorem counted_kit (t : Tm Γ a) (e : Staff Γ)
    (h : ∀ {b} (x : Var Γ b) d, Counts b (e x d)) (d : Nat) :
    Counts a (draw (on (kit full) id) e d t) := by
  induction t generalizing d with
  | var j => exact h _ _
  | con j => exact (token _ j).counted
  | app f x ih it =>
    have q := ih e h d
    rw [Counts] at q
    exact q _ (it e h (d+1))
  | lam t ih =>
    intro v k
    rw [draw_lam]
    apply ih
    intro _ x j
    cases x with
    | vz => exact k
    | vs x => exact h x j

def given (σ : Sub Γ Δ) : Deck Γ := fun x _ => inkTerm (σ x)

def result (σ : Sub Γ Δ) (t : Tm Γ a) (m : Mask) :=
  run (kit m) (given σ) 0 t id

def load (σ : Sub Γ Δ) : Assignment Tree Γ :=
  fun x => eval rigid reflectVars (σ x)

theorem read (σ : Sub Γ Δ) (t : Tm Γ a) (m : Mask) :
    (result σ t m).2 = eval (codes m) (load σ) t := by
  unfold result run draw
  change act (codes m) _ 0 t = _
  have e : (fun {a} (x : Var Γ a) (d : Nat) => ((given σ x d) id).2) =
      (fun {_} x (_ : Nat) => load σ x) := by
    funext _ x d
    exact actual _ _
  change act (codes m) (fun x d => ((given σ x d) id).2) 0 t = _
  rw [e]
  exact act_eval _ _ _ _

def showAt (σ : Sub Γ Δ) (t : Tm Γ a) (m : Mask) :=
  (bridge a).down (eval (codes m) (load σ) t) Δ.length

theorem support_down (σ : Sub Γ Δ) (t : Tm Γ a) :
    ∃ L : List Nat, L.length < heads (showAt σ t full) ∧
    ∀ m, Keeps m L → showAt σ t m = showAt σ t full := by
  have h : GoodAt (fun m => down a (result σ t m)) :=
    (good_view a).1 _ (safe_run t kit (fun _ => given σ) 0 (fun a j => (token a j).safe)
      (fun x _ => ink_safe (σ x))).2 id
  have c : Sized (down a (result σ t full)) :=
    (counts_view a).1 _ (counted_kit t (atInk (given σ) id)
      (fun x _ => unmarked 0 .keep (σ x)) 0)
  obtain ⟨u,f,k⟩ := c
  obtain ⟨L,b,p⟩ := h.bound f
  have v (m) : (down a (result σ t m)).2 Δ.length = showAt σ t m := by
    change (bridge a).down (result σ t m).2 Δ.length = _
    rw [read]
    rfl
  rw [k Δ.length,v] at b
  refine ⟨L,b,?_⟩
  intro m l
  rw [← v,← v,p _ l]

end Matching.RepeatHead
