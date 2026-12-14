import StretchCost

namespace Matching.StretchOps

open Callback
open TraceCut (Trial)
open Ground (higher includeFn locate include_locate)

/-- One finite index per functional input. No entry for the length
of the output context or the number of ground parameters. -/
def key (F : Frame) (p : Trial Γ) : Assignment F.Base (higher Γ) :=
  fun j => F.denote (p.give (includeFn j))

def Succeeds (F : Frame) (t : Tm Γ (O i)) (p : Trial Γ) :=
  ∃ c, F.observe (sub p.give t) = some c

def Keep (F : Frame) (B : Labels Γ) (t u : Tm Γ a) :=
  ∀ p : Trial Γ, Inputs B 0 (onTrial p) →
    Positive.Preserves F a p.ctx (F.denote (sub p.give t)) (F.denote (sub p.give u))

variable {Γ : Ctx} {a b : Ty} {i : Nat} {F : Frame} {p q : Trial Γ} {B : Labels Γ}
  {t u : Tm Γ (O i)}

theorem same_input (h : @key Γ F p = @key Γ F q) (j : Var Γ (a ⇒ b)) :
    F.denote (p.give j) = F.denote (q.give j) := by
  have e : F.denote (p.give (includeFn (locate j))) = F.denote (q.give (includeFn (locate j))) :=
    congrFun (congrFun h _) (locate j)
  rwa [include_locate] at e

def joint (F : Frame) (p q : Trial Γ) : Assignment F.Base (Γ ++ p.ctx) :=
  combine (fun j => F.denote (q.give j)) F.env

theorem specialize (h : @key Γ F p = @key Γ F q) (t : Tm Γ a) :
    eval F.interp (joint F p q) (sub (abstractGround p).give t) = F.denote (sub q.give t) := by
  unfold Frame.denote
  simp only [abstractGround,eval_sub]
  congr 1
  funext a j
  cases a with
  | atom => exact at_left _ _ j
  | arr =>
    change eval F.interp (joint F p q) (ren (Choice.right Γ) (p.give j)) = _
    rw [eval_ren]
    have eq : (fun a (x : Var p.ctx a) => joint F p q (Choice.right Γ x)) = @Frame.env F p.ctx := by
      funext _ x
      exact at_right _ _ x
    rw [eq]
    exact same_input h j

theorem restore (h : @key Γ F p = @key Γ F q)
    (e : Conv (sub (abstractGround p).give t) (sub (abstractGround p).give u)) :
    F.denote (sub q.give t) = F.denote (sub q.give u) := by
  rw [← specialize h,← specialize h]
  exact e.semantic _ _

theorem Succeeds.in_pool (h : Succeeds F t p) : nf (sub p.give t) ∈ F.pool := by
  obtain ⟨c,h⟩ := h
  rw [← (F.accurate_nf _).1 _ h]
  change F.read (F.denote (sub p.give t)) p.ctx.length = some c at h
  unfold Frame.read at h
  split at h
  · obtain ⟨q,_,rfl⟩ := Option.map_eq_some_iff.mp h
    exact q.property
  · cases h

end Matching.StretchOps
