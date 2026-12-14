import TwinFactor

namespace Matching.Twin.GroundProbe

open Examples
open Counting (D R)
open Choice (Duo Want)

/-- In the opened body the variable of level one is the
first child. A hit records a literal application to a unary
argument that cannot be factored through ground samples. -/
inductive Capture : {Γ : Ctx} → {a : Ty} → Tm Γ a → Prop
  | hit {Γ : Ctx} (j : Var Γ R) (i : j.level = 1) (u : Tm Γ D)
       (p : ¬ Factors u) (q : ∃ k ∈ Live.refs u, 3 ≤ k) : Capture (.app (.var j) u)
  | left {Γ a b} {t : Tm Γ (a ⇒ b)} {u : Tm Γ a} :
      Capture t → Capture (.app t u)
  | right {Γ a b} {t : Tm Γ (a ⇒ b)} {u : Tm Γ a} :
      Capture u → Capture (.app t u)
  | under {Γ a b} {u : Tm (a :: Γ) b} : Capture u → Capture (.lam u)

variable {Γ : Ctx} {a b : Ty} {e f : Assignment Marks Γ}

def Linked (e f : Assignment Marks Γ) (t : Tm Γ a) :=
  Pair a (eval muted e t) (eval muted f t)

def Silent (e f : Assignment Marks Γ) (t : Tm Γ a) :=
  eval muted e t = dim a ∧ eval muted f t = dim a

def Outcome (e f : Assignment Marks Γ) (t : Tm Γ a) :=
  Raw e f t ∨ Silent e f t ∨ (a.order ≤ 4 ∧ Linked e f t) ∨ Capture t

theorem outcome {t : Tm Γ (.atom i)} (p : Outcome e f t) : Linked e f t ∨ Capture t := by
  rcases p with r|⟨h,k⟩|⟨_,y⟩|v
  · cases r
  · left
    unfold Linked
    rw [h,k]
    exact dim_pair _
  · exact .inl y
  · exact .inr v

theorem raw {t : Tm Γ (a ⇒ b)} (u : Tm Γ a) (p : Window e f)
    (h : Raw e f t) : Outcome e f (.app t u) := by
  cases h with
  | key j i x y =>
    by_cases w : Factors u
    · refine .inr (.inr (.inl ⟨by decide,?_⟩))
      simp only [Linked,eval,x,y]
      exact sampled (w.stable p)
    · exact .inr (.inr (.inr (.hit j i u w (live w))))

end Matching.Twin.GroundProbe
