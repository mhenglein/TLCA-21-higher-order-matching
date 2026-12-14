import TwinCapture

namespace Matching.Twin.GroundProbe

open Examples
open Counting (D R)
open Choice (Duo Want)

variable {Γ : Ctx} {a b : Ty} {e f : Assignment Marks Γ}

theorem advance {t : Tm Γ (a ⇒ b)} {u : Tm Γ a} (w : Window e f)
    (l : Outcome e f t) (r : a.order ≤ 3 → Linked e f u ∨ Capture u) :
    Outcome e f (.app t u) := by
  rcases l with p|⟨p,q⟩|⟨p,h⟩|v
  · exact raw u w p
  · right; left
    simp only [Silent,eval,p,q,dim,and_self]
  · obtain ⟨g,z⟩ := Nat.max_le.mp p
    rcases r (Nat.le_of_succ_le_succ g) with k|k
    · exact .inr (.inr (.inl ⟨z,h _ _ k⟩))
    · exact .inr (.inr (.inr (.right k)))
  · exact .inr (.inr (.inr (.left v)))

theorem locate (t : Tm Γ a) (w : Window e f) :
    (Long t → a.order ≤ 3 → Linked e f t ∨ Capture t) ∧
    (Head t → Outcome e f t) := by
  induction t with
  | var j =>
    have v : Outcome e f (.var j) :=
      (w.ok j).imp_right (fun p => .inr (.inl p))
    exact ⟨by intro l _; cases l; exact outcome v,fun _ => v⟩
  | con j =>
    exact ⟨fun _ _ => .inl (dim_pair _),fun _ => .inr (.inl ⟨rfl,rfl⟩)⟩
  | app t u ih iu =>
    have p (h : Head (.app t u)) : Outcome e f (.app t u) := by
      cases h with
      | app l r => exact advance w ((ih w).2 l) ((iu w).1 r)
    exact ⟨by intro l _; cases l with | base k => exact outcome (p k),p⟩
  | lam t ih =>
    refine ⟨?_,by intro h; cases h⟩
    intro h o
    cases h with
    | lam l =>
      obtain ⟨p,q⟩ := Nat.max_le.mp o
      by_cases v : Capture t
      · exact .inr (.under v)
      left
      intro x y h
      exact ((ih (w.enter (Nat.le_of_succ_le_succ p) h)).1 l q).resolve_right v

end Matching.Twin.GroundProbe
