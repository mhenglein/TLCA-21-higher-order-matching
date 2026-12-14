import StretchSpan

namespace Matching.StretchOps

open Callback
open CompleteHead (Clean)

def Good (A : Sig) (M : Nat) (B : Labels Γ) : {a : Ty} → Tm Γ a → Prop
  | .atom _, t => Way A M B t
  | a ⇒ _, f => ∀ t : Tm Γ a, Way A M B t → Good A M B (.app f t)

def Regular (A : Sig) (M : Nat) (B : Labels Γ) (t : Tm Γ a) :=
  ∃ n, ∃ X : Batch Γ a, Edits A B false n t X ∧ span B t ≤ n*M ∧
    ∀ d (e : Env Γ), Inputs B d e → Strong (List.range n) a d (readings e X)

variable {Γ : Ctx} {a b : Ty} {M : Nat} {B : Labels Γ} {A : Sig}
  {f : Tm Γ (a ⇒ b)} {t : Tm Γ a}

theorem Regular.start (p : Clean A false t) (l : span B t = 0) :
    Regular A M B t :=
  ⟨_,_,Edits.same p B,by rw [l]; exact Nat.zero_le _,fun _ _ h => h.trust t _⟩

theorem Regular.step (p : Regular A M B f) (q : Way A M B t) (u : a.order ≤ 2) :
    Regular A M B (.app f t) := by
  obtain ⟨n,F,v,c,r⟩ := p
  obtain ⟨k,X,w,s,g⟩ := q.small u
  rcases Nat.le_total k n with l | l
  · exact ⟨_,_,v.left w.original,Nat.le_trans (span_step B f t) (Nat.max_le.mpr
      ⟨c,Nat.le_trans g (Nat.mul_le_mul_right _ l)⟩),
      fun d e h => (r d e h).apply (h.trust t _)⟩
  · exact ⟨_,_,w.right v.original,Nat.le_trans (span_step B f t) (Nat.max_le.mpr
      ⟨Nat.le_trans c (Nat.mul_le_mul_right _ l),g⟩),
      fun d e h => (h.trust f _).apply (s d e h)⟩

theorem Regular.finish (p : Regular A M B t) (u : a.order ≤ 3) : Good A M B t := by
  induction a with
  | atom i =>
    obtain ⟨n,X,v,c,r⟩ := p
    exact ⟨_,_,v.endAt,(fun _ _ h _ => r _ _ h),c⟩
  | arr a b _ ih =>
    obtain ⟨l,h⟩ := Nat.max_le.mp u
    exact fun _ q => ih (p.step q (Nat.le_of_succ_le_succ l)) h

theorem Good.host {t : Tm Γ (H i m)}
    (g : ∀ v : Args Γ i m, (∀ j, Way A M B (v j)) → Way A M B (feed t v)) :
    Good A M B t := by
  induction m with
  | zero => exact g Fin.elim0 (fun j => Fin.elim0 j)
  | succ m ih =>
    intro u h
    apply ih
    intro w p
    apply g (Fin.cases u w)
    intro j
    cases j using Fin.cases with
    | zero => exact h
    | succ j => exact p j

theorem Good.skip (h : Clean A false t) (p : stops B t = true) (l : span B t = 0) :
    Good A M B t := by
  induction a with
  | atom =>
    exact ⟨_,_,(Edits.same h B).endAt,fun _ _ r _ => r.trust t _,
      by rw [l]; exact Nat.zero_le _⟩
  | arr a b _ ih =>
    intro u w
    exact ih (t := .app t u)
      ⟨⟨.inl rfl,h.1,w.clean.1⟩,h.2,w.clean.2⟩ p (by rw [span,p];rfl)

end Matching.StretchOps
