import StretchTrial

namespace Matching.StretchOps

open Callback
open CompleteHead (Clean)

/-- Parameters introduced along a low path may be used freely.
A parameter of order at least four can only be a readback name. -/
def bound (Γ : Ctx) (a : Ty) : Label (a :: Γ) a :=
  if e : a.order ≤ 3 then .low e else .rigid a

def under (B : Labels Γ) (a : Ty) : Labels (a :: Γ) := stackL B (bound Γ a)

def cut : {a : Ty} → Label Γ a → Bool
  | _, .rigid _ => true
  | _, .low _ | _, .bank _ => false

def stops (B : Labels Γ) : {a : Ty} → Tm Γ a → Bool
  | _, .var j => cut (B j)
  | _, .con _ => true
  | _, .lam _ => false
  | _, .app f _ => stops B f

/-- Count only until the next cut on each path. -/
def span : {Γ : Ctx} → {a : Ty} → Labels Γ → Tm Γ a → Nat
  | _, _, B, .app f x => if stops B f then 0 else max (span B f) (span B x)
  | _, a ⇒ _, B, .lam t => span (under B a) t + Ground.charge a
  | _, _, _, .var _ | _, _, _, .con _ => 0

def Way (A : Sig) (M : Nat) (B : Labels Γ) (t : Tm Γ a) :=
  ∃ n, ∃ X : Batch Γ a, Edits A B true n t X ∧ Clear B n X ∧ span B t ≤ n*M + blockFee a

variable {Γ : Ctx} {a b : Ty} {n M : Nat} {B : Labels Γ} {A : Sig}
  {t : Tm Γ a} {u : Tm (a :: Γ) b}

theorem local_bound (Γ : Ctx) (a : Ty) : Local (bound Γ a) := by
  unfold bound; split <;> trivial

theorem Way.clean (p : Way A M B t) : Clean A true t := by
  obtain ⟨_,_,h,_⟩ := p
  exact h.original

theorem Way.small (p : Way A M B t) (h : a.order ≤ 2) :
    ∃ n, ∃ X : Batch Γ a, Edits A B true n t X ∧
      (∀ d (e : Env Γ), Inputs B d e → Strong (List.range n) a d (readings e X)) ∧
      span B t ≤ n*M := by
  obtain ⟨n,X,q,s,l⟩ := p
  rw [show blockFee a = 0 from free_second a h,Nat.add_zero] at l
  exact ⟨_,_,q,fun d e u => (s d e u (Nat.le_succ_of_le h)).low h,l⟩

theorem Way.lam (p : Way A M (under B a) u) : Way A M B (.lam u) := by
  obtain ⟨n,Y,w,q,r⟩ := p
  refine ⟨_,_,w.lam (local_bound _ _),?_,?_⟩
  · intro d e i h
    obtain ⟨h₁,h₂⟩ := Nat.max_le.mp h
    refine ⟨fun k => (i.trust _).real,?_⟩
    intro k le z g c
    have s := (i.more le).push (l := bound Γ a) (trusted_low g (Nat.le_of_succ_le_succ h₁)) c
      (by unfold bound; split <;> trivial)
    have eq : (fun j => ap (readings e (lamBatch Y) j) z) = readings (extendBy z e) Y :=
      funext (fun j => value_lam _ _ _)
    rw [eq]
    exact q _ _ s h₂
  · change span (under B a) u + Ground.charge a ≤ _ + (blockFee b + Ground.charge a)
    rw [← Nat.add_assoc]
    exact Nat.add_le_add_right r _

theorem span_step (B : Labels Γ) (f : Tm Γ (a ⇒ b)) (t : Tm Γ a) :
    span B (.app f t) ≤ max (span B f) (span B t) := by
  rw [span]; split <;> omega

end Matching.StretchOps
