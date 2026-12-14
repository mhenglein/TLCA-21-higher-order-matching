import CallbackEntries

namespace Matching.Callback

open Ground (expense)
open CompleteHead (Clean)

def Enough (A : Sig) (M : Nat) (B : Labels Γ) : {a : Ty} → Tm Γ a → Prop
  | .atom _, t => Path A M B t
  | a ⇒ _, f => ∀ t : Tm Γ a, Path A M B t → Enough A M B (.app f t)

def Ordinary (A : Sig) (M : Nat) (B : Labels Γ) (t : Tm Γ a) :=
  ∃ n, ∃ X : Batch Γ a, Edits A B false n t X ∧ expense t ≤ n*M ∧
    ∀ d (e : Env Γ), Input B d e → Strong (List.range n) a d (readings e X)

variable {Γ : Ctx} {a b : Ty} {M : Nat} {B : Labels Γ} {A : Sig}
  {f : Tm Γ (a ⇒ b)} {t : Tm Γ a}

theorem Ordinary.start (p : Clean A false t) (l : expense t = 0) :
    Ordinary A M B t :=
  ⟨_,_,Edits.same p B,by rw [l]; exact Nat.zero_le _,fun _ _ h => h.trust t _⟩

theorem Ordinary.step (p : Ordinary A M B f) (q : Path A M B t) (u : a.order ≤ 2) :
    Ordinary A M B (.app f t) := by
  obtain ⟨n,F,v,c,r⟩ := p
  obtain ⟨k,X,w,s,g⟩ := q.small u
  rcases Nat.le_total k n with l | l
  · exact ⟨_,_,v.left w.original,Nat.max_le.mpr
      ⟨c,Nat.le_trans g (Nat.mul_le_mul_right _ l)⟩,
      fun d e h => (r d e h).apply (h.trust t _)⟩
  · exact ⟨_,_,w.right v.original,Nat.max_le.mpr
      ⟨Nat.le_trans c (Nat.mul_le_mul_right _ l),g⟩,
      fun d e h => (h.trust f _).apply (s d e h)⟩

theorem Ordinary.finish (p : Ordinary A M B t) (u : a.order ≤ 3) : Enough A M B t := by
  induction a with
  | atom i =>
    obtain ⟨n,X,v,c,r⟩ := p
    exact ⟨_,_,v.endAt,Sound.low (fun _ _ h => r _ _ h),c⟩
  | arr a b _ ih =>
    obtain ⟨l,h⟩ := Nat.max_le.mp u
    exact fun _ q => ih (p.step q (Nat.le_of_succ_le_succ l)) h

theorem Enough.host {t : Tm Γ (H i m)}
    (g : ∀ v : Args Γ i m, (∀ j, Path A M B (v j)) → Path A M B (feed t v)) :
    Enough A M B t := by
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

end Matching.Callback
