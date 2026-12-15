import SixBill

/-! Apply support to a minimum-price body. This argument has no order bound. -/
namespace Matching.OnceSix
open OnceFive
open Visibility (heads)
variable {Γ Δ : Ctx} {a : Ty}

def cost (A : Sub Γ Δ) (t : Tm Γ a) : Nat := (gauge a).read (price (rates A) t)

theorem cheaper {t v : Tm Γ a} (A : Sub Γ Δ) (k : Nat)
    (d : Gap a k (price (rates A) t) (price (rates A) v)) :
    k + cost A v ≤ cost A t := (measures _).2 k _ _ d

theorem least {α : Type} (f : α → Nat) (p : α → Prop) (x : α) (q : p x) :
    ∃ y, p y ∧ ∀ z, p z → f y ≤ f z := by
  suffices h : ∀ n : Nat, ∀ v, p v → f v = n → ∃ y, p y ∧ ∀ z, p z → f y ≤ f z from
    h _ x q rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro v r e
    by_cases s : ∃ z, p z ∧ f z < n
    · obtain ⟨z,w,k⟩ := s
      exact ih _ k z w rfl
    · exact ⟨v,r,fun z h => e.symm ▸ Nat.le_of_not_lt (fun k => s ⟨z,h,k⟩)⟩

/-- Only parameter sites, never entire subtrees, are replaced.
The minimum is taken over arbitrary bodies, including redexes. -/
theorem essential (A : Sub Γ Δ) (pure : ∀ {b} (i : Var Γ b), Uses [] (A i))
    (t : Tm Γ a) (u : Uses [] t) :
    ∃ (v : Tm Γ a) (K : List Nat), Uses [] v ∧ Conv (sub A v) (sub A t) ∧
      Normal v ∧ K.length ≤ heads (nf (sub A t)) ∧ bill Γ.length K 0 v = 0 := by
  obtain ⟨v,⟨w,e⟩,min⟩ := least (cost A) (fun r => Uses [] r ∧ Conv (sub A r) (sub A t))
    t ⟨u,.refl _⟩
  have rate := initial A
  have n : Normal v := by
    rcases beta_step v w with n|⟨y,o,k,d⟩
    · exact n
    · have h := min y ⟨o,(k.symm.subst A).trans e⟩
      have s := cheaper A 1 (d _ _ rate.2.1)
      omega
  obtain ⟨K,l,q⟩ := restore A e
  refine ⟨v,K,w,e,n,l,?_⟩
  have p := min _ ⟨mix_used K 0 v w (fun i => sub blank (A i))
    (fun i => sub_used (A i) (pure i) _ fun _ => spare_used _ _),q⟩
  have d := cheaper A _ (switch_gap (K := K) v 0 rate)
  omega

end Matching.OnceSix
