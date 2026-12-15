import OnceSix

/-! A version of SixMinimum with a finite input signature. Retain
all input constants in each closed alternative. Only the external
variables are replaced by functions returning ground spares. -/
namespace Matching.OnceSix.Rigid
open OnceFive
open Visibility (heads)
variable {Γ Δ : Ctx} {a b : Ty} {m d : Nat} {K : List Nat} {S : Sig}

theorem renamed (t : Tm Γ a) (p : Uses S t) (ρ : Ren Γ Δ) : Uses S (ren ρ t) :=
  (Ground.ren_shape t ρ p).1

theorem spare_used (Γ : Ctx) (a : Ty) : Uses S (spare Γ a) := by
  induction a generalizing Γ with
  | atom i => exact Or.inr ⟨i,rfl,rfl⟩
  | arr _ _ _ ih => exact ih _

theorem sub_used (t : Tm Γ a) (u : Uses S t) (σ : Sub Γ Δ)
    (h : ∀ {b} (i : Var Γ b), Uses S (σ i)) : Uses S (sub σ t) := by
  induction t generalizing Δ with
  | var i => exact h i
  | con _ => exact u
  | app _ _ l r => exact ⟨l u.1 _ h,r u.2 _ h⟩
  | lam _ ih =>
    rw [sub,Uses]
    apply ih u
    intro _ i
    cases i with
    | vz => trivial
    | vs i => exact renamed _ (h i) _

def Cheaper (t : Tm Γ a) :=
  ∃ v : Tm Γ a, Uses S v ∧ Conv t v ∧
    ∀ e f, Ordered e f → Gap a 1 (price e t) (price f v)

theorem head_step {f : Tm Γ (a ⇒ b)} {s : Tm Γ a}
    (p : Uses S f) (q : Uses S s) : Clear f ∨ Cheaper (S := S) (.app f s) := by
  cases f with
  | var | con | app => exact .inl trivial
  | lam t =>
    refine .inr ⟨_, sub_used t p (single s) ?_,.beta _ _,fun _ _ h => beta_gap t s h⟩
    intro _ i
    cases i with
    | vz => exact q
    | vs => trivial

theorem beta_step (t : Tm Γ a) (u : Uses S t) : Normal t ∨ Cheaper (S := S) t := by
  induction t with
  | var | con => exact .inl trivial
  | lam t ih =>
    rcases ih u with n | ⟨v,l,k,d⟩
    · exact .inl n
    · exact .inr ⟨.lam v,l,k.lam,fun _ _ h => binder fun _ _ _ r => d _ _ (above r h)⟩
  | app f s l r =>
    rcases head_step u.1 u.2 with c|p
    · rcases l u.1 with hf|⟨v,u',k,d⟩
      · rcases r u.2 with hs|⟨v,w,z,m⟩
        · exact .inl ⟨c,hf,hs⟩
        · refine .inr ⟨.app f v,⟨u.1,w⟩,.app (.refl f) z,?_⟩
          intro e g h
          have b := priced f h
          rw [Gap] at b
          exact b 1 _ _ (m e g h)
      · refine .inr ⟨.app v s,⟨u',u.2⟩,.app k (.refl s),?_⟩
        intro e g h
        have b := d e g h
        rw [Gap] at b
        exact b 0 _ _ (priced s h)
    · exact .inr p

theorem mix_used (K : List Nat) (d : Nat) (t : Tm Γ a) (u : Uses S t) (τ : Sub Γ Γ)
    (h : ∀ {b} (i : Var Γ b), Uses S (τ i)) : Uses S (mix K d t vars τ) := by
  induction t generalizing d with
  | var i =>
    rw [mix]
    split
    · trivial
    · exact h i
  | con _ => exact u
  | app _ _ l r => exact ⟨l d u.1 τ h,r (d+1) u.2 τ h⟩
  | lam _ ih =>
    rw [mix,identity_lift,Uses]
    apply ih d u
    intro _ i
    cases i with
    | vz => trivial
    | vs i => exact renamed _ (h i) _

/-- Only parameter sites, never entire subtrees, are replaced.
The minimum is taken over arbitrary bodies, including redexes. -/
theorem essential (A : Sub Γ Δ) (pure : ∀ {b} (i : Var Γ b), Uses S (A i))
    (t : Tm Γ a) (u : Uses S t) :
    ∃ (v : Tm Γ a) (K : List Nat), Uses S v ∧ Conv (sub A v) (sub A t) ∧
      Normal v ∧ K.length ≤ heads (nf (sub A t)) ∧ bill Γ.length K 0 v = 0 := by
  obtain ⟨v,⟨w,e⟩,min⟩ := least (cost A) (fun r => Uses S r ∧ Conv (sub A r) (sub A t))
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

end Matching.OnceSix.Rigid
