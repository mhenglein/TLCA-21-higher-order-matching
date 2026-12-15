import SixCost
import OnceFive

/-! Every body containing a beta redex admits a strictly cheaper
convertible one, with the same restriction on spare symbols. -/
namespace Matching.OnceSix
open OnceFive
variable {Γ Δ : Ctx} {a b : Ty} {i j : Nat}

def Clear : {Γ : Ctx} → {a : Ty} → Tm Γ a → Prop
  | _, _, .lam _ => False
  | _, _, _ => True

def Normal : {Γ : Ctx} → {a : Ty} → Tm Γ a → Prop
  | _, _, .var _ | _, _, .con _ => True
  | _, _, .app f s => Clear f ∧ Normal f ∧ Normal s
  | _, _, .lam t => Normal t

theorem spare_used (Γ : Ctx) (a : Ty) : Uses [] (spare Γ a) := by
  induction a generalizing Γ with
  | atom i => exact Or.inr ⟨i,rfl,rfl⟩
  | arr _ _ _ ih => exact ih _

theorem sub_used (t : Tm Γ a) (u : Uses [] t) (σ : Sub Γ Δ)
    (h : ∀ {b} (i : Var Γ b), Uses [] (σ i)) : Uses [] (sub σ t) := by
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
    | vs i => exact used _ (h i) _

theorem beta_gap (t : Tm (a :: Γ) b) (s : Tm Γ a) {e f : Rates Γ} (h : Ordered e f) :
    Gap b 1 (price e (.app (.lam t) s)) (price f (sub (single s) t)) := by
  rw [price_sub]
  have w : (fun {c} (i : Var (a :: Γ) c) => price f (single s i)) =
      @extend Γ a Basis (price f s) f := by
    funext _ i
    cases i <;> rfl
  rw [w]
  exact shrink (premium (priced t (above (priced s h) h)) ((gauge a).read (price e s) + 1))
    (Nat.succ_le_succ (Nat.zero_le _))

def Cheaper (t : Tm Γ a) :=
  ∃ v : Tm Γ a, Uses [] v ∧ Conv t v ∧
    ∀ e f, Ordered e f → Gap a 1 (price e t) (price f v)

theorem head_step {f : Tm Γ (a ⇒ b)} {s : Tm Γ a}
    (p : Uses [] f) (q : Uses [] s) : Clear f ∨ Cheaper (.app f s) := by
  cases f with
  | var | con | app => exact .inl trivial
  | lam t =>
    refine .inr ⟨_, sub_used t p (single s) ?_,.beta _ _,fun _ _ h => beta_gap t s h⟩
    intro _ i
    cases i with
    | vz => exact q
    | vs => trivial

theorem beta_step (t : Tm Γ a) (u : Uses [] t) : Normal t ∨ Cheaper t := by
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

end Matching.OnceSix
