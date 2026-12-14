import TraceCutWidth

/-! Join two bounded answers in long form. Only the gate needs
the extra allowance for the old context. -/
namespace Matching.TraceCut

open Live (width narrow)

variable {Γ Δ : Ctx} {a : Ty} {i n k d : Nat} {σ : Sub Γ Δ} {φ : Nat → Nat}

theorem shape (t : Tm Γ a) (h : Insert σ φ d n) :
    (Long t → Long (sub σ t)) ∧
    (Head t → ∀ b c, a = b ⇒ c → Head (sub σ t)) := by
  induction t generalizing Δ φ with
  | @var _ a x =>
    cases a with
    | atom => exact ⟨fun _ => (h.ground x).1,by intro _ _ _ e; cases e⟩
    | arr =>
      obtain ⟨j,e,_⟩ := h.moves x
      dsimp only at e
      exact ⟨(by intro l; cases l),fun _ _ _ _ => by rw [sub,e]; exact .var _⟩
  | con => exact ⟨by intro l; cases l; exact .base (.con _),fun _ _ _ _ => .con _⟩
  | lam _ ih =>
    refine ⟨?_,by intro u; cases u⟩
    intro l
    cases l with
    | lam m => exact .lam ((ih h.under).1 m)
  | app f u l r =>
    have t : Head (.app f u) → Head (sub σ (.app f u)) := by
      intro p
      cases p with
      | app v w => exact .app ((l h).2 v _ _ rfl) ((r h).1 w)
    exact ⟨by intro m; cases m with | base v => exact .base (t v),fun v _ _ _ => t v⟩

theorem fits_root (t : Tm Γ a) (h : Insert σ φ d n) (w : narrow k t = true) (u : k + d ≤ n) :
    decide (width (sub σ t) ≤ n) = true :=
  decide_eq_true (Nat.le_trans (added t h)
    (Nat.le_trans (Nat.add_le_add (Live.root w) (Nat.le_refl d)) u))

theorem cost (t : Tm Γ a) (h : Insert σ φ d n) (w : narrow k t = true) (u : k + d ≤ n) :
    narrow n (sub σ t) = true := by
  induction t generalizing Δ φ with
  | @var _ a x =>
    have z := fits_root _ h w u
    cases a with
    | atom => exact (h.ground x).2.1
    | arr =>
      obtain ⟨j,e,_⟩ := h.moves x
      dsimp only at e
      rw [sub,e] at z ⊢
      exact z
  | con => rfl
  | lam _ ih =>
    have z := fits_root _ h w u
    simp only [sub,narrow,Bool.and_eq_true] at w ⊢
    exact ⟨z,ih h.under w.2⟩
  | app _ _ l r =>
    have z := fits_root _ h w u
    simp only [sub,narrow,Bool.and_eq_true] at w ⊢
    exact ⟨z,l h w.2.1,r h w.2.2⟩

def Fits (n : Nat) (t : Tm Γ a) := Long t ∧ narrow n t = true

def limit (Γ : Ctx) (i : Nat) := allowance (Pair Γ i) + Γ.length

theorem combine {g : Gate Γ i} {x y : Tm Γ (.atom i)}
    (r : Fits (allowance (Pair Γ i)) g) (l : limit Γ i ≤ n)
    (p : Fits n x) (q : Fits n y) : Fits n (paste g x y) := by
  have h : Insert (push x (push y vars)) id Γ.length n := by
    constructor
    · intro _ _ j
      cases j with
      | vs j => cases j with
        | vs j => exact ⟨j,rfl,rfl⟩
    · intro _ j
      cases j with
      | vz => exact ⟨p.1,p.2,fun _ w => Live.in_scope (t := x) w⟩
      | vs j =>
        cases j with
        | vz => exact ⟨q.1,q.2,fun _ w => Live.in_scope (t := y) w⟩
        | vs j => exact ⟨.base (.var _),ground_var _ _,fun _ w => Live.in_scope (t := .var j) w⟩
  exact ⟨(shape g h).1 r.1,cost g h r.2 l⟩

end Matching.TraceCut
