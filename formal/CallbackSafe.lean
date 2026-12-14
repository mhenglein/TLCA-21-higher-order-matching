import CallbackPart

namespace Matching.Callback

abbrev Batch (Γ : Ctx) (a : Ty) := Mode → Tm Γ a

def readings (e : Env Γ) (X : Batch Γ a) : Family a := fun k => value false e (X k)

def Sound (B : Labels Γ) (n : Nat) (X : Batch Γ a) :=
  ∀ d (e : Env Γ), Input B d e →
    (a.order ≤ 3 → Static (List.range n) a d (readings e X)) ∧ Paid (read (readings e X))

variable {Γ : Ctx} {a b : Ty} {B : Labels Γ} {e : Env Γ} {d n i : Nat}
  {E : List Nat} {X : Batch Γ a} {Y : Batch Γ b} {x : Family a}

theorem Strong.ordinary (h : Strong E a d x) (p : a.order ≤ 3) : Static E a d x := by
  induction a generalizing d with
  | atom => exact h
  | arr a b _ ih =>
    obtain ⟨t,u⟩ := Nat.max_le.mp p
    refine ⟨h.real,?_⟩
    intro n le v r _
    exact ih ((h.more le).apply (trusted_low r (Nat.le_of_succ_le_succ t) _)) u

theorem Static.readable (h : Static E a d x) : Safe E (read x) := by
  induction a generalizing d with
  | atom => exact Strong.safe h
  | arr a b _ ih =>
    exact quote_safe h.real
      (ih (h.2 _ (Nat.le_succ d) _ (new_valid d a).real (new_cold d a)))

theorem fixed_values (h : Fixed E X) (e : Env Γ) : Fixed E (readings e X) :=
  fun j u => congrArg (value false e) (h j u)

theorem Sound.ground {V : Batch Γ (O i)} (h : Fixed (List.range n) V)
    (p : ∀ d (e : Env Γ), Input B d e → Paid (readings e V)) : Sound B n V := by
  intro d e u
  have t := p d e u
  exact ⟨fun _ => ⟨fun k => (u.trust _).real,fixed_values h e,t⟩,t⟩

theorem Sound.low
    (h : ∀ d (e : Env Γ), Input B d e → Static (List.range n) a d (readings e X)) :
    Sound B n X := by
  intro d e u
  have w := h d e u
  exact ⟨fun _ => w,w.readable.2⟩

theorem Sound.high (p : ¬ a.order ≤ 3)
    (h : ∀ d (e : Env Γ), Input B d e → Paid (read (readings e X))) :
    Sound B n X :=
  fun _ _ u => ⟨fun g => False.elim (p g),h _ _ u⟩

end Matching.Callback
