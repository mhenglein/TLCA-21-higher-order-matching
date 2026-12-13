import Signals

/-! Parametricity with an arbitrary collection of binary inputs.
    A ground output is constant or one of those inputs. -/
namespace Matching.Cellular

variable {X I : Type} {Γ : Ctx} {a b : Ty}

def Route (R : (X → Bool) → Prop) : (a : Ty) → (X → V a) → Prop
  | .atom _, f => R f
  | .arr a b, f => ∀ v : X → V a, Route R a v → Route R b (fun x => f x (v x))

def Includes (R : (X → Bool) → Prop) := ∀ b, R (fun _ => b)

theorem routed_zero {R : (X → Bool) → Prop} (p : Includes R) (a : Ty) :
    Route R a (fun _ => zero a) := by
  induction a with
  | atom => exact p false
  | arr _ _ _ ih => exact fun _ _ => ih

theorem routed_term {R : (X → Bool) → Prop} (p : Includes R)
    (t : Tm Γ a) (e : X → Assignment Bits Γ)
    (h : ∀ {b} (j : Var Γ b), Route R b (fun x => e x j)) :
    Route R a (fun x => eval off (e x) t) := by
  induction t with
  | var j => exact h j
  | con => exact routed_zero p _
  | app f u l r => exact l e h _ (r e h)
  | lam t ih =>
    rw [Route]
    intro v q
    apply ih (fun x => extend (v x) (e x))
    intro b j
    cases j with
    | vz => exact q
    | vs j => exact h j

theorem Real.routed {v : V a} (h : Real a v) {R : (X → Bool) → Prop} (p : Includes R) :
    Route R a (fun _ => v) := by
  induction h with
  | bit _ b => exact p b
  | term t e _ ih => exact routed_term p t (fun _ => e) ih

def Selects (f : (I → Bool) → Bool) :=
  (∃ b, ∀ v, f v = b) ∨ ∃ j, ∀ v, f v = v j

theorem constants : Includes (Selects (I := I)) := fun b => Or.inl ⟨b,fun _ => rfl⟩

theorem coordinates (j : I) : Selects (I := I) (fun v => v j) :=
  Or.inr ⟨j,fun _ => rfl⟩

theorem Selects.mono {f : (I → Bool) → Bool} (s : Selects f)
    {v w : I → Bool} (h : ∀ j, Imp (v j) (w j)) : Imp (f v) (f w) := by
  rcases s with ⟨b,l⟩ | ⟨j,l⟩
  · rw [l,l]; exact fun e => e
  · rw [l,l]; exact h j

end Matching.Cellular
