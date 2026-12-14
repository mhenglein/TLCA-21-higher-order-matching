import CallbackGreedy

/-! A classification uniform in all callbacks and in the values
bound inside the host. Applications of rigid heads may hide
arbitrarily complicated reentry. -/
namespace Matching.Callback

abbrev Scene (m n : Nat) (α : Type) := Bool → Row m → Vector n → α

inductive Track (i : Nat) {m n : Nat} (T : Scene m n Cell) : Prop
  | rigid (w : Word m)
      (reach : ∀ x, Visits w (fun r => T false r x))
      (tag : ∀ d r, Full i d r → ∀ x, Shadow d r w (T true r x))
  | leaf (w : Word m) (z : Cell) (eq : ∀ r x, T false r x = along r w z)
  | localAt (w : Word m) (p : Fin n) (eq : ∀ r x, T false r x = along r w (x p))
  | turn (a : Word m) (p : Fin m) (b : Word m)
      (eq : ∀ r x, T false r x = pivot r a p b)

def stack (x : Cell) (v : Vector n) : Vector (n+1) := Fin.cases x v

variable {m n i : Nat} {T : Scene m n Cell} {F : Scene m n Unary}

theorem Track.call (j : Fin m)
    (p : Track i (fun c r (x : Vector (n+1)) =>
      run (F c r (fun t => x t.succ)) (x 0))) :
    Track i (fun c r x => ask (r j) (F c r x)) := by
  cases p with
  | rigid w v h =>
    refine .rigid (j :: w) ?_ ?_
    · intro x
      exact gate_call (F := fun r => F false r x) (fun z => v (stack z x)) _
    · intro d r u x
      exact enter_shadow (f := F true r x) u _ fun z => h _ _ u (stack z x)
  | leaf w z h =>
    refine .leaf (j :: w) z ?_
    intro r x
    have e : F false r x = reset (along r w z) :=
      eta_unary (fun t => h r (stack t x))
    rw [e]
    rfl
  | localAt w k h =>
    cases k using Fin.cases with
    | zero =>
      refine .turn [] j w ?_
      intro r x
      have e : F false r x = chain r w := eta_unary (fun t => h r (stack t x))
      rw [e]
      rfl
    | succ k =>
      refine .localAt (j :: w) k ?_
      intro r x
      have e : F false r x = reset (along r w (x k)) :=
        eta_unary (fun t => h r (stack t x))
      rw [e]
      rfl
  | turn a p b h =>
    refine .turn (j :: a) p b ?_
    intro r x
    have e : F false r x = reset (pivot r a p b) :=
      eta_unary (fun t => h r (stack t x))
    rw [e]
    rfl

theorem Track.applied (h : ∀ r x, (T true r x).1.lit = true) : Track i T :=
  .rigid [] (fun _ _ _ _ _ e => nomatch e)
    (fun _ _ _ _ => ⟨fun _ => h _ _,fun f => False.elim (f (empty_open _ _))⟩)

end Matching.Callback
