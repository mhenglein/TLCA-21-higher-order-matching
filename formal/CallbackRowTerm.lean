import CallbackVector

namespace Matching.Callback

open CompleteHead (Clean)

abbrev Args (Γ : Ctx) (i m : Nat) := Vec m (Tm Γ (K i))

def cells (e : Env Γ) (w : Args Γ i m) : Row m :=
  fun j => value false e (w j)

def table (e : Env Γ) (w : Args Γ i m) (j : Fin m) (X : Batch Γ (K i)) : Rows m :=
  fun k => cells e (vary w j (X k))

def replaceAt (y : Var Γ (H i m)) (g : Panel Γ i m) (w : Args Γ i m) (j : Fin m)
    (n : Nat) (X : Batch Γ (K i)) : Batch Γ (O i) :=
  extra (fun k => feed (.var y) (vary w j (X k))) n (feed (program g j) w)

variable {Γ : Ctx} {m n i d : Nat} {B : Labels Γ} {A : Sig} {e : Env Γ}
  {w : Args Γ i m} {j : Fin m} {X : Batch Γ (K i)}

theorem eval_rows (e : Env Γ) (f : Tm Γ (H i m)) (w : Args Γ i m) :
    value false e (feed f w) = host (value false e f) (cells e w) :=
  feed_app _ _ _ _

theorem vary_input (h : Input B d e)
    (q : Sound B n X) :
    Changes i d j (table e w j X) := by
  constructor
  · exact fun _ _ => (h.trust _).real
  · intro k p g
    unfold table cells
    rw [vary_off _ _ g,vary_off _ _ g]
  · have v : (fun k => table e w j X k j) = readings e X := by
      funext k; unfold table cells readings; rw [vary_at]
    rw [v]
    exact ((q d e h).1 (Nat.le_refl 3)).tests

theorem initial (e : Env Γ) (u : X none = w j) :
    table e w j X none = cells e w := by
  unfold table
  rw [u,vary_same]

theorem charge_swap {y : Var Γ (H i (m+1))} {g : Panel Γ i (m+1)}
    (p : B y = .bank g) (v : Args Γ i (m+1)) (k : Fin (m+1)) :
    Drop B (feed (program g k) v) (feed (.var y) v) := by
  apply Drop.applyAll
  intro r s h
  have q : Charge r (B y) (s y) := h.2 y
  rw [p] at q
  exact q k

theorem Edits.bank {y : Var Γ (H i (m+1))} {g : Panel Γ i (m+1)}
    {v : Args Γ i (m+1)} {k : Fin (m+1)}
    (p : B y = .bank g) (clean : ∀ j, Clean A true (v j))
    (h : Edits A B true n (v k) X) :
    Edits A B true (n+1) (feed (.var y) v) (replaceAt y g v k n X) := by
  have r := Edits.choose (f := .var y) (b := O i) ⟨.inl rfl,trivial⟩ clean h
  have c := clean_feed (f := program g k)
    ⟨CompleteHead.relaxed (clean_program A g k).1,(clean_program A g k).2⟩ clean
  exact r.endAt.add ⟨CompleteHead.at_atom c.1,c.2⟩ (charge_swap p v k)

end Matching.Callback
