import RelayMasks

/-! Ordinary evaluation preserves the size and support invariants.
This includes both rigid symbols and blank interpretations. -/
namespace Matching.Relay

open Profile (Mask)

abbrev Suits (Γ : Ctx) := Mask → Deck Γ
abbrev Hands := Mask → Kit Image

def Safe (a : Ty) (v : Family a) := (∀ m, Real a (v m)) ∧ Good a v

variable {Γ : Ctx} {a b : Ty} {x : Family a} {g : Family (a ⇒ b)}

theorem Safe.paint (h : Safe a x) (s : Paint) : Safe a (fun m => Relay.paint (x m) s) :=
  ⟨fun m => (h.1 m).painted s,h.2.paint s⟩

theorem Safe.use (h : Safe (a ⇒ b) g) (p : Safe a x) :
    Safe b (fun m => Relay.use (g m) (x m)) :=
  ⟨fun m => (h.1 m).ap (p.1 m),h.2.use p.1 p.2⟩

theorem Safe.symbol (a : Ty) (j : Nat) : Safe a (fun _ => symbols a j) :=
  ⟨fun _ => named _ _,named_good _ _ _⟩

theorem Safe.name (a : Ty) (s : Spine) (l : Ink) : Safe a (fun _ => origin a s l) :=
  ⟨fun _ => .name _ _ _,named_good _ _ _⟩

theorem Safe.blank (a : Ty) : Safe a (fun _ _ => emptyPoint a) :=
  ⟨fun _ => .void _,void_good _⟩

theorem safe_run (t : Tm Γ a) (C : Hands) (e : Suits Γ) (d : Nat)
    (r : ∀ b j, Safe b (fun m => C m b j))
    (h : ∀ {b} (i : Var Γ b) k, Safe b (fun m => e m i k)) :
    Safe a (fun m => run (C m) (e m) d t) := by
  induction t generalizing C d with
  | var i => exact h i d
  | con j => exact r _ j
  | app f x l k => exact (l C e d r h).use (k C e (d+1) r h)
  | lam t ih =>
    refine ⟨fun m => Real.term _ _ _ _ (fun b j => (r b j).1 m)
      (fun i k => (h i k).1 m),?_⟩
    intro p v s q
    simp only [paint_run,run_lam]
    apply (ih _ _ _ (fun b j => (r b j).paint p) ?_).2
    intro _ j k
    cases j with
    | vz => exact ⟨s,q⟩
    | vs i => exact (h i k).paint p

end Matching.Relay
