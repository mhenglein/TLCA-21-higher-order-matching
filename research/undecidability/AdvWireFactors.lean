import AdvWire

/-! Fixing both probes forces one factor in a product and every
factor in a composition. The single-probe comparisons are weaker. -/
namespace Matching.Adversary.Arena.Paths

open Probe
open Probe.Level (one two big)
variable {D I R : Type} {n d : Nat}

variable {f g : Wire} {x : Level}

theorem id_fix : Fix id := ⟨rfl,rfl⟩

theorem fixed_never (x : Level) : ¬ Fix (fun _ => x) := by
  intro h
  cases h.1.symm.trans h.2

theorem mul_two (x y : Level) :
    x.mul y = two ↔ (x = two ∧ y = one) ∨ (x = one ∧ y = two) := by
  cases x <;> cases y <;> decide

theorem factors (p : Fix (times f g)) :
    (Fix f ∧ ¬Open g) ∨ (¬Open f ∧ Fix g) := by
  obtain ⟨u,v⟩ := (mul_cold _ _).mp p.1
  rcases (mul_two _ _).mp p.2 with ⟨x,y⟩|⟨x,y⟩
  · exact Or.inl ⟨⟨u,x⟩,fun k => k y⟩
  · exact Or.inr ⟨fun k => k x,⟨v,y⟩⟩

theorem comp_fixes (s : Shape f) (p : Fix (f ∘ g)) : Fix f ∧ Fix g := by
  cases s with
  | blank => cases p.2
  | direct => exact ⟨id_fix,p⟩
  | raised =>
    have k : boost (g two) = two := p.2
    cases e : g two <;> rw [e] at k <;> cases k
  | hot h => exact (h _ p.1).elim

theorem comp_opens (s : Shape f) (p : Open f) (q : Open g) : Open (f ∘ g) :=
  s.opens p q

theorem comp_cold (s : Shape f) (p : Open f) (q : (f ∘ g) one = one) :
    f one = one ∧ g one = one := by
  have h : g one = one := Classical.byContradiction fun k => s.opens p k q
  exact ⟨(congrArg f h.symm).trans q,h⟩

theorem comp_out (s : Shape f) (p : f x ≠ one) : Open f := by
  apply Classical.byContradiction
  intro h
  rw [s.shut h] at p
  exact p rfl

theorem comp_live (s : Shape f) (p : Live (f ∘ g)) : Live f ∧ Live g := by
  have a : Open f := comp_out s (x := g two) p.2
  obtain ⟨u,v⟩ := comp_cold s a p.1
  exact ⟨⟨u,a⟩,v,fun e => p.2 ((congrArg f e).trans u)⟩

theorem prod_hot : (f x).mul (g x) ≠ one ↔ f x ≠ one ∨ g x ≠ one := by
  rw [Ne,mul_cold]
  by_cases a : f x = one <;> simp [a]

theorem prod_live (p : Live (times f g)) : Live f ∨ Live g := by
  obtain ⟨u,v⟩ := (mul_cold _ _).mp p.1
  exact (prod_hot.mp p.2).imp (fun h => ⟨u,h⟩) (fun h => ⟨v,h⟩)

end Matching.Adversary.Arena.Paths
