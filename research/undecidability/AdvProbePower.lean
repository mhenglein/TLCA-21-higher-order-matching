import AdvProbeWorld

/-! Powers of a unary family stay uniform. Their exponent may
depend on the tape as long as its capped value is uniform. -/
namespace Matching.Adversary.Probe

open Trim
open Powers (Model dark Counts nil offset Tape count power)
open Trace (Base)
open Arena (Data Language Row)
variable {R I J D : Type} {G : Gates R} {a b : Ty} {n d : Nat} {Γ Δ : Ctx}

theorem Ground.like {u v : Family R I o} (p : Ground G u)
    (h : ∀ z t, cap (v z t) = cap (u z t)) : Ground G v := by
  obtain ⟨j,c,k,f⟩ := p
  exact ⟨j,c,k,fun z t => (h z t).trans (f z t)⟩

theorem Ground.rename {u : Family R I o} (p : Ground G u) (ρ : Nat → Nat) :
    Ground G (fun z t => u z (t ∘ ρ)) := by
  obtain ⟨j,c,k,f⟩ := p
  exact ⟨ρ j,c,k,fun z _ => f z _⟩

theorem Level.inj {x y : Level} (h : x.num = y.num) : x = y :=
  x.onto.symm.trans ((congrArg Level.of h).trans y.onto)

def Delivers (v : Family R I C) (f : Formula R I) :=
  ∀ z t, ∃ x : Pos, v z t = count x.val ∧ grade x = f z.1 (grades z.2)

theorem iterates {v : Family R I C} {f : Formula R I}
    (h : Delivers v f) (p : Circuit G f) : Safe G C v := by
  constructor
  · intro z t
    obtain ⟨x,e,_⟩ := h z t
    rw [e]
    exact closed_regular (count_closed _)
  intro τ u l g ρ x _ b
  have a : Safe G U u := ⟨l,g⟩
  rcases unary (a.rename ρ) with ⟨w,k,e⟩|⟨c,k,e⟩
  · apply k.like
    intro z t
    obtain ⟨⟨i,hi⟩,q,_⟩ := h z ((t ∘ ρ) ∘ τ)
    dsimp only at q ⊢
    rw [q]
    cases i with
    | zero => cases hi
    | succ i => exact e z t _
  · let u' (z : Point R I) := f z.1 (grades z.2)
    have j : Cost G (fun z => (u' z).num) :=
      Or.inr ⟨u',⟨f,p,fun _ => rfl⟩,fun z => Nat.min_eq_left (u' z).bound⟩
    apply (Ground.move b (j.mul k)).like
    intro z t
    obtain ⟨i,q,r⟩ := h z ((t ∘ ρ) ∘ τ)
    dsimp only
    rw [q]
    apply (cap_iterate _ _ (e z t) i.val (x z t)).trans
    apply cap_shift rfl
    apply min_mul _ rfl
    exact (grade_num i).symm.trans ((congrArg Level.num r).trans (Nat.min_eq_left (u' z).bound).symm)

theorem input (i : I) : Safe G (I := I) C (fun z _ => count (z.2 i).val) :=
  iterates (fun z _ => ⟨z.2 i,rfl,rfl⟩) (.input i)

theorem unit_good : Good G (I := I) C (fun _ _ => count 0) :=
  fun _ _ _ _ _ _ _ k => k

theorem count_bottom (n : Nat) : count n Powers.up none = none := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Powers.up ih

end Matching.Adversary.Probe
