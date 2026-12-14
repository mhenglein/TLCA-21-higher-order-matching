import AdvProbePower

/-! A fresh endpoint isolates numerical input. A result attached to
an older endpoint must be saturated, since the iterator preserves the
fresh failure endpoint. -/
namespace Matching.Adversary.Probe

open Trim
open Powers (Model dark Counts nil offset Tape count power)
open Trace (Base)
open Arena (Data Language Row)
variable {R I J D : Type} {G : Gates R} {a b : Ty} {n d : Nat} {Γ Δ : Ctx}

variable {v : Family R I C}

def Clear (v : Family R I C) := ∀ z t, ∃ i, v z t = count i

theorem read_cost (h : Safe G C v) (p : Clear v) :
    ∃ c, Cost G c ∧ ∀ z t, cap (v z t Powers.up (some 0)) = min (c z) 3 := by
  have k := ((h.app next).rename Nat.succ).app (endpoint 0)
  obtain ⟨j,c,a,q⟩ := k.good
  cases j with
  | zero =>
    refine ⟨c,a,fun z t => ?_⟩
    exact q z (Powers.front (some 0) t)
  | succ j =>
    refine ⟨fun _ => 3,.fixed 3,fun z t => ?_⟩
    have s : cap (v z t Powers.up none) = cap (offset (c z) (t j)) :=
      q z (Powers.front none t)
    apply (show cap (v z t Powers.up (some 0)) = cap (offset (c z) (t j))
      from q z (Powers.front (some 0) t)).trans
    obtain ⟨i,e⟩ := p z t
    rw [e,count_bottom] at s
    exact s.symm

theorem classify (h : Safe G C v) (p : Clear v) :
    (∀ z t, v z t = count 0) ∨ ∃ f, Circuit G f ∧ Delivers v f := by
  obtain ⟨c,a,q⟩ := read_cost h p
  rcases a with k|⟨u,⟨f,b,d⟩,k⟩
  · left
    intro z t
    obtain ⟨i,e⟩ := p z t
    have l := q z t
    rw [e,read_count,k,cap] at l
    rw [e,show i = 0 by omega]
  · refine Or.inr ⟨f,b,?_⟩
    intro z t
    obtain ⟨i,e⟩ := p z t
    have l := (q z t).trans (k z)
    rw [e,read_count,cap] at l
    have y := (u z).positive
    have m : 0 < i := by omega
    exact ⟨⟨i,m⟩,e,(Level.inj ((Level.truncate m).trans l)).trans (d z)⟩

theorem inspect (h : Safe G C v) :
    Silent G (fun z t => v z t id) ∨
    (∃ c : Point R I → Nat, (∀ z, 0 < c z) ∧ ∀ z t x,
      cap (v z t id x) = cap (offset (c z) x)) ∨
    (∀ z t, v z t = count 0) ∨ ∃ f, Circuit G f ∧ Delivers v f := by
  rcases unary (h.app identity) with k|⟨c,k,e⟩
  · exact Or.inl k
  right
  rcases k with l|⟨u,_,q⟩
  · right
    apply classify h
    intro z t
    have r (x) : cap (v z t id x) = cap x := by
      apply (e z t x).trans
      erw [l,Powers.offset_zero]
    exact iterator (h.localDef z t) (cap_small (r _) (by decide)) (cap_small (r _) (by decide))
  · refine Or.inl ⟨c,fun z => ?_,e⟩
    have a := (u z).positive
    have b := q z
    omega

end Matching.Adversary.Probe
