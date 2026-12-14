import AdvCircuit

/-! A ground result has a fixed endpoint and a uniform numerical cost.
Each value used as a function argument must also be definable at that
point. This extra condition rules out exotic function-space elements. -/
namespace Matching.Adversary.Probe

open Trim
open Powers (Model dark Counts nil offset Tape)
open Arena (Data Language Row)
variable {R I D : Type} {G : Gates R} {a b : Ty} {n : Nat} {Γ Δ : Ctx}

abbrev Family (R I : Type) (a : Ty) := Point R I → Tape → Model a

def Ground (G : Gates R) (v : Family R I o) :=
  ∃ (j : Nat) (c : Point R I → Nat), Cost G c ∧
    ∀ z t, cap (v z t) = cap (offset (c z) (t j))

def Local (a : Ty) (v : Family R I a) := ∀ z t, regular a (v z t)

def Good (G : Gates R) : (a : Ty) → Family R I a → Prop
  | .atom _, v => Ground G v
  | .arr a b, f => ∀ (ρ : Nat → Nat) (x : Family R I a), Local a x → Good G a x →
      Good G b (fun z t => f z (t ∘ ρ) (x z t))

structure Safe (G : Gates R) (a : Ty) (v : Family R I a) : Prop where
  localDef : Local a v
  good : Good G a v

theorem Safe.rename {u : Family R I a} (h : Safe G a u) (ρ : Nat → Nat) :
    Safe G a (fun z t => u z (t ∘ ρ)) := by
  refine ⟨fun z _ => h.localDef z _,?_⟩
  cases a with
  | atom =>
    obtain ⟨j,c,k,p⟩ := h.good
    exact ⟨ρ j,c,k,fun z _ => p z _⟩
  | arr => exact fun τ => h.good (τ ∘ ρ)

theorem Safe.app {f : Family R I (a ⇒ b)} {x : Family R I a}
    (h : Safe G (a ⇒ b) f) (p : Safe G a x) :
    Safe G b (fun z t => f z t (x z t)) :=
  ⟨fun z t => realizes.app (h.localDef z t) (p.localDef z t),h.good id _ p.localDef p.good⟩

theorem bottom (a : Ty) : Good G (I := I) a (fun _ _ => Powers.black a) := by
  induction a with
  | atom =>
    refine ⟨0,fun _ => 3,.fixed 3,fun z t => ?_⟩
    change 3 = cap (offset 3 (t 0))
    rw [cap_offset]
    omega
  | arr _ _ _ h => exact fun _ _ _ _ => h

theorem endpoint (i : Nat) : Safe G (I := I) o (fun _ t => t i) :=
  ⟨fun _ _ => regular_ground _,0+i,fun _ => 0,.fixed 0,
    fun _ t => by simp [Powers.offset_zero]⟩

theorem Ground.move {v : Family R I o} (p : Ground G v) {c : Point R I → Nat} (q : Cost G c) :
    Ground G (fun z t => offset (c z) (v z t)) := by
  obtain ⟨i,w,k,e⟩ := p
  refine ⟨i,_,q.add k,fun z t => ?_⟩
  exact (cap_shift (e z t) rfl).trans (congrArg cap (Powers.offset_add _ _ _))

theorem next : Safe G (I := I) U (fun _ _ => Powers.up) := by
  have p : Powers.up = offset 1 := by
    funext x
    cases x <;> simp [Powers.up,offset,Nat.add_comm]
  refine ⟨fun _ _ => ⟨.var (.vs .vz),rfl⟩,?_⟩
  rw [p]
  exact fun _ _ _ h => Ground.move h (.fixed 1)

theorem identity : Safe G (I := I) U (fun _ _ => id) :=
  ⟨fun _ _ => ⟨.lam (.var .vz),rfl⟩,fun _ _ _ k => k⟩

def Silent (G : Gates R) (v : Family R I U) :=
  ∃ u, Ground G u ∧ ∀ z t x, cap (v z t x) = cap (u z t)

def Moves (G : Gates R) (v : Family R I U) :=
  ∃ c, Cost G c ∧ ∀ z t x, cap (v z t x) = cap (offset (c z) x)

theorem unary {v : Family R I U} (h : Safe G U v) : Silent G v ∨ Moves G v := by
  have k := (h.rename Nat.succ).app (endpoint 0)
  obtain ⟨i,c,p,q⟩ := k.good
  cases i with
  | zero => exact Or.inr ⟨c,p,fun z t x => q z (Powers.front x t)⟩
  | succ j =>
    exact Or.inl ⟨fun z t => offset (c z) (t j),⟨j,c,p,fun _ _ => rfl⟩,
      fun z t x => q z (Powers.front x t)⟩

end Matching.Adversary.Probe
