import AdvLevel

/-! A circuit is uniform in all rows. The only row-dependent operations
are the specified unary gates. Each input is a positive integer. -/
namespace Matching.Adversary.Probe

abbrev Gates (R : Type) := (R → Level → Level) → Prop
abbrev Formula (R I : Type) := R → (I → Level) → Level

inductive Circuit {R I : Type} (G : Gates R) : Formula R I → Prop where
  | fixed (v : Level) : Circuit G (fun _ _ => v)
  | input (i : I) : Circuit G (fun _ x => x i)
  | add {v w : Formula R I} : Circuit G v → Circuit G w →
      Circuit G (fun r x => (v r x).add (w r x))
  | mul {v w : Formula R I} : Circuit G v → Circuit G w →
      Circuit G (fun r x => (v r x).mul (w r x))
  | apply {f : R → Level → Level} {v : Formula R I} : G f → Circuit G v →
      Circuit G (fun r x => f r (v r x))

variable {R I J : Type} {G : Gates R}

theorem Circuit.plug {v : Formula R I} (h : Circuit G v) (w : I → Formula R J)
    (p : ∀ i, Circuit G (w i)) : Circuit G (fun r x => v r (fun i => w i r x)) := by
  induction h with
  | fixed k => exact .fixed k
  | input i => exact p i
  | add _ _ a b => exact .add a b
  | mul _ _ a b => exact .mul a b
  | apply f _ a => exact .apply f a

abbrev Pos := { n : Nat // 0 < n }
abbrev Point (R I : Type) := R × (I → Pos)

def grade (n : Pos) := Level.of n.val
def grades (x : I → Pos) := fun i => grade (x i)
def number (x : Level) : Pos := ⟨x.num,x.positive⟩

theorem grade_num (n : Pos) : (grade n).num = min n.val 3 := Level.truncate n.property
theorem grade_number (x : Level) : grade (number x) = x := x.onto

def Real (G : Gates R) (f : Point R I → Level) :=
  ∃ v : Formula R I, Circuit G v ∧ ∀ z, f z = v z.1 (grades z.2)

def Cost (G : Gates R) (c : Point R I → Nat) :=
  (∀ z, c z = 0) ∨ ∃ f, Real G f ∧ ∀ z, min (c z) 3 = (f z).num

variable {u v : Point R I → Nat}

theorem Real.fixed (x : Level) : Real G (I := I) (fun _ => x) :=
  ⟨_,.fixed x,fun _ => rfl⟩

theorem Cost.fixed (n : Nat) : Cost G (I := I) (fun _ => n) := by
  by_cases h : n = 0
  · exact Or.inl (fun _ => h)
  · exact Or.inr ⟨_,Real.fixed (Level.of n),fun _ => (Level.truncate (n := n) (by omega)).symm⟩

theorem Cost.add (a : Cost G u) (b : Cost G v) : Cost G (fun s => u s + v s) := by
  rcases a with p|⟨x,⟨k,h,e⟩,p⟩
  · simpa only [p,Nat.zero_add] using b
  rcases b with q|⟨y,⟨l,r,f⟩,q⟩
  · simp only [q,Nat.add_zero]
    exact Or.inr ⟨x,⟨k,h,e⟩,p⟩
  right
  refine ⟨fun z => (x z).add (y z),⟨_,.add h r,fun z => by simp only [e,f]⟩,?_⟩
  intro z
  dsimp only
  rw [Level.add_num,← p,← q]
  omega

theorem Cost.mul (a : Cost G u) (b : Cost G v) : Cost G (fun s => u s * v s) := by
  rcases a with p|⟨x,⟨k,h,e⟩,p⟩
  · exact Or.inl (fun s => by simp only [p,Nat.zero_mul])
  rcases b with q|⟨y,⟨l,r,f⟩,q⟩
  · exact Or.inl (fun s => by simp only [q,Nat.mul_zero])
  right
  refine ⟨fun z => (x z).mul (y z),⟨_,.mul h r,fun z => by simp only [e,f]⟩,?_⟩
  intro z
  rw [Level.mul_num]
  exact min_mul ((p z).trans (Nat.min_eq_left (x z).bound).symm)
    ((q z).trans (Nat.min_eq_left (y z).bound).symm)

end Matching.Adversary.Probe
