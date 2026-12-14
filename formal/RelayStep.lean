import RelayGrowth

/-! Pass both comparisons through one unary input, separating
constant successful inputs from the others. -/
namespace Matching.Relay

variable {U : Ink → Prop} {A : Cell → Prop} {i : Nat} {g : Image (Star.U i)}
  {p : Paint}

def Sends (U : Ink → Prop) (A : Cell → Prop) (g : Point (Star.U i)) :=
  Rel (Root U A) (Star.U i) g (Id i) ∧ Rel (Change U A) (Star.U i) g (Id i)

theorem reset {v : Print} (r : Real (Star.U i) g) (e : (unary (g p) hole).1 = some v)
    (a : A (unary (g p) hole)) : Sends U A (g p) := by
  have all (x) : A (unary (g p) x) := (resets r e x) ▸ a
  refine ⟨Root.input (fun x _ _ => .inr (.inr (all x))),?_⟩
  intro x _ _ c q
  exact .inr (.inl ⟨_,_,all x,q,c.mem,Nat.le_refl _,fun _ => rfl⟩)

theorem send (r : Real (Star.U i) g) (e : (unary (g p) hole).1 = none)
    (u : ∀ x c, (unary (g p) x).1 = some c → unary (g p) x = x ∨ U c.first) :
    Sends U A (g p) := by
  refine ⟨Root.input (fun x c h => (u x c h).imp_right Or.inl),?_⟩
  intro x y h c q
  change (unary (g p) x).1 = some c at q
  change unary (g p) x = y ∨ _
  rcases u x c q with f | w
  · rw [f] at q ⊢; exact h c q
  by_cases f : unary (g p) x = x
  · rw [f] at q ⊢; exact h c q
  rcases erase_or_use r q with z | ⟨v,m,l,k⟩
  · rw [z,e] at q; cases q
  have low : v.size < c.size := Nat.lt_of_le_of_ne l (fun z => f (k z))
  have ink := carries r q e m
  right
  rcases h v m with z | z | z
  · subst y; exact .inr ⟨v,m,low,ink,_,c.mem,w⟩
  · exact .inl (z.grow ink low)
  · exact .inr (z.bigger ink l)

def Split (c : Print) :=
  ∃ a ∈ c.inks, ∃ b ∈ c.inks, a ≠ b ∧ clear a = clear b

def Improves (z x : Cell) :=
  ∀ c, x.1 = some c → ∃ v, z.1 = some v ∧
    (wash x = z ∨ v.size < c.size ∧ Split c)

end Matching.Relay
