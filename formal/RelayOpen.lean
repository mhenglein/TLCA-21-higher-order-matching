import RelayStep

/-! A visible change at one callback node is either an entire
output from a resetting child, or displays two differently labelled
copies of the same old head. -/
namespace Matching.Relay

structure Separate (U : Ink → Prop) (A : Cell → Prop) (s z : Cell) : Prop where
  fixed : wash s = z
  saved : ∀ x, A x → Improves z x
  strict : ∀ c j, s.1 = some c → U j → j ≠ c.first ∧ clear j = clear c.first
  apart : ∀ c j x b, s.1 = some c → (j = c.first ∨ U j) →
    A x → x.1 = some b → b.first ≠ j ∧ clear b.first = clear j

variable {U : Ink → Prop} {A : Cell → Prop} {s z x : Cell}

theorem improved_size (h : Improves z x) {c : Print} (e : x.1 = some c) :
    ∃ b, z.1 = some b ∧ b.size ≤ c.size := by
  obtain ⟨v,p,q⟩ := h _ e
  refine ⟨v,p,?_⟩
  rcases q with rfl | k
  · change x.1.map Print.wash = some v at p
    rw [e] at p
    cases p
    exact Nat.le_of_eq (Print.size_wash c)
  · exact Nat.le_of_lt k.1

theorem combine_step (p : Separate U A s z) (r : Root U A x s)
    (h : Change U A x s) : Improves z x := by
  intro c e
  rcases h c e with eq | w | ⟨v,b,l,m,j,k,t⟩
  · subst x
    exact ⟨c.wash,by rw [← p.fixed]; change s.1.map _ = _; rw [e]; rfl,.inl p.fixed⟩
  · obtain ⟨y,v,a,g,f,le,tie⟩ := w
    obtain ⟨u,q,d⟩ := improved_size (p.saved y a) g
    have same : s.1.map Print.wash = some u := (congrArg Prod.fst p.fixed).trans q
    obtain ⟨b,sb,_⟩ := Option.map_eq_some_iff.mp same
    by_cases ax : A x
    · exact p.saved x ax c e
    have row := (r _ _ e sb).imp_right (fun o => o.resolve_right ax)
    obtain ⟨ne,dup⟩ := p.apart _ _ _ _ sb row a g
    have z : v.size ≠ c.size := fun b => ne (tie b)
    exact ⟨u,q,.inr ⟨by omega,v.first,f,c.first,c.mem,ne,dup⟩⟩
  · obtain ⟨ne,dup⟩ := p.strict _ _ b t
    refine ⟨v.wash,?_,.inr ⟨by rwa [Print.size_wash],j,k,v.first,m v.mem,ne,dup⟩⟩
    rw [← p.fixed]; change s.1.map _ = _; rw [b]; rfl

end Matching.Relay
