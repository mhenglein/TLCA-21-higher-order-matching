import RelayMonotone

/-! Colour every external head of one occurrence by a common path.
Dropping that extra path recovers the original labels. A successful
outer head always comes from an external head, even at ink []. -/
namespace Matching.Relay

def wash (x : Cell) : Cell := ⟨x.1.map Print.wash,x.2⟩
def Washed (x y : Cell) := wash x = y

theorem wash_attach (x y : Cell) (a : Ty) :
    wash (attach x a y) = attach (wash x) a (wash y) := by
  obtain ⟨u,f⟩ := x
  obtain ⟨v,t⟩ := y
  cases u <;> cases v <;> simp [attach,wash,combine,Print.wash_join]

theorem wash_view : Bridge Washed Washed where
  weak := fun h => h
  start := fun _ => rfl
  more := by
    intro f g x y h p a
    unfold Washed at *
    rw [wash_attach,h,p]
  quote := by
    intro s t _ _ h
    have e : t = fun n => wash (s n) := funext fun n => (h n).symm
    rw [e]; rfl

theorem peel {x y : Out} {u : Print} (e : combine x y = some u) :
    ∃ a b, x = some a ∧ y = some b ∧ u = a.join b := by
  cases x <;> cases y <;> cases e
  exact ⟨_,_,rfl,rfl,rfl⟩

def Stamped (l : Path) (x y : Cell) :=
  ∀ u v, x.1 = some u → y.1 = some v → u.first = mark l v.first

theorem stamp_step (l : Path) {x y : Cell} (h : Stamped l x y) (a : Ty) (f g : Cell) :
    Stamped l (attach x a f) (attach y a g) := by
  intro u v b c
  change combine x.1 f.1 = some u at b
  change combine y.1 g.1 = some v at c
  obtain ⟨r,_,e,_,rfl⟩ := peel b
  obtain ⟨t,_,d,_,rfl⟩ := peel c
  exact h r t e d

variable {a : Ty} {u : Image a}

theorem Real.wash (r : Real a u) (p : Paint) (l : Path) :
    Rel Washed a (u (mark l ∘ p)) (u p) :=
  r.check _ _ wash_view rfl (fun _ _ => rfl)

theorem Real.stamp (r : Real a u) (p : Paint) (l : Path) :
    Rel (Stamped l) a (u (mark l ∘ p)) (u p) := by
  apply r.compare
  · intro _ _ e; cases e
  · intro b s j
    apply outer (stamp_step l)
    intro _ _ e d
    cases e; cases d; rfl

end Matching.Relay
