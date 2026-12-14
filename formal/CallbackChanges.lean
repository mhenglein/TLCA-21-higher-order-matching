import CallbackProper

namespace Matching.Callback

abbrev Mode := Option Nat
abbrev Family (a : Ty) := Mode → Point a
abbrev Measure := Mode → Cell
abbrev Operators := Mode → Unary
abbrev Callbacks := Mode → Query

def Fixed (L : List Nat) {α : Type} (f : Mode → α) :=
  ∀ j, j ∉ L → f (some j) = f none

def Sensitive (n : Nat) {α : Type} (f : Mode → α) :=
  ∃ L : List Nat, L.length ≤ n ∧ Fixed L f

def Paid (f : Measure) := Sensitive (f none).1.score f
def Safe (E : List Nat) (f : Measure) := Fixed E f ∧ Paid f

variable {α β γ : Type} {E L : List Nat} {n m : Nat} {f : Mode → α}
  {g : Mode → β} {h : Mode → γ}

theorem Fixed.map (p : Fixed E f)
    (q : ∀ j, f (some j) = f none → g (some j) = g none) : Fixed E g :=
  fun j z => q j (p j z)

theorem Fixed.both (p : Fixed E f) (q : Fixed E g)
    (u : ∀ j, f (some j) = f none → g (some j) = g none → h (some j) = h none) :
    Fixed E h := fun j z => u j (p j z) (q j z)

theorem Fixed.pair (p : Fixed E f) (q : Fixed L g)
    (u : ∀ j, f (some j) = f none → g (some j) = g none → h (some j) = h none) :
    Fixed (E ++ L) h := fun j z =>
  u j (p j fun t => z (List.mem_append_left _ t)) (q j fun t => z (List.mem_append_right _ t))

theorem Sensitive.more (p : Sensitive n f) (le : n ≤ m) : Sensitive m f := by
  obtain ⟨l,d,z⟩ := p
  exact ⟨l,Nat.le_trans d le,z⟩

theorem Sensitive.map (p : Sensitive n f)
    (q : ∀ j, f (some j) = f none → g (some j) = g none) : Sensitive n g := by
  obtain ⟨l,d,z⟩ := p
  exact ⟨l,d,z.map q⟩

theorem Sensitive.pair (p : Sensitive n f) (q : Sensitive m g)
    (u : ∀ j, f (some j) = f none → g (some j) = g none → h (some j) = h none) :
    Sensitive (n+m) h := by
  obtain ⟨l,d,z⟩ := p
  obtain ⟨k,v,x⟩ := q
  exact ⟨l ++ k,by rw [List.length_append]; exact Nat.add_le_add d v,z.pair x u⟩

theorem Sensitive.constant (p : Sensitive 0 f) (j : Nat) : f (some j) = f none := by
  obtain ⟨l,d,z⟩ := p
  exact z j (by rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero d)]; simp)

theorem single (k : Nat) (p : Sensitive n f)
    (h : ∀ j, j ≠ k → f (some j) = f none → g (some j) = g none) :
    Sensitive (n+1) g := by
  obtain ⟨l,d,z⟩ := p
  exact ⟨k :: l,Nat.succ_le_succ d,fun j e =>
    h j (fun q => e (List.mem_cons.mpr (.inl q))) (z j (fun m => e (List.mem_cons_of_mem _ m)))⟩

theorem safe_const (x : Cell) : Safe E (fun _ => x) :=
  ⟨fun _ _ => rfl,[],Nat.zero_le _,fun _ _ => rfl⟩

theorem Safe.attach {x y : Measure} (p : Safe E x) (q : Safe E y) (b : Bool) (a : Ty) :
    Safe E (fun j => Callback.attach b a (x j) (y j)) := by
  constructor
  · exact p.1.both q.1 (fun _ z u => congr (congrArg (Callback.attach b a) z) u)
  · refine (Sensitive.pair p.2 q.2 (h := fun j => Callback.attach b a (x j) (y j))
      (fun _ z u => congr (congrArg (Callback.attach b a) z) u)).more ?_
    exact Nat.le_of_lt (Shape.app_strict _ _ _)

end Matching.Callback
