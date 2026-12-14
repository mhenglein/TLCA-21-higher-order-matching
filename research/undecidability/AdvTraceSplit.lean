import AdvTraceWord

/-! Split at the first occurrence of a letter, uniformly in all
switch settings. Its prefix remains admissible. -/
namespace Matching.Adversary.Trace

variable {J : Type}

structure Split (w : Word J) (i : Nat) (a b : Word J) : Prop where
  fine : Fine a
  fresh : ¬ has a i
  tail : inside b w
  atRun : ∀ s e x, emit s e w x = emit s e a (e i (emit s e b x))

theorem Split.append {w a b : Word J} {i : Nat} (h : Split w i a b) (r : Word J) :
    Split (.seq w r) i a (.seq b r) := by
  refine ⟨h.fine,h.fresh,?_,?_⟩
  · intro j k
    rcases k with p|q
    · exact Or.inl (h.tail _ p)
    · exact Or.inr q
  · intro s e x
    rw [emit,emit,h.atRun]

theorem Split.prepend {w a b : Word J} {i : Nat} (h : Split w i a b)
    {r : Word J} (f : Fine r) (p : ¬ has r i) : Split (.seq r w) i (.seq r a) b := by
  refine ⟨.seq f h.fine,fun k => Or.elim k p h.fresh,fun j k => Or.inr (h.tail j k),?_⟩
  intro s e x
  rw [emit,emit,h.atRun]

theorem first {w : Word J} (f : Fine w) (i : Nat) (h : has w i) :
    ∃ a b, Split w i a b := by
  induction f with
  | empty => cases h
  | letter j =>
    obtain rfl : i = j := h
    exact ⟨.empty,.empty,.empty,fun p => p,fun _ p => p.elim,fun _ _ _ => rfl⟩
  | @seq a b fa _ l r =>
    by_cases p : has a i
    · obtain ⟨_,_,k⟩ := l p
      exact ⟨_,_,k.append b⟩
    · obtain ⟨_,_,k⟩ := r (Or.resolve_left h p)
      exact ⟨_,_,k.prepend fa p⟩
  | @more a b j _ d l =>
    obtain ⟨_,_,k⟩ := l (Or.elim h id (d i))
    exact ⟨_,_,k.append (.gate j b)⟩

def insert (f : Base → Base) (e : Ops) : Ops
  | 0 => f
  | j+1 => e j

def fill (w : Word J) : Nat → Word J
  | 0 => w
  | j+1 => .letter j

theorem fill_fine {w : Word J} (p : Fine w) : ∀ i, Fine (fill w i)
  | 0 => p
  | _+1 => .letter _

theorem emit_fill (s : Bits J) (e : Ops) (w u : Word J) (x : Base) :
    emit s e (replaceLetters (fill u) w) x = emit s (insert (emit s e u) e) w x := by
  rw [emit_replace]
  exact same_emit _ _ _ _ _ (fun i _ => by cases i <;> rfl)

theorem emit_id (s : Bits J) (e : Ops) (w : Word J) (x : Base) :
    emit s e (replaceLetters (fill .empty) w) x = emit s (insert id e) w x :=
  emit_fill _ _ _ _ _

theorem ignore {w : Word J} (h : ¬ has w 0) (s : Bits J) (e : Ops)
    (f g : Base → Base) (x : Base) :
    emit s (insert f e) w x = emit s (insert g e) w x := by
  apply same_emit
  intro i p
  cases i with
  | zero => exact (h p).elim
  | succ => rfl

theorem reuse {w v : Word J} (p : inside v w) (u : Word J) :
    inside (replaceLetters (fill u) v) (.seq u (replaceLetters (fill .empty) w)) := by
  intro i t
  obtain ⟨j,k,m⟩ := (has_replace _ _ _).mp t
  cases j with
  | zero => exact Or.inl m
  | succ j => exact Or.inr ((has_replace _ _ _).mpr ⟨j+1,p _ k,m⟩)

end Matching.Adversary.Trace
