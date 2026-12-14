import AdvGraphPrune

/-! Every skipped write can issue a colour with right bit one, even
when its own state is rejecting. On the selected path keep every tail
bit zero. A single read of a skipped write then makes success impossible. -/
namespace Matching.Adversary.Queue

open Colours (Hue Pattern)
variable {n m : Nat}

def stamp : Game Cursor := { fifo with
  put := fun s b d => match s with
    | none => (mark false d,none)
    | some _ => fifoPut s b d }

theorem marked (s : Cursor) (b : Bool) : rightBit (stamp.put s b true).1 = true := by
  rcases s with _|⟨t,h⟩
  · rfl
  · cases t <;> rfl

theorem stamp_dead (w : Plan n) (u : Pattern n) : ¬ wins stamp w none u := by
  induction w with
  | stop => exact Bool.false_ne_true
  | read _ _ ih => exact ih u
  | write _ _ ih => exact fun k => ih (extendBy 0 u) (k false)

theorem stamp_iff (w : Plan n) (s : Cursor) (u : Pattern n) :
    wins stamp w s u ↔ wins fifo w s u := by
  induction w generalizing s with
  | stop => rfl
  | read j _ ih => exact ih _ _
  | write b w ih =>
    rcases s with _|⟨t,h⟩
    · exact iff_of_false (stamp_dead _ _) (dead _ _)
    · exact forall_congr' fun _ => ih _ _

def lost (s : Cursor) := s = none ∨ s = some (false,true)

theorem lost_read {s : Cursor} (e : lost s) (j : Hue) : lost (stamp.get s j) := by
  rcases e with rfl|rfl
  · exact Or.inl rfl
  · have v : ∀ i, lost (stamp.get (some (false,true)) i) := by
      unfold lost
      decide
    exact v j

theorem cannot_finish (w : Slice n) (s : Cursor) (e : lost s)
    (u : Pattern n) : ¬ follows stamp w s u := by
  induction w generalizing s with
  | stop =>
    rcases e with rfl|rfl <;> exact Bool.false_ne_true
  | write b w ih =>
    intro h
    apply ih _ _ _ (h false)
    rcases e with rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  | read j w ih => exact ih _ (lost_read e _) _
  | skip w ih =>
    rintro ⟨v,b,f⟩
    exact ih s e _ (f false)

def painted (r : Labels n m) (u : Pattern n) :=
  ∀ j, rightBit (u j) = (r j).isNone

variable {r : Labels n m} {u : Pattern n}

theorem painted.skip (p : painted r u) (v : Cursor) (b : Bool) :
    painted (dropLabel r) (extendBy (stamp.put v b true).1 u) := by
  intro j
  cases j using Fin.cases with
  | zero => exact marked v b
  | succ j => exact p j

theorem painted.write (p : painted r u) : painted (save r) (extendBy 0 u) := by
  intro j
  cases j using Fin.cases with
  | zero => rfl
  | succ j =>
    change rightBit (u j) = ((r j).map Fin.succ).isNone
    rw [p j]
    cases r j <;> rfl

theorem no_orphan (w : Slice n) (p : painted r u)
    (h : follows stamp w stamp.start u) : ∃ v, Prune r w v := by
  induction w generalizing m with
  | stop => exact ⟨_,.stop _⟩
  | write b w ih =>
    obtain ⟨v,k⟩ := ih p.write (h false)
    exact ⟨_,.write b k⟩
  | skip w ih =>
    obtain ⟨s,b,q⟩ := h
    obtain ⟨v,k⟩ := ih (p.skip s b) (q true)
    exact ⟨_,.skip k⟩
  | read j w ih =>
    have a := p j
    cases e : r j with
    | none =>
      rw [e] at a
      have l : ∀ i, rightBit i = true → lost (stamp.get stamp.start i) := by
        unfold lost
        decide
      exact (cannot_finish w _ (l _ a) _ h).elim
    | some i =>
      rw [e] at a
      have k : ∀ c, rightBit c = false → stamp.get stamp.start c = stamp.start := by decide
      rw [follows,k _ a] at h
      obtain ⟨v,hv⟩ := ih p h
      exact ⟨_,.read e hv⟩

end Matching.Adversary.Queue
