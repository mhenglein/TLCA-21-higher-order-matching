import Recall
import Tight

/-! The same one-atom input types, left term and set of symbols
    support exact minimum widths 1, 2, 3, ... as the target varies. -/
namespace Matching.Recall
open Examples Counting Live AtomPath

def vocabulary : Sig := [(Binary,5),(Binary,1),(Binary,2),(D,3),(D,4),(A,0)]

theorem part_alphabet (i n : Nat) (s : Tm [] A)
    (b : (Binary,i) ∈ vocabulary) (h : symbols s ⊆ vocabulary)
    (c : (A,0) ∈ symbols s) :
    symbols (targetTerm i n s) ⊆ vocabulary ∧ (A,0) ∈ symbols (targetTerm i n s) := by
  induction n generalizing s with
  | zero => exact ⟨h,c⟩
  | succ n ih =>
    have z (q : Nat) (f : (D,q) ∈ vocabulary) :=
      ih (.app (.con q) s) (by
        intro a p
        rcases List.mem_append.mp p with l | r
        · exact (List.mem_singleton.mp l).symm ▸ f
        · exact h r) (List.mem_append_right _ c)
    obtain ⟨l,k⟩ := z 3 (by decide)
    obtain ⟨r,_⟩ := z 4 (by decide)
    refine ⟨?_,List.mem_append_left _ (List.mem_append_right _ k)⟩
    intro a p
    rcases List.mem_append.mp p with left | right
    · rcases List.mem_append.mp left with x | y
      · exact (List.mem_singleton.mp x).symm ▸ b
      · exact l y
    · exact r right

theorem fixed (n : Nat) (a : Ty × Nat) :
    a ∈ (instanceAt n).alphabet ↔ a ∈ vocabulary := by
  have q (i : Nat) (b : (Binary,i) ∈ vocabulary) :
      symbols (branch i n) ⊆ vocabulary ∧ (A,0) ∈ symbols (branch i n) := by
    apply part_alphabet _ _ _ b
    · intro x p
      simp only [symbols,List.mem_append,List.mem_singleton] at p
      rcases p with (e | e) | e <;> subst x
      · exact b
      · decide
      · decide
    · simp [symbols]
  obtain ⟨u,z⟩ := q 1 (by decide)
  obtain ⟨v,_⟩ := q 2 (by decide)
  change a ∈ symbols left ++ (([(Binary,5)] ++ symbols (branch 1 n)) ++ symbols (branch 2 n)) ↔ _
  simp only [List.mem_append,List.mem_singleton]
  constructor
  · rintro (h | (e | h) | h)
    · have m : symbols left ⊆ vocabulary := by decide
      exact m h
    · subst a; decide
    · exact u h
    · exact v h
  · intro h
    have t : vocabulary ⊆ symbols left ++ [(A,0)] := by decide
    rcases List.mem_append.mp (t h) with k | k
    · exact Or.inl k
    · have e := List.mem_singleton.mp k
      exact Or.inr (Or.inl (Or.inr (e.symm ▸ z)))

theorem out_depth (i n : Nat) (s : Code) (h : FirstOrder s) :
    FirstOrder (output i n s) ∧ branchDepth (output i n s) = 2*n + branchDepth s := by
  induction n generalizing s with
  | zero => exact ⟨h,by simp [output]⟩
  | succ n ih =>
    obtain ⟨l,u⟩ := ih (unary 3 s) ⟨trivial,h⟩
    obtain ⟨r,v⟩ := ih (unary 4 s) ⟨trivial,h⟩
    refine ⟨⟨⟨trivial,l⟩,r⟩,?_⟩
    rw [output]
    simp only [binary,branchDepth,unary] at u v ⊢
    omega

theorem size (n : Nat) :
    FirstOrder (nf (target n)) ∧ branchDepth (nf (target n)) = 2*(n+1) := by
  rw [target_code]
  have q (i : Nat) : FirstOrder (goal i n) ∧ branchDepth (goal i n) = 2*n+1 :=
    out_depth i n (binary i (.con 0) (.con 0)) ⟨⟨trivial,trivial⟩,trivial⟩
  obtain ⟨l,u⟩ := q 1
  obtain ⟨r,v⟩ := q 2
  refine ⟨⟨⟨trivial,l⟩,r⟩,?_⟩
  simp only [binary,branchDepth,u,v]
  omega

theorem family (n : Nat) :
    Y.order = 5 ∧
    (∀ a, a ∈ (instanceAt n).alphabet ↔ a ∈ vocabulary) ∧
    FirstOrder (nf (instanceAt n).rhs) ∧
    branchDepth (nf (instanceAt n).rhs) = 2*(n+1) ∧
    ∀ w, ExistsWidth (instanceAt n) w ↔ n+1 ≤ w :=
  ⟨rfl,fixed n,(size n).1,(size n).2,fun w => (exact_width _ _).symm.trans (exact_live n w)⟩

end Matching.Recall
