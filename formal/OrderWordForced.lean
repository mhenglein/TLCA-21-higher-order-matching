import OrderWordTests

/-! In opposite permutations every shared block must be empty or
a singleton. Using the same substitution in both forces identity. -/
namespace Matching.OrderWord

variable {I : Type} {Γ : Ctx}

theorem small {w : List I} (n : w.Nodup) (e : w = w.reverse) :
    w.length ≤ 1 := by
  cases w with
  | nil => exact Nat.zero_le _
  | cons i w =>
    cases w with
    | nil => exact Nat.le_refl 1
    | cons j w =>
      apply False.elim
      apply (List.nodup_cons.mp n).1
      rw [List.reverse_cons] at e
      apply List.mem_reverse.mp
      cases v : (j :: w).reverse with
      | nil => simp at v
      | cons k l =>
        rw [v,List.cons_append] at e
        rw [(List.cons.inj e).1]
        exact List.mem_cons_self

theorem lengths (B : I → List I) (l : List I) (nd : (l.flatMap B).Nodup)
    (eq : l.flatMap B = l.flatMap (List.reverse ∘ B)) :
    ∀ i ∈ l, (B i).length ≤ 1 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.flatMap_cons,Function.comp_apply] at nd eq
    obtain ⟨a,b,_⟩ := List.nodup_append.mp nd
    obtain ⟨x,y⟩ := List.append_inj eq (List.length_reverse (as := B i)).symm
    intro j u
    rcases List.mem_cons.mp u with rfl | w
    · exact small a x
    · exact ih b y j w

theorem size (B : I → List I) (l : List I) (p : ∀ i ∈ l, (B i).length ≤ 1) :
    (l.flatMap B).length ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons i l ih =>
    have r := ih (fun j m => p j (List.mem_cons_of_mem _ m))
    have z := p i List.mem_cons_self
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    omega

theorem unchanged_blocks (B : I → List I) (l : List I)
    (e : l.flatMap B = l) (p : ∀ i ∈ l, (B i).length ≤ 1) :
    ∀ i ∈ l, B i = [i] := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have q (j) (m : j ∈ l) := p j (List.mem_cons_of_mem i m)
    have y := size B l q
    have z := p i List.mem_cons_self
    rw [List.flatMap_cons] at e
    have r := congrArg List.length e
    rw [List.length_append,List.length_cons] at r
    have t : (B i).length = [i].length := by rw [List.length_singleton]; omega
    obtain ⟨x,b⟩ := List.append_inj (s₁ := B i) (s₂ := [i]) (t₂ := l) e t
    intro j m
    rcases List.mem_cons.mp m with rfl | h
    · exact x
    · exact ih b q j h

theorem opposite {B : I → List I} {l : List I} (n : l.Nodup)
    (f : l.flatMap B = l) (r : l.reverse.flatMap B = l.reverse) :
    ∀ i ∈ l, B i = [i] := by
  rw [List.flatMap_reverse,List.reverse_inj] at r
  exact unchanged_blocks B l f (lengths B l (f.symm ▸ n) (f.trans r.symm))

theorem exact_word {h : Unary Γ} {s : Letter Γ → Tm Γ D} {B : Letter Γ → List (Letter Γ)}
    {l : List (Letter Γ)} (b : ∀ i, Conv (s i) (block (B i))) (n : l.Nodup)
    (all : ∀ i, i ∈ l) (p : Holds (read l) (rebuilt h s l)) : l.flatMap B = l := by
  apply identify n all
  intro x hx v
  exact (flatten (h := h) l b x leaf).symm.trans (p x hx leaf (.inl rfl) goal (.inr rfl) v)

theorem forced {h : Unary Γ} {s : Letter Γ → Tm Γ D} {l : List (Letter Γ)}
    (n : l.Nodup) (all : ∀ i, i ∈ l) (p : Holds (read l) (rebuilt h s l))
    (q : Holds (read l.reverse) (rebuilt h s l.reverse)) :
    ∀ i, Conv (s i) (.var i) := by
  obtain ⟨B,b⟩ := blocks all p
  have f := exact_word b n all p
  have r := exact_word b (List.pairwise_reverse.mpr (n.imp (fun u => Ne.symm u))) (fun i => List.mem_reverse.mpr (all i)) q
  intro i
  have e := b i
  rw [opposite n f r i (all i)] at e
  exact e.trans (Conv.eta (.var i)).symm

end Matching.OrderWord
