import OrderWordWidth

/-! Testing a single word at one larger target. Each letter is
written twice in succession. -/
namespace Matching.OrderWord

variable {I : Type}

def deep : Tm [] O := .app mark goal

def twice (l : List I) := l.flatMap (fun i => [i,i])

theorem twice_cons {i : I} {l : List I} : twice (i :: l) = i :: i :: twice l := rfl

theorem twice_all {i : I} {l : List I} (e : i ∈ l) : i ∈ twice l :=
  List.mem_flatMap.mpr ⟨i,e,List.mem_cons_self⟩

theorem repeat_count [DecidableEq I] (B : I → List I) (l : List I) (i : I) :
    ((twice l).flatMap B).count i = 2 * (l.flatMap B).count i := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [twice_cons]
    simp only [List.flatMap_cons,List.count_append,ih]
    omega

theorem twice_count [DecidableEq I] (l : List I) (i : I) :
    (twice l).count i = 2 * l.count i := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [twice_cons]
    simp only [List.count_cons,ih]
    omega

theorem counted [DecidableEq I] (l : List I) (i : I) (n : l.count i = 2) :
    Conv (run (countAt i) l leaf) deep := by
  let f : Nat → Tm [] O := fun k => Nat.rec leaf (fun _ t => Tm.app mark t) k
  have g (w : List I) : Conv (run (countAt i) w leaf) (f (w.count i)) := by
    induction w with
    | nil => exact .refl _
    | cons j w ih =>
      rw [run,countAt,List.count_cons]
      by_cases e : j = i
      · simp only [e,ite_true,BEq.rfl]
        exact Conv.app (.refl mark) ih
      · simp only [beq_iff_eq,e,ite_false,Nat.add_zero]
        exact (Conv.beta _ _).trans ih
  have z := g l
  rw [n] at z
  exact z

def PassDeep (l v : List I) :=
  ∀ x, Legal x → Conv (run x l leaf) deep → Conv (run x v leaf) deep

variable [DecidableEq I]

theorem once_in_blocks {l : List I} {B : I → List I}
    (p : PassDeep (twice l) ((twice l).flatMap B)) (nd : l.Nodup) {i : I} (a : i ∈ l) :
    (l.flatMap B).count i = 1 := by
  have u : Legal (countAt i) := by
    intro k
    unfold countAt
    split
    · exact .inr (.inl rfl)
    · exact .inl rfl
  have v := p (countAt i) u (counted _ i (by rw [twice_count,nd.count,ite_eq_left a]))
  have e : ((twice l).flatMap B).count i = 2 := by
    rw [← count]
    exact v.semantic numbers nilEnv
  rw [repeat_count] at e
  omega

def pair (a b i : I) := if i = a then mark else if i = b then bottom else idTm

theorem legal (a b : I) : Legal (pair a b) := by
  intro j
  unfold pair
  split
  · exact .inr (.inl rfl)
  · split
    · exact .inr (.inr (.inl rfl))
    · exact .inl rfl

theorem no_mark {a : I} (b : I) {l : List I} (z : a ∉ l) :
    Conv (run (pair a b) (twice l) leaf) leaf := by
  induction l with
  | nil => exact .refl _
  | cons i l ih =>
    simp only [List.mem_cons,not_or] at z
    simp only [twice_cons,run,pair,ite_eq_right (Ne.symm z.1)]
    split
    · exact conv_iff.mpr rfl
    · exact (Conv.beta _ _).trans ((Conv.beta _ _).trans (ih z.2))

theorem first (a b : I) {l : List I} (n : l.Nodup) (i : a ∈ l) (j : b ∈ l) :
    Conv (run (pair a b) (twice l) leaf) deep ∨
    Conv (run (pair b a) (twice l) leaf) deep := by
  induction l with
  | nil => cases i
  | cons x l ih =>
    obtain ⟨m,d⟩ := List.nodup_cons.mp n
    by_cases e : x = a
    · subst x
      left
      simp only [twice_cons,run,pair,ite_true]
      exact .app (.refl mark) (.app (.refl mark) (no_mark b m))
    by_cases f : x = b
    · subst x
      right
      simp only [twice_cons,run,pair,ite_true]
      exact .app (.refl mark) (.app (.refl mark) (no_mark a m))
    simp only [twice_cons,run,pair,ite_eq_right e,ite_eq_right f]
    rcases ih d ((List.mem_cons.mp i).resolve_left (Ne.symm e))
        ((List.mem_cons.mp j).resolve_left (Ne.symm f)) with q | q
    · exact .inl ((Conv.beta _ _).trans ((Conv.beta _ _).trans q))
    · exact .inr ((Conv.beta _ _).trans ((Conv.beta _ _).trans q))

end Matching.OrderWord
