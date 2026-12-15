import Search

/-! An observation can follow the result atoms of a target branch,
    skipping entries and staying at the same entry for several calls. -/
namespace Matching.PathWords

abbrev Paths := List (List Nat)

def Below (p q : Paths) := ∀ s ∈ p, ∃ t ∈ q, s <:+ t

def seek (i : Nat) : List Nat → List Nat
  | [] => []
  | j :: w => if j = i then j :: w else seek i w

def step (p : Paths) (i : Nat) := p.map (seek i)
def live (p : Paths) (i : Nat) := p.any (fun w => w.contains i)

variable {p q r : Paths} {i : Nat} {s t : List Nat}

theorem Below.id (p : Paths) : Below p p := fun s m => ⟨s,m,List.suffix_refl _⟩

theorem Below.trans (a : Below p q) (b : Below q r) : Below p r := by
  intro s m
  obtain ⟨v,x,l⟩ := a s m
  obtain ⟨w,y,h⟩ := b v x
  exact ⟨w,y,l.trans h⟩

theorem part (h : p ⊆ q) : Below p q := fun s m => ⟨s,h m,List.suffix_refl _⟩

theorem suffix (i : Nat) (w : List Nat) : seek i w <:+ w := by
  induction w with
  | nil => exact List.suffix_refl _
  | cons j w ih =>
    rw [seek]
    split
    · exact List.suffix_refl _
    · exact ih.trans (List.suffix_cons j w)

theorem later (i : Nat) (h : s <:+ t) : seek i s <:+ seek i t := by
  obtain ⟨u,rfl⟩ := h
  induction u with
  | nil => exact List.suffix_refl _
  | cons j u ih =>
    rw [List.cons_append,seek]
    split
    · exact ih.trans ((suffix _ _).trans (List.suffix_cons _ _))
    · exact ih

theorem shrink (p : Paths) (i : Nat) : Below (step p i) p := by
  intro w h
  obtain ⟨v,m,rfl⟩ := List.mem_map.mp h
  exact ⟨v,m,suffix _ _⟩

theorem closer (h : Below p q) (i : Nat) : Below (step p i) (step q i) := by
  intro w m
  obtain ⟨v,n,rfl⟩ := List.mem_map.mp m
  obtain ⟨a,k,l⟩ := h v n
  exact ⟨_,List.mem_map.mpr ⟨_,k,rfl⟩,later i l⟩

theorem twice (p : Paths) (i : Nat) : step (step p i) i = step p i := by
  have k (w : List Nat) : seek i (seek i w) = seek i w := by
    induction w with
    | nil => rfl
    | cons j w ih => by_cases e : j = i <;> simp [seek,e,ih]
  simp [step,List.map_map,Function.comp_def,k]

theorem active (h : Below p q) (a : live p i = true) : live q i = true := by
  simp only [live,List.any_eq_true,List.contains_iff_mem] at *
  obtain ⟨s,m,k⟩ := a
  obtain ⟨t,n,l⟩ := h s m
  exact ⟨t,n,l.mem k⟩

theorem stay (a : live p i = true) : live (step p i) i = true := by
  simp only [live,List.any_eq_true,List.contains_iff_mem] at *
  obtain ⟨s,m,k⟩ := a
  refine ⟨seek i s,List.mem_map.mpr ⟨s,m,rfl⟩,?_⟩
  clear m
  induction s with
  | nil => cases k
  | cons j s ih =>
    by_cases e : j = i
    · simp [seek,e]
    · rw [seek,ite_eq_right e]
      exact ih ((List.mem_cons.mp k).resolve_left (Ne.symm e))

def words (i : Nat) : Code → Paths
  | .var _ | .con _ => [[i]]
  | .lam t => words i t
  | .app a f t => words i f ++ (words a.result t).map (i :: ·)

def Fits (p : Paths) (i : Nat) : Code → Prop
  | .var _ | .con _ => live p i = true
  | .lam t => Fits p i t
  | .app a f t => Fits p i f ∧ Fits (step p i) a.result t

theorem larger (w : Code) (h : Below p q) (k : Fits p i w) : Fits q i w := by
  induction w generalizing i p q with
  | var | con => exact active h k
  | lam _ ih => exact ih h k
  | app a f t l r =>
    rw [Fits] at k ⊢
    exact ⟨l h k.1,r (closer h i) k.2⟩

theorem fits_stay (w : Code) (k : Fits p i w) : Fits (step p i) i w := by
  induction w with
  | var | con => exact stay k
  | lam _ ih => exact ih k
  | app a f t l r =>
    rw [Fits] at k ⊢
    rw [twice]
    exact ⟨l k.1,k.2⟩

theorem need (w : Code) (k : Fits p i w) : live p i = true := by
  induction w with
  | var | con => exact k
  | lam _ ih => exact ih k
  | app _ _ _ l _ => rw [Fits] at k; exact l k.1

theorem fits_words (w : Code) (i : Nat) : Fits (words i w) i w := by
  induction w generalizing i with
  | var | con => simp [words,Fits,live]
  | lam _ ih => exact ih i
  | app a f t l r =>
    rw [words,Fits]
    refine ⟨larger f (part (List.subset_append_left _ _)) (l i),
      larger t ?_ (r a.result)⟩
    intro s m
    have x : i :: s ∈ words i f ++ (words a.result t).map (i :: ·) :=
      List.mem_append_right _ (List.mem_map.mpr ⟨s,m,rfl⟩)
    exact ⟨i :: s,List.mem_map.mpr ⟨_,x,by simp [seek]⟩,List.suffix_cons _ _⟩

def budget (P : Problem) := words P.result.result (nf P.rhs)

end Matching.PathWords
