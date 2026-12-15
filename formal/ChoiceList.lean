import ChoiceReduce

/-! Simultaneous reduction. The list of positions can contain
repetitions. The jobs for a position may depend on all the
current fillings. Recompute them after each replacement. -/
namespace Matching.Choice

open Visibility (heads)

variable {A B : Ty} {W I : Type}

def see (l : List (Job A B)) (x : Obj B) := l.map (fun j => j.test.read x)
def bare (l : List (Job A B)) (x : Obj B) := l.map (fun j => j.row.read (j.child x))
def total (cs : List Code) := (cs.map heads).sum

theorem sum (l : List (Job A B)) (x : Obj B) : total (see l x) = cost x (tests l) := by
  induction l <;> simp_all [total,see,tests,cost]

theorem same_see (l : List (Job A B)) (x y : Obj B) :
    Same x y (tests l) ↔ see l x = see l y := by
  induction l with
  | nil => simp [Same,tests,see]
  | cons j l ih =>
    change Same x y ([j.test] ++ tests l) ↔ j.test.read x :: see l x = j.test.read y :: see l y
    rw [same_append,ih]
    simp [Same]

theorem remove (l : List (Job A B)) (p : ∀ j ∈ l, j.Picks) (x : Obj B) :
    see l x = bare l x := by
  apply List.map_congr_left
  intro j h
  rw [Job.test,Row.after,p j h x]

def SmallerCases (meaning : W → Obj B) (small : W → Prop) (n : Nat) :=
  ∀ rs, Ready rs → ∀ w, cost (meaning w) rs < n →
    ∃ v, small v ∧ Same (meaning w) (meaning v) rs

variable [DecidableEq I]

def edit (s : I → W) (i : I) (w : W) : I → W := fun j => if j = i then w else s j

theorem unchanged (s : I → W) (i : I) : edit s i (s i) = s := by
  funext j
  simp only [edit]
  split
  · next h => rw [h]
  · rfl

def Covered (A : Ty) (meaning : W → Obj B) (view : (I → W) → List Code)
    (direct : I → W → List Code) :=
  ∀ (s : I → W) i, ∃ l : List (Job A B), Well l ∧
    (∀ w, view (edit s i w) = see l (meaning w)) ∧
    (∀ w, direct i w = bare l (meaning w))

variable {meaning : W → Obj B} {view : (I → W) → List Code}
  {direct : I → W → List Code} {small : W → Prop}

theorem replace (s : I → W) (i : I) (w : Covered A meaning view direct)
    (p : SmallerCases meaning small (total (view s))) :
    direct i (s i) = view s ∨ ∃ v, small v ∧ view (edit s i v) = view s := by
  obtain ⟨l,u,h,r⟩ := w s i
  have old := h (s i)
  rw [unchanged] at old
  rcases reduce u with q | ⟨rs,b,d,g⟩
  · exact .inl ((r _).trans ((remove l q _).symm.trans old.symm))
  · have z := d (meaning (s i))
    rw [old,sum] at p
    obtain ⟨v,a,m⟩ := p rs b _ z
    exact .inr ⟨v,a,(h v).trans (((same_see _ _ _).mp ((g _ _).mp m)).symm.trans old.symm)⟩

theorem simultaneous (s : I → W) (xs : List I) (w : Covered A meaning view direct)
    (p : SmallerCases meaning small (total (view s))) :
    (∃ i ∈ xs, direct i (s i) = view s) ∨
    ∃ t, view t = view s ∧ (∀ i ∈ xs, small (t i)) ∧ ∀ i ∉ xs, t i = s i := by
  induction xs with
  | nil => exact .inr ⟨s,rfl,by simp⟩
  | cons i xs ih =>
    rcases ih with ⟨j,m,e⟩ | ⟨t,h,q,old⟩
    · exact .inl ⟨j,List.mem_cons_of_mem _ m,e⟩
    by_cases z : i ∈ xs
    · right
      refine ⟨t,h,?_,?_⟩
      · intro j m
        rcases List.mem_cons.mp m with rfl | a
        · exact q _ z
        · exact q _ a
      · exact fun j k => old j (fun a => k (List.mem_cons_of_mem _ a))
    have k : SmallerCases meaning small (total (view t)) := h.symm ▸ p
    rcases replace t i w k with e | ⟨v,r,g⟩
    · exact .inl ⟨i,List.mem_cons_self,by rw [← old i z,e,h]⟩
    refine .inr ⟨edit t i v,g.trans h,?_,?_⟩
    · intro j m
      by_cases f : j = i
      · simp [edit,f,r]
      · simpa only [edit,ite_eq_right f] using q j ((List.mem_cons.mp m).resolve_left f)
    · intro j m
      have ne : j ≠ i := fun f => m (List.mem_cons.mpr (.inl f))
      rw [edit,ite_eq_right ne]
      exact old _ (fun a => m (List.mem_cons_of_mem _ a))

end Matching.Choice
