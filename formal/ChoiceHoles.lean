import ChoiceTemplate

/-! Vary one child at a time. Its value can depend on the
environment of a call. A ground template can use this value at
several holes, but it cannot use the environment in any other way
except through the other, presently fixed, children. -/
namespace Matching.Choice

structure Job (A B : Ty) where
  row : Row A
  fill : Map B A
  child : Obj B → Obj A

variable {A B : Ty}

def Job.test (j : Job A B) := j.row.change j.fill

def Job.Picks (j : Job A B) := ∀ x, j.fill.act x = j.child x

def Job.Ignores (j : Job A B) := ∀ x y, j.fill.act x = j.fill.act y

def Job.Cell (j : Job A B) :=
  ∃ (I : Type) (C : (I → Spine) → Spine) (v : Obj B → I → Obj A),
    Static C ∧ (∀ i, (∀ x, v x i = j.child x) ∨ (∀ x y, v x i = v y i)) ∧
    ∀ x, j.fill.act x = bundle C A (v x)

theorem Job.three {j : Job A B} (h : j.Cell) (u : Open j.row) :
    j.Picks ∨ j.Ignores ∨ ¬Open j.test := by
  obtain ⟨I,C,v,r,k,e⟩ := h
  rcases r with ⟨i,z⟩ | r
  · have q (x) : j.fill.act x = v x i := (e x).trans (pick z A _)
    rcases k i with a | b
    · exact .inl (fun x => (q x).trans (a x))
    · exact .inr (.inl (fun x y => (q x).trans ((b x y).trans (q y).symm)))
  · right; right
    obtain ⟨d,t⟩ := r j.row.level
    apply rigid_drop (k := d) u
    intro x
    rw [e]
    exact same_head t _ _

def tests (l : List (Job A B)) := l.map Job.test

def Well (l : List (Job A B)) := ∀ j ∈ l, j.Cell ∧ Open j.row

def Cheaper (l : List (Job A B)) (rs : List (Row B)) :=
  Ready rs ∧ (∀ x, cost x rs < cost x (tests l)) ∧
  (∀ x y, Same x y rs ↔ Same x y (tests l))

theorem remove_ignored {j : Job A B} (h : j.Ignores) (x y : Obj B) :
    j.test.read x = j.test.read y := by
  rw [Job.test,Row.after,Row.after,h x y]

theorem ignore_one (j : Job A B) (h : j.Ignores) (ls rs : List (Job A B)) :
    Cheaper (ls ++ j :: rs) (focus (tests (ls ++ rs))) := by
  refine ⟨all_open _,fun x => ?_,fun x y => ?_⟩
  · refine Nat.lt_of_le_of_lt (nonincrease _ _) ?_
    simp only [tests,List.map_append,List.map_cons,cost_append,cost]
    have := positive (j.test.read x)
    omega
  · rw [equivalent]
    simp only [tests,List.map_append,List.map_cons,same_append]
    have eq : Same x y (j.test :: tests rs) ↔ Same x y (tests rs) := by
      simp [Same,remove_ignored h x y]
    unfold tests at eq
    rw [eq]

end Matching.Choice
