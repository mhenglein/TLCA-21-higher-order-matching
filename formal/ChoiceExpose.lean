import ChoiceSplit

/-! After any expression is put in the hole, either every ground
test still returns a constant input directly or there is an
equivalent list of open tests strictly cheaper for every answer. -/
namespace Matching.Choice

variable {A B : Ty} {l : List (Row A)}

def slide (p : Map B A) (l : List (Row A)) := l.map (fun r => r.change p)

def Neutral (p : Map B A) (l : List (Row A)) := Ready (slide p l)

theorem preserved (p : Map B A) (l : List (Row A)) (v w : Obj B) :
    Same v w (slide p l) ↔ Same (p.act v) (p.act w) l := by
  simp [Same,slide,Row.after]

theorem amount (p : Map B A) (l : List (Row A)) (v : Obj B) :
    cost v (slide p l) = cost (p.act v) l := by
  induction l <;> simp_all [slide,cost,Row.after]

theorem drops (p : Map B A) (v : Ready l) (h : ¬Neutral p l) (x : Obj B) :
    cost x (focus (slide p l)) < cost (p.act x) l := by
  rw [← amount]
  unfold Neutral Ready at h
  obtain ⟨z,j⟩ := Classical.not_forall.mp h
  have m : z ∈ slide p l := Classical.byContradiction fun k => j (fun b => False.elim (k b))
  refine smaller m ?_ (fun o => j (fun _ => o)) x
  obtain ⟨r,u,rfl⟩ := List.mem_map.mp m
  obtain ⟨i,e,_⟩ := (v r u).1
  exact ⟨i,e⟩

def Reduces (p : Map B A) (l : List (Row A)) (k : List (Row B)) :=
  Ready k ∧ (∀ x, cost x k < cost (p.act x) l) ∧
    (∀ x y, Same x y k ↔ Same (p.act x) (p.act y) l)

theorem alternatives (p : Map B A) (v : Ready l) :
    Neutral p l ∨ Reduces p l (focus (slide p l)) := by
  by_cases h : Neutral p l
  · exact .inl h
  exact .inr ⟨all_open _,drops p v h,
    fun x y => (equivalent _ x y).trans (preserved p l x y)⟩

theorem direct {p : Map B A} (v : Neutral p l) {r : Row A} (m : r ∈ l) (s : Spine) :
    r.read (p.act (constant s B)) = s r.level := by
  rw [← Row.after]
  exact (v _ (List.mem_map_of_mem m)).2 s

theorem stretch {p : Map B A} (v : Neutral p l) {r : Row A} (m : r ∈ l) (u : Obj B) :
    r.read (p.act (constant (fun _ => r.read (p.act u)) B)) = r.read (p.act u) :=
  direct v m _

end Matching.Choice
