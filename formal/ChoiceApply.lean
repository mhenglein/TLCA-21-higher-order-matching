import ChoiceAssemble

/-! A trial on the pointwise action of a ground template.
The children are closed terms of a common type. An arbitrary
expression supplies the static input for each child on this
trial. Its result may still depend on the local binders. -/
namespace Matching.Choice

variable {A B : Ty} {I : Type}

def mean (w : Tm [] B) := eval rigid reflectVars w

def constMap (w : Tm [] B) : Map B B := ⟨(show Frame B [] from fun i => nomatch i),w⟩

theorem frozen (p : Map B A) (w : Tm [] B) :
    ∃ f : Map B A, ∀ v, f.act v = p.act (mean w) := by
  let g := constMap w
  refine ⟨⟨lift g p.env,sub (plug g p.env) p.term⟩,?_⟩
  intro v
  have z : g.act v = mean w := by
    unfold Map.act mean
    congr 1
    funext _ j; cases j
  rw [← z]
  simp only [Map.act,eval_sub,put_eval]

structure Case (I : Type) (A B : Ty) where
  row : Row A
  openRow : Open row
  pattern : Pattern I A
  input : I → Map B A

def Case.read (c : Case I A B) (s : I → Tm [] B) :=
  c.row.read (c.pattern.apply (fun i => (c.input i).act (mean (s i))))

def Case.bare (c : Case I A B) (i : I) (u : Tm [] B) :=
  c.row.read ((c.input i).act (mean u))

variable [DecidableEq I]

theorem Case.job (c : Case I A B) (s : I → Tm [] B) (i : I) :
    ∃ j : Job A B, (j.Cell ∧ Open j.row) ∧
      (∀ w, c.read (edit s i w) = j.test.read (mean w)) ∧
      (∀ w, c.bare i w = j.row.read (j.child (mean w))) := by
  have a (k) := frozen (c.input k) (s k)
  let u (k) := Classical.choose (a k)
  let v (k) := if k = i then c.input i else u k
  obtain ⟨f,h⟩ := c.pattern.comp v
  refine ⟨⟨c.row,f,(c.input i).act⟩,⟨?_,c.openRow⟩,?_,fun _ => rfl⟩
  · refine ⟨I,_,fun x k => (v k).act x,template c.pattern.names c.pattern.term,?_,h⟩
    intro k
    by_cases q : k = i
    · left; subst k; simp [v]
    · right; intro x y
      dsimp only
      rw [show v k = u k from ite_eq_right q]
      exact (Classical.choose_spec (a k) x).trans (Classical.choose_spec (a k) y).symm
  · intro w
    simp only [Case.read,Job.test,Row.after,h]
    congr 2
    funext k
    by_cases q : k = i
    · subst k; simp [v,edit]
    · simp only [v,edit,ite_eq_right q]
      exact (Classical.choose_spec (a k) _).symm

end Matching.Choice
