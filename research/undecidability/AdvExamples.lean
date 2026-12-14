import AdvBypass
import AdvGuards

/-! Controls for the reconstruction and the scope of the counterexample. -/
namespace Matching.Adversary.Examples

abbrev o := O 0
abbrev U := K 0 1
abbrev B := K 0 2

def a : Tm Γ o := .con 2
def b : Tm Γ o := .con 3
def F : Tm Γ U := .con 4

def six : Bypass.Letters 6 :=
  ⟨0,1,2,3,4,5,by decide,by decide,by decide,by decide,by decide⟩

theorem six_guard (u : Tm Γ (K 0 6)) :
    Conv (Bypass.use six u (Bypass.ident 0 6)) u :=
  Bypass.guard six u

def unary : Guard [] 0 1 := ⟨(empty : Sub [] []),fun _ => a⟩
def wrong : Row [U] 0 := ⟨(push F empty : Sub [U] []),a⟩

/-- Substitution of the rigid F for u forces F a, not a. -/
theorem need_stop : ¬ HasBody (original [unary] [wrong]) := by
  rintro ⟨t,h⟩
  have p := specialize unary (h _ List.mem_cons_self) (F : Tm [] U) empty
  have q : wrong.pass t := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have e : Conv (Γ := []) (.app F a) a := by
    refine p.symm.trans (Conv.trans ?_ q)
    apply sub_congr
    intro _ x
    cases x with
    | vz => exact .refl _
    | vs x => cases x
  have c := e.same_nf
  cases c

theorem omitted : HasBody [unary.pick 0,wrong] := by
  refine ⟨a,?_⟩
  intro r m
  simp at m
  rcases m with rfl|rfl <;> exact .refl _

theorem negative : solve [unary] [wrong] = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  exact need_stop ((packed _).mp ((solve_iff [unary] [wrong] rfl).mp h))

def eitherHead : Guard [B] 0 1 :=
  ⟨(push (proj 0 0) empty : Sub [B] []),fun _ => a⟩

def skip : Row [U,B] 0 :=
  ⟨(push F (push (proj 0 1) empty) : Sub [U,B] []),b⟩

def branch : Body [B] 0 1 :=
  .app (.app (.var (.vs .vz)) (.app (.var .vz) a)) b

theorem positive : solve [eitherHead] [skip] = true := by
  apply (solve_iff [eitherHead] [skip] rfl).mpr
  apply (packed _).mpr
  refine ⟨branch,?_⟩
  intro r m
  simp [original] at m
  rcases m with rfl|rfl <;> exact conv_iff.mpr rfl

/-- The outer copy is needed when the ordinary input is a constructor. -/
theorem outer : skip.pass branch ∧ ¬ skip.pass (copy branch) ∧ skip.pass (rebuild branch) := by
  have h : skip.pass branch := conv_iff.mpr rfl
  refine ⟨h,?_,leaf_pass branch skip rfl h⟩
  intro p
  have e := p.same_nf
  cases e

def twice : Body [] 0 1 := .app (.var .vz) (.app (.var .vz) a)

/-- Seeing the projection and stop cannot count a repeated visit. -/
theorem multiplicity :
    (∀ r ∈ unary.tests, r.pass twice) ∧ ¬ unary.original.pass twice := by
  constructor
  · intro r m
    rcases List.mem_cons.mp m with rfl|m
    · exact conv_iff.mpr rfl
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp m
    have : j = 0 := Subsingleton.elim _ _
    subst j
    exact conv_iff.mpr rfl
  · intro h
    have e := h.same_nf
    cases e

end Matching.Adversary.Examples
