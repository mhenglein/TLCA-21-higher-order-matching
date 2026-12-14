import TraceCutChange
import Examples

/-! Uniform first visits and a common nonleaf answer on the
diagonal. Requiring every independent mixture to give this answer
would exclude all terms. -/
namespace Matching.TraceCut

open Examples

abbrev Chain := [Unary 0,Unary 0]

def first : Trial Chain :=
  ⟨(push (.var .vz) (push (.lam (.var .vz)) empty) : Sub Chain [Unary 0])⟩

def second : Trial Chain :=
  ⟨(push (.lam (.var .vz)) (push (.var .vz) empty) : Sub Chain [Unary 0])⟩

def bothId : Trial Chain :=
  ⟨(push (.lam (.var .vz)) (push (.lam (.var .vz)) empty) : Sub Chain [Unary 0])⟩

def answer : Tm Chain A := .app (.var .vz) (.app (.var (.vs .vz)) (.con 0))

def wanted : Tm [Unary 0] A := .app (.var .vz) (.con 0)

theorem diagonal_order : Ordered 0 [first,second] := by
  apply below
  intro _ x
  cases x with
  | vz =>
    refine ⟨first,by simp,?_⟩
    intro p h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl <;> exact fun _ _ _ _ h => nomatch h
  | vs x =>
    cases x with
    | vz =>
      refine ⟨second,by simp,?_⟩
      intro p h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl <;> exact fun _ _ _ _ h => nomatch h
    | vs x => cases x

theorem diagonal_yes :
    Conv (sub first.give answer) wanted ∧ Conv (sub second.give answer) wanted :=
  ⟨conv_iff.mpr rfl,conv_iff.mpr rfl⟩

theorem from_both : ∀ {a} (j : Var Chain a), ∃ p ∈ [first,second], p.actual j = bothId.actual j := by
  intro _ j
  cases j with
  | vz => exact ⟨second,by simp,rfl⟩
  | vs j =>
    cases j with
    | vz => exact ⟨first,by simp,rfl⟩
    | vs j => cases j

theorem mixed_no (v : Tm Chain A) : ¬Conv (sub bothId.give v) wanted := by
  intro h
  let e (b : Bool) : Assignment Cellular.Bits [Unary 0] :=
    extend (a := Unary 0) (D := Cellular.Bits) (fun _ => b) (Cellular.raw Cellular.nil)
  have u (b : Bool) := h.semantic Cellular.off (e b)
  have eq : @Trial.use Chain bothId Cellular.Bits Cellular.off (e false) =
      @Trial.use Chain bothId Cellular.Bits Cellular.off (e true) := by
    funext _ j
    cases j with
    | vz => rfl
    | vs j => cases j with
      | vz => rfl
      | vs j => cases j
  have r (b : Bool) : eval Cellular.off (bothId.use Cellular.off (e b)) v = b := by
    have y := u b
    erw [eval_sub] at y
    exact y
  have l := r false
  rw [eq,r] at l
  cases l

end Matching.TraceCut
