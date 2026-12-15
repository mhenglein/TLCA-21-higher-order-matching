import QFTemplates

/-! # Evaluation of the structural templates -/

namespace Matching.Adversary.Five

variable {m : Nat} (M : Queue.Machine m)

theorem basic_root (b : Basic) (k : Value OneChild) :
    atCode (rootCode (.inl b)) k = invoke k (basicRoot b) (basicInitial b) := by
  cases b with
  | spine | scope => rfl
  | charge i | count i | first i | copy i => cases i <;> rfl
  | pair j i => cases j <;> cases i <;> rfl
  | path i s => cases i <;> cases s <;> rfl

theorem basic_stop (b : Basic) (e : End M) :
    atCode (stopCode (.inl b)) = stopValue (basicOps M b) e := by
  cases b with
  | spine | scope => rfl
  | charge i | count i | first i | copy i => cases i <;> rfl
  | pair j i => cases j <;> cases i <;> rfl
  | path i s => cases i <;> cases s <;> rfl

theorem basic_put (b : Basic) (a : Move m) (g : a.get = false) :
    atCode (putCode (.inl b)) = putValue (basicOps M b) a := by
  rcases a with ⟨src,h,bit⟩
  change h = false at g
  subst h
  cases b with
  | spine | scope => rfl
  | charge i | count i | first i | copy i => cases i <;> rfl
  | pair j i => cases j <;> cases i <;> rfl
  | path i s => cases i <;> cases s <;> rfl

theorem basic_get (b : Basic) (a : Move m) (g : a.get = true) :
    atCode (getCode (.inl b)) = getValue (basicOps M b) a := by
  rcases a with ⟨src,h,bit⟩
  change h = true at g
  subst h
  cases b with
  | spine | scope => rfl
  | charge i | count i | first i | copy i => cases i <;> rfl
  | pair j i => cases j <;> cases i <;> rfl
  | path i s => cases i <;> cases s <;> rfl

end Matching.Adversary.Five
