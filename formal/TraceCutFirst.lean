import TraceCutWord

/-! A cut can be nested or repeated. It fires precisely when its
letter occurs before the first ordinary head. Simultaneous cuts
are resolved by the first such letter. -/
namespace Matching.TraceCut

variable {i j : Nat} {Γ : Ctx} {w v : List Nat} {S : Nat → Bool}

def stop (S : Nat → Bool) (f : Nat → Spine) : Paint := fun k x => if S k then f k else x

theorem win (h : w.find? S = some j) (f : Nat → Spine) (x : Spine) :
    w.foldr (stop S f) x = f j := by
  induction w with
  | nil => cases h
  | cons k w ih =>
    by_cases q : S k = true
    · have r : k = j := Option.some.inj ((List.find?_cons_of_pos q).symm.trans h)
      simp [stop,q,r.symm]
    · rw [List.find?_cons_of_neg q] at h
      exact (ite_eq_right q).trans (ih h)

theorem miss (h : w.find? S = none) (f : Nat → Spine) (x : Spine) :
    w.foldr (stop S f) x = x := by
  induction w with
  | nil => rfl
  | cons k w ih =>
    have q := List.find?_eq_none.mp h k List.mem_cons_self
    rw [List.find?_cons_of_neg q] at h
    exact (ite_eq_right q).trans (ih h)

theorem fires (p : Trial Γ) (t : Marked Γ i) (S : Nat → Bool) (j n : Nat) :
    (visits p t).find? S = some j ↔
      ∀ f, printed p t (stop S f) n = f j n := by
  obtain ⟨r,h,z⟩ := word p t
  constructor
  · intro q f
    rw [h,win q]
  · intro q
    cases e : (visits p t).find? S with
    | none =>
      obtain ⟨k,a⟩ := z n
      have eq (x : Code) : Choice.root x = k := by
        have l := q (fun _ _ => x)
        rw [h,miss e] at l
        exact l ▸ a _
      cases (eq (.con 1)).trans (eq (.var 1)).symm
    | some k =>
      have r := q (fun a _ => .con a)
      rw [h,win e] at r
      exact congrArg some (Code.con.inj r)

def Earlier (w v : List Nat) :=
  ∀ (S : Nat → Bool) j, w.find? S = some j → v.find? S = some j

theorem earlier_filter (h : Earlier w v) (S : Nat → Bool) :
    Earlier (w.filter S) (v.filter S) := by
  intro T j
  rw [List.find?_filter,List.find?_filter]
  exact h _ j

theorem initial (w v : List Nat) (h : Earlier w v) :
    w.eraseDups <+: v.eraseDups := by
  cases w with
  | nil => exact ⟨_,rfl⟩
  | cons a w =>
    have e := h (fun _ => true) a rfl
    cases v with
    | nil => cases e
    | cons b v =>
      have eq : b = a := Option.some.inj e
      subst b
      let F := fun k => !(k == a)
      have m : Earlier (w.filter F) (v.filter F) := by
        have r := earlier_filter h F
        simp only [List.filter_cons, show F a = false by simp [F], Bool.false_eq_true,ite_false] at r
        exact r
      obtain ⟨u,l⟩ := initial _ _ m
      rw [List.eraseDups_cons,List.eraseDups_cons]
      exact ⟨u,congrArg (List.cons a) l⟩
termination_by w.length
decreasing_by
  have t := List.length_filter_le (fun k => !(k == a)) w
  simp_all only [List.length_cons]
  omega

end Matching.TraceCut
