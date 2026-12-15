import Select

namespace Matching.Focus
variable {Γ : Ctx} {a b : Ty} {t : Tm [] b} {P : Problem}

def remove (t : Tm [] b) : (Γ : Ctx) → Removal t Γ
  | [] => start t
  | a :: Γ =>
    let p := remove t Γ
    if h : can a.result t then dropOne p (pick a.result t) h else leaveOne a p

def residual (P : Problem) :=
  problem (sub (remove P.rhs P.unknowns).replace P.lhs) P.rhs

theorem residual_iff (P : Problem) : Solvable (residual P) ↔ Solvable P :=
  remove_iff _ _

theorem stays (t : Tm [] b) (Γ : Ctx) :
    (remove t Γ).rest = Γ.filter (fun a => !can a.result t) := by
  induction Γ with
  | nil => rfl
  | cons a Γ ih =>
    rw [remove,List.filter_cons]
    by_cases h : can a.result t = true
    · simp only [h,dite_eq_left,dropOne,Bool.not_true,Bool.false_eq_true,ite_false]
      exact ih
    · simp only [Bool.eq_false_iff.mpr h,Bool.not_false,ite_true,dite_eq_right h,leaveOne]
      exact congrArg _ ih

def finished (P : Problem) := P.unknowns.all (fun a => can a.result P.rhs)

theorem finished_iff (P : Problem) : finished P = true ↔ (residual P).unknowns = [] := by
  change _ ↔ (remove _ _).rest = []
  rw [stays,finished,List.all_eq_true,List.eq_nil_iff_forall_not_mem]
  simp only [List.mem_filter,Bool.not_eq_true',not_and,Bool.not_eq_false]

/-- Perform a direct conversion when all unknowns have been removed. -/
def direct? (P : Problem) : Option Bool :=
  match P with
  | ⟨[],_,v,t⟩ => some (check v t)
  | ⟨_::_,_,_,_⟩ => none

theorem alone {v t : Tm [] b} : check v t = true ↔ Solvable (problem v t) := by
  rw [check_iff]
  constructor
  · intro h
    exact ⟨vars,by change Conv (sub vars v) t; rw [sub_id]; exact h⟩
  · rintro ⟨σ,h⟩
    change Conv (sub σ v) t at h
    erw [empty_unique σ vars,sub_id] at h
    exact h

def tryRest (P : Problem) :=
  match direct? P with
  | some b => some b
  | none => check? P

theorem interpreted {r : Bool} (h : tryRest P = some r) : r = true ↔ Solvable P := by
  obtain ⟨Γ,b,v,t⟩ := P
  cases Γ with
  | nil =>
    have e : check v t = r := Option.some.inj h
    rw [← e]
    exact alone
  | cons => exact checked h

/-- Solve the smaller equation first, keeping all earlier verdicts. -/
def answer? (P : Problem) :=
  match tryRest (residual P) with
  | some r => some r
  | none => check? P

theorem verdict {r : Bool} (h : answer? P = some r) : r = true ↔ Solvable P := by
  unfold answer? at h
  split at h
  · next p => cases h; exact (interpreted p).trans (residual_iff P)
  · exact checked h

theorem keeps {r : Bool} (h : check? P = some r) : answer? P = some r := by
  rw [answer?]
  split
  · next p =>
    apply congrArg some
    exact Bool.eq_iff_iff.mpr (((interpreted p).trans (residual_iff P)).trans (checked h).symm)
  · exact h

theorem stop (s : AtomPath.sorted (residual P) = true) :
    ∃ r, answer? P = some r ∧ (r = true ↔ Solvable P) := by
  have e (Q : Problem) (m : AtomPath.sorted Q = true) : ∃ r, tryRest Q = some r := by
    rw [tryRest]
    split
    · exact ⟨_,rfl⟩
    · rw [check?,Demand.check?,Demand.accepts,m,Bool.true_or,ite_eq_left rfl]
      exact ⟨_,rfl⟩
  obtain ⟨r,m⟩ := e _ s
  have y : answer? P = some r := by rw [answer?,m]
  exact ⟨_,y,verdict y⟩

theorem complete (h : finished P = true) :
    ∃ r, answer? P = some r ∧ (r = true ↔ Solvable P) := by
  apply stop
  rw [AtomPath.sorted,(finished_iff P).mp h]
  rfl

def solveRest (P : Problem) := (answer? P).getD false

theorem decision (s : AtomPath.sorted (residual P) = true) :
    solveRest P = true ↔ Solvable P := by
  obtain ⟨r,e,h⟩ := stop s
  rw [solveRest,e]
  exact h

end Matching.Focus
