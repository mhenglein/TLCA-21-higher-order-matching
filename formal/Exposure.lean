import Unseen
import Project

/-! A terminating reduction to instances without visible unknowns,
    and decisions on two checkable classes. -/
namespace Matching.Exposure

variable {P Q : Problem} {b : Bool} {k : Nat} {a : Ty} {Γ : Ctx}

/-- The remaining obligation for this reduction. -/
theorem closure (test : Problem → Bool)
    (h : ∀ Q, hidden Q = true → (test Q = true ↔ Solvable Q)) (P : Problem) :
    (residuals P).any test = true ↔ Solvable P := by
  rw [List.any_eq_true,← reduced (P := P)]
  exact ⟨fun ⟨Q,m,e⟩ => ⟨Q,m,(h Q (unseen m).1).mp e⟩,
    fun ⟨Q,m,s⟩ => ⟨Q,m,(h Q (unseen m).1).mpr s⟩⟩

def ready (P : Problem) := (rest P).all (AtomPath.passes true)
/-- All remaining calls may have disappeared after one assignment.
    Check the open term against its closing by ground spares. -/
def closed (Q : Problem) := sub Focus.defaults Q.lhs

def independent (Q : Problem) := check Q.lhs (sub empty (closed Q))

theorem closed_iff (p : independent Q = true) :
    check (closed Q) Q.rhs = true ↔ Solvable Q := by
  rw [check_iff]
  constructor
  · exact fun h => ⟨Focus.defaults,h⟩
  · rintro ⟨σ,s⟩
    have e := (check_iff.mp p).subst σ
    rw [Focus.sub_closed] at e
    exact e.symm.trans s

def covered (Q : Problem) := AtomPath.sorted Q || independent Q
def accepts (P : Problem) := (residuals P).all covered

theorem pending_iff (l : List Nat) (Γ : Ctx) :
    (pending l Γ).all (AtomPath.passes true) = true ↔
    ∀ {a} (i : Var Γ a), i.level ∉ l → AtomPath.passes true a = true := by
  induction Γ with
  | nil => exact ⟨fun _ _ i => (nomatch i),fun _ => rfl⟩
  | cons a Γ ih =>
    rw [pending]
    split
    · next p =>
      rw [ih]
      constructor
      · intro h _ i m
        cases i with
        | vz => exact False.elim (m p)
        | vs j => exact h j m
      · exact fun h _ j m => h (.vs j) m
    · next p =>
      rw [List.all_cons,Bool.and_eq_true,ih]
      constructor
      · intro h _ i m
        cases i with
        | vz => exact h.1
        | vs j => exact h.2 j m
      · exact fun h => ⟨h .vz p,fun j m => h (.vs j) m⟩

theorem ready_iff : ready P = true ↔
    ∀ {a} (i : Var P.unknowns a), i.level ∉ visible P → AtomPath.passes true a = true :=
  pending_iff _ _

theorem ready_accepts (h : ready P = true) : accepts P = true := by
  rw [ready,rest_eq,List.all_eq_true] at h
  apply List.all_eq_true.mpr
  intro Q m
  exact (Bool.or_eq_true _ _).mpr (.inl (List.all_eq_true.mpr fun _ k => h _ ((unseen m).2 k)))

theorem sorted_ready (h : AtomPath.sorted P = true) : ready P = true :=
  ready_iff.mpr fun i _ => List.all_eq_true.mp h _ i.mem

def test (Q : Problem) :=
  if independent Q then check (closed Q) Q.rhs else AtomPath.solveSorted Q

theorem test_iff (s : covered Q = true) : test Q = true ↔ Solvable Q := by
  rw [test]
  split
  · next e => exact closed_iff e
  · next e => exact AtomPath.solveSorted_iff ((Bool.or_eq_true _ _ |>.mp s).resolve_right e)

def solve (P : Problem) := (residuals P).any test

theorem decision (p : accepts P = true) : solve P = true ↔ Solvable P := by
  rw [solve,List.any_eq_true,← reduced (P := P)]
  have h : ∀ Q ∈ residuals P, test Q = true ↔ Solvable Q :=
    fun _ m => test_iff (List.all_eq_true.mp p _ m)
  exact ⟨fun ⟨Q,m,e⟩ => ⟨Q,m,(h Q m).mp e⟩,
    fun ⟨Q,m,s⟩ => ⟨Q,m,(h Q m).mpr s⟩⟩

theorem decide_ready (p : ready P = true) : solve P = true ↔ Solvable P :=
  decision (ready_accepts p)

/-- The early test avoids constructing the tree twice if the types
    of all initially hidden components pass. -/
def answer? (P : Problem) (k : Nat) :=
  if ready P || accepts P then some (solve P) else Project.answer? P k

theorem verdict (e : answer? P k = some b) : b = true ↔ Solvable P := by
  rw [answer?] at e
  split at e
  · next h =>
    cases e
    exact decision ((Bool.or_eq_true _ _ |>.mp h).elim ready_accepts id)
  · exact Project.verdict e

theorem retains (e : Project.answer? P k = some b) : answer? P k = some b := by
  rw [answer?]
  split
  · next h =>
    exact congrArg some (Bool.eq_iff_iff.mpr
      ((decision ((Bool.or_eq_true _ _ |>.mp h).elim ready_accepts id)).trans
      (Project.verdict e).symm))
  · exact e

end Matching.Exposure
