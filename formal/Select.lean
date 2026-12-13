import Decode

/-! A finite test decides existence of a usable answer. Recover a
    candidate from the first occurrence, and check it against them all. -/
namespace Matching.Focus
variable {Γ : Ctx} {a b : Ty} {t : Tm [] b} {i d : Nat}

def positions (i : Nat) : Option Nat → Nat → Code → List (Nat × Code)
  | some 0, n, c => [(n,c)]
  | _, _, .con _ | _, _, .var _ => []
  | q, n, .lam u => positions i (step q) (n+1) u
  | _, n, .app a f u => positions i none n f ++ positions i (mark i a) n u

def validAt (i : Nat) (s : Spine) (p : Nat × Code) :=
  clearBelow i p.2 && decide (s p.1 = p.2)

theorem listed (i : Nat) (s : Spine) (q : Option Nat) (n : Nat) (c : Code) :
    matchesAt i s q n c = (positions i q n c).all (validAt i s) := by
  induction c generalizing q n with
  | var | con =>
    cases q with
    | none => rfl
    | some m => cases m <;> simp [matchesAt,positions,validAt]
  | lam u ih =>
    by_cases e : q = some 0
    · subst q; simp [matchesAt,positions,validAt]
    cases q with
    | none => exact ih _ _
    | some m => cases m with
      | zero => exact False.elim (e rfl)
      | succ => exact ih _ _
  | app a f u ih ik =>
    by_cases e : q = some 0
    · subst q; simp [matchesAt,positions,validAt]
    have h := congr (congrArg Bool.and (ih none n)) (ik (mark i a) n)
    cases q with
    | none => rw [positions,List.all_append]; exact h; exact e
    | some m => cases m with
      | zero => exact False.elim (e rfl)
      | succ => rw [positions,List.all_append]; exact h; exact e

def pick (i : Nat) (t : Tm [] b) : Tm [] (.atom i) :=
  match positions i (mark i b) 0 (nf t) with
  | [] => .con 0
  | (d,c) :: _ => propose i d c

def can (i : Nat) (t : Tm [] b) := usable t (pick i t)

theorem selection (i : Nat) (t : Tm [] b) :
    can i t = true ↔ ∃ x : Tm [] (.atom i), usable t x = true := by
  refine ⟨fun h => ⟨_,h⟩,?_⟩
  rintro ⟨x,h⟩
  unfold can pick
  unfold usable at h ⊢
  rw [listed] at h ⊢
  cases e : positions i (mark i b) 0 (nf t) with
  | nil => rfl
  | cons p l =>
    obtain ⟨d,c⟩ := p
    rw [e] at h
    have m := (List.all_eq_true.mp ((Bool.and_eq_true _ _).mp h).2) _ List.mem_cons_self
    have r : atDepth x d = c := of_decide_eq_true ((Bool.and_eq_true _ _).mp m).2
    subst c
    have v : atDepth (propose i d (atDepth x d)) = atDepth x :=
      (proposal x d).semantic rigid reflectVars
    simp only [v]
    exact h

end Matching.Focus
