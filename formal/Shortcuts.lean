import CellDecision

/-! A shallow search gives positive answers cheaply. A pair of
    probes can refute a match before width enumeration. -/
namespace Matching.Cellular
variable {Γ : Ctx} {a b : Ty} {P : Problem} {k : Nat} {r : Bool}

def insensitive (v : Tm Γ (a ⇒ b)) :=
  check (.app v (.con 0)) (.app v (.con 1))

theorem transport (v : Tm Γ (a ⇒ b)) (t : Tm [] (a ⇒ b)) (σ : Sub Γ [])
    (h : Conv (sub σ v) t) (p : insensitive v = true) : insensitive t = true := by
  have l := ((check_iff.mp p).subst σ)
  exact check_iff.mpr ((Conv.app h.symm (.refl _)).trans (l.trans (Conv.app h (.refl _))))

def conflict : Problem → Bool
  | ⟨_,.atom _,_,_⟩ => false
  | ⟨_,.arr _ _,v,t⟩ => insensitive v && !insensitive t

theorem conflict_no (m : conflict P = true) : ¬ Solvable P := by
  obtain ⟨Γ,a,v,t⟩ := P
  cases a with
  | atom => cases m
  | arr =>
    rintro ⟨σ,h⟩
    obtain ⟨p,q⟩ := (Bool.and_eq_true _ _).mp m
    have e : (!insensitive t) = true := q
    rw [transport v t σ h p] at e
    cases e

def test (P : Problem) (k : Nat) :=
  if conflict P then some false else if search P k then some true else answer? P

theorem result (h : test P k = some r) : r = true ↔ Solvable P := by
  rw [test] at h
  split at h
  · next q =>
    cases h
    exact iff_of_false Bool.false_ne_true (conflict_no q)
  split at h
  · next q =>
    cases h
    exact iff_of_true rfl (search_sound q)
  · exact verdict h

theorem covered (h : answer? P = some r) : test P k = some r := by
  rw [test]
  split
  · next q =>
    have e := Bool.eq_false_iff.mpr (fun d => conflict_no q ((verdict h).mp d))
    rw [e]
  split
  · next q => rw [(verdict h).mpr (search_sound q)]
  · exact h

theorem stops (p : shells P = true) (k : Nat) :
    ∃ b, test P k = some b ∧ (b = true ↔ Solvable P) := by
  obtain ⟨b,h,e⟩ := total p
  exact ⟨b,covered h,e⟩

end Matching.Cellular
