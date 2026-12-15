import OnceFive

/-! Small exact checks. Do not evaluate the full table bound. -/
namespace Matching.OnceFive.Tests

abbrev O := Ty.atom 0
abbrev U := O ⇒ O
abbrev K := U ⇒ U ⇒ O
abbrev A := K ⇒ O
abbrev T := A ⇒ O
abbrev C := U ⇒ O ⇒ O

def one : Tm [] C := .lam (.lam (.app (.var (.vs .vz)) (.var .vz)))

/-- λ f x. Z (λ k. k f (λ _. x)). The second variant hides f. -/
def input (live : Bool) : Tm [T] C :=
  .lam (.lam (.app (.var (.vs (.vs .vz)))
    (.lam (.app (.app (.var .vz)
      (if live then .var (.vs (.vs .vz)) else .lam (.var .vz)))
        (.lam (.var (.vs (.vs .vz))))))))

def problem (live : Bool) : Problem := ⟨[T],C,input live,one⟩

/-- The erased subterm uses a second atom and a symbol of order seven. -/
abbrev Foreign := T ⇒ Ty.atom 1
def junk {Γ : Ctx} : Tm Γ O := .app (.con 8 : Tm Γ (Foreign ⇒ O)) (.con 9)

/-- λ h. h (λ p q. p (h (λ r s. q junk))). Captures the outer q. -/
def nested : Tm [] T :=
  .lam (.app (.var .vz) (.lam (.lam (.app (.var (.vs .vz))
    (.app (.var (.vs (.vs .vz))) (.lam (.lam (.app (.var (.vs (.vs .vz))) junk))))))))

def twice : Tm [] T :=
  .lam (.app (.var .vz) (.lam (.lam (.app (.var (.vs .vz))
    (.app (.var (.vs .vz)) (.app (.var .vz) junk))))))

theorem positive : Solves (problem true) (root nested) := conv_iff.mpr rfl

theorem wrong_count : ¬ Solves (problem true) (root twice) := by
  intro h
  have e := h.same_nf
  change nf (sub (root twice) (input true)) = nf one at e
  exact (by decide : nf (sub (root twice) (input true)) ≠ nf one) e

def zero : (a : Ty) → Val (fun _ => Nat) a
  | .atom _ => (0 : Nat)
  | _ ⇒ b => fun _ => zero b

/-- The left side ignores f for every legal substitution, even with
arbitrary other symbols. The right distinguishes the two functions. -/
theorem negative : ¬ Solvable (problem false) := by
  rintro ⟨σ,e⟩
  change Conv (sub σ (input false)) one at e
  have h := e.semantic (fun a _ => zero a) (fun i => nomatch i)
  erw [eval_sub (D := fun _ => Nat)] at h
  have p := congrFun (congrFun h (fun _ => (0 : Nat))) (0 : Nat)
  have q := congrFun (congrFun h (fun _ => (1 : Nat))) (0 : Nat)
  exact Nat.zero_ne_one (p.symm.trans q)

theorem promised (live : Bool) : Single (problem live) ∧ count (code (input live)) = 1 := by
  cases live <;> exact ⟨⟨⟨T,rfl,by decide⟩,rfl,by simp [problem,input,symbols],
    by simp [problem,one,symbols]⟩,rfl⟩

theorem verdicts : solve (problem true) = true ∧ solve (problem false) = false := by
  exact ⟨(solve_iff _ (promised true).1).mpr ⟨_,positive⟩,
    Bool.eq_false_iff.mpr (fun h => negative ((solve_iff _ (promised false).1).mp h))⟩

/-- λ b f x. (λ z. b z z) (Z (λ k. x)) -/
def copied : Tm [T] ((O ⇒ O ⇒ O) ⇒ C) :=
  .lam (.lam (.lam (.app
    (.lam (.app (.app (.var (.vs (.vs (.vs .vz)))) (.var .vz)) (.var .vz)))
    (.app (.var (.vs (.vs (.vs .vz)))) (.lam (.var (.vs .vz)))))))

/-- λ f x. (λ z. x) (Z (λ k. x)) -/
def dropped : Tm [T] C :=
  .lam (.lam (.app (.lam (.var (.vs .vz)))
    (.app (.var (.vs (.vs .vz))) (.lam (.var (.vs .vz))))))

theorem hidden : count (code copied) = 1 ∧ count (nf copied) = 2 ∧
    count (code dropped) = 1 ∧ count (nf dropped) = 0 := ⟨rfl,rfl,rfl,rfl⟩

def top : {Γ : Ctx} → {a : Ty} → Tm Γ a → Nat
  | _, a, .var _ | _, a, .con _ => a.order
  | _, a ⇒ b, .lam t => max (a ⇒ b).order (top t)
  | _, a, .app f t => max a.order (max (top f) (top t))

theorem orders : T.order = 5 ∧ top (input true) = 5 ∧ top one = 3 ∧
    top nested = 7 := by decide

end Matching.OnceFive.Tests
