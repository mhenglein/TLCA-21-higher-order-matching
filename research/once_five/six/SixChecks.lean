import OnceSix
import OnceChecks

/-! One actual order-five operation. Its order-four callback re-enters
itself below a function binder. The candidate calls the operation again
and reaches back into the earlier invocation. -/
namespace Matching.OnceSix.Tests
open OnceFive (root count solve)
open OnceFive.Tests (O U C one top junk)

abbrev R := U ⇒ O
abbrev K := R ⇒ R ⇒ O
abbrev A := K ⇒ O
abbrev T := A ⇒ O

/-- λ u. f (k (λ v. u (v x)) (λ v. u x)). When live is false
replace f by identity. -/
def first {Γ : Ctx} (live : Bool) : Tm (K :: O :: U :: Γ) R :=
  .lam (.app (if live then .var (.vs (.vs (.vs .vz))) else .lam (.var .vz))
    (.app (.app (.var (.vs .vz))
      (.lam (.app (.var (.vs .vz)) (.app (.var .vz) (.var (.vs (.vs (.vs .vz))))))))
      (.lam (.app (.var (.vs .vz)) (.var (.vs (.vs (.vs .vz))))))))

/-- λ k. k (first k) (λ v. x) -/
def actual {Γ : Ctx} (live : Bool) : Tm (O :: U :: Γ) A :=
  .lam (.app (.app (.var .vz) (first live)) (.lam (.var (.vs (.vs .vz)))))

def input (live : Bool) : Tm [T] C :=
  .lam (.lam (.app (.var (.vs (.vs .vz))) (actual live)))
def problem (live : Bool) : Problem := ⟨[T],C,input live,one⟩

/-- λ h. h (λ p q. p (λ z. h (λ r s. q (λ w. junk)))) -/
def nested : Tm [] T :=
  .lam (.app (.var .vz)
    (.lam (.lam (.app (.var (.vs .vz)) (.lam
      (.app (.var (.vs (.vs (.vs .vz))))
        (.lam (.lam (.app (.var (.vs (.vs (.vs .vz)))) (.lam junk))))))))))

theorem positive : Solves (problem true) (root nested) := conv_iff.mpr rfl

theorem negative : ¬ Solvable (problem false) := by
  rintro ⟨σ,e⟩
  change Conv (sub σ (input false)) one at e
  have h := e.semantic (fun a _ => OnceFive.Tests.zero a) (fun i => nomatch i)
  erw [eval_sub (D := fun _ => Nat)] at h
  have p := congrFun (congrFun h (fun _ => (0 : Nat))) (0 : Nat)
  have q := congrFun (congrFun h (fun _ => (1 : Nat))) (0 : Nat)
  exact Nat.zero_ne_one (p.symm.trans q)

theorem promised (live : Bool) : Single (problem live) ∧ count (code (input live)) = 1 := by
  cases live <;> exact ⟨⟨⟨T,rfl,by decide⟩,rfl,by simp [problem,input,actual,first,symbols],
    by simp [problem,OnceFive.Tests.one,symbols]⟩,rfl⟩

theorem verdicts : solve (problem true) = true ∧ solve (problem false) = false :=
  ⟨(solve_iff _ (promised true).1).mpr ⟨_,positive⟩,
    Bool.eq_false_iff.mpr (fun h => negative ((solve_iff _ (promised false).1).mp h))⟩

theorem orders : T.order = 6 ∧ A.order = 5 ∧ K.order = 4 ∧ R.order = 3 ∧
    top (input true) = 6 ∧ top (input false) = 6 ∧ top one = 3 ∧ top nested = 7 := by decide

def copied : Tm [T] ((O ⇒ O ⇒ O) ⇒ C) :=
  .lam (.lam (.lam (.app
    (.lam (.app (.app (.var (.vs (.vs (.vs .vz)))) (.var .vz)) (.var .vz)))
    (.app (.var (.vs (.vs (.vs .vz)))) (actual true)))))

def dropped : Tm [T] C :=
  .lam (.lam (.app (.lam (.var (.vs .vz)))
    (.app (.var (.vs (.vs .vz))) (actual true))))

theorem hidden : count (code copied) = 1 ∧ count (nf copied) = 2 ∧
    count (code dropped) = 1 ∧ count (nf dropped) = 0 := ⟨rfl,rfl,rfl,rfl⟩

/- The ability to insert otherwise unavailable ground spares matters. -/
abbrev B := K ⇒ O ⇒ O
abbrev Z := B ⇒ O

def requireSpare : Tm [Z] C :=
  .lam (.lam (.app (.var (.vs (.vs .vz))) (.lam (.lam
    (.app (.var (.vs (.vs (.vs .vz)))) (.var (.vs (.vs .vz))))))))

def withSpare : Tm [] Z :=
  .lam (.app (.app (.var .vz) (.lam (.lam (.app (.var .vz) (.lam (.var .vz)))))) junk)

def holds : Ty → Prop
  | .atom _ => False
  | a ⇒ b => holds a → holds b

theorem inhabited {Γ : Ctx} {a : Ty} (t : Tm Γ a) (p : symbols t ⊆ [])
    (e : ∀ {b} (_ : Var Γ b), holds b) : holds a := by
  induction t with
  | var i => exact e i
  | con _ => exact False.elim (List.not_mem_nil (p List.mem_cons_self))
  | app _ _ l r =>
    exact (l (fun _ h => p (List.mem_append_left _ h)) e)
      (r (fun _ h => p (List.mem_append_right _ h)) e)
  | lam _ ih =>
    rw [holds]
    intro q
    apply ih p
    intro _ i
    cases i with
    | vz => exact q
    | vs i => exact e i

theorem spare_case : Z.order = 6 ∧ Single ⟨[Z],C,requireSpare,one⟩ ∧
    count (code requireSpare) = 1 ∧
    Solves ⟨[Z],C,requireSpare,one⟩ (root withSpare) ∧
    (∀ t : Tm [] Z, ¬ symbols t ⊆ []) := by
  refine ⟨rfl,⟨⟨Z,rfl,by decide⟩,rfl,by simp [requireSpare,symbols],
    by simp [OnceFive.Tests.one,symbols]⟩,rfl,conv_iff.mpr rfl,?_⟩
  intro t p
  exact (inhabited t p (by intro _ i; cases i)) (fun _ x => x)

end Matching.OnceSix.Tests
