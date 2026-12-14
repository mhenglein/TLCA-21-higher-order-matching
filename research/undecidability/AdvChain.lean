import AdvFactor

/-! One composite, two fixed tests, any finite list of arbitrary slots.
Their numbers of inputs may differ. -/
namespace Matching.Adversary.Powers

open Trim

def copies : {n : Nat} → Ren (vector n) [C]
  | _+1, _, .vz => .vz
  | n+1, _, .vs j => copies (n := n) j

def diagonal {n : Nat} (t : Tm (vector n) C) : Tm [] A := .lam (ren copies t)

theorem copies_eq {n : Nat} (m : Nat) {a : Ty} (i : Var (vector n) a) :
    single (numeral (Γ := []) (m+1)) (copies i) =
      actual (n := n) (fun _ => m) i := by
  induction n with
  | zero => cases i
  | succ n ih =>
    cases i with
    | vz => rfl
    | vs j => exact ih j

theorem diagonal_app {n : Nat} (t : Tm (vector n) C) (m : Nat) :
    Conv (.app (diagonal t) (numeral (m+1))) (sub (actual (fun _ => m)) t) := by
  apply (Conv.beta _ _).trans
  rw [sub_ren]
  exact sub_congr t _ _ (fun i => by rw [copies_eq]; exact .refl _)

def compose (e s : Tm [] A) : Tm [] A :=
  .lam (.app (sub empty e) (.app (sub empty s) (.var .vz)))

theorem closed_sub {Γ : Ctx} {a : Ty} (t : Tm [] a) (σ : Sub Γ []) :
    sub σ (sub empty t) = t := by
  rw [sub_sub,empty_unique (fun i => sub σ (empty i)) vars,sub_id]

theorem compose_app (e s : Tm [] A) (t : Tm [] C) :
    Conv (.app (compose e s) t) (.app e (.app s t)) := by
  apply (Conv.beta _ _).trans
  rw [sub,sub,closed_sub,closed_sub]
  exact .refl _

theorem compose_fixes (e s : Tm [] A) : fixes (compose e s) ↔ fixes e ∧ fixes s := by
  rw [← factors_fix]
  exact ⟨fun h => ⟨(compose_app _ _ _).symm.trans h.1,(compose_app _ _ _).symm.trans h.2⟩,
    fun h => ⟨(compose_app _ _ _).trans h.1,(compose_app _ _ _).trans h.2⟩⟩

structure Slot where
  {arity : Nat}
  body : Tm (vector arity) C

def Slot.selects (s : Slot) :=
  ∃ i : Fin s.arity, ∀ x, Conv (sub (actual x) s.body) (numeral (x i + 1))

theorem slot_iff (s : Slot) : fixes (diagonal s.body) ↔ s.selects := by
  rw [Slot.selects,← calibrated]
  have p := diagonal_app s.body 0
  have q := diagonal_app s.body 1
  exact ⟨fun h => ⟨p.symm.trans h.1,q.symm.trans h.2⟩,
    fun h => ⟨p.trans h.1,q.trans h.2⟩⟩

def chain : List Slot → Tm [] A
  | [] => I
  | s :: ss => compose (diagonal s.body) (chain ss)

/-- There is one selected index for each slot, valid on every positive
input tuple at that slot. The slot need never be tested separately. -/
theorem two_tests (ss : List Slot) :
    fixes (chain ss) ↔ ∀ s ∈ ss, s.selects := by
  induction ss with
  | nil =>
    exact ⟨fun _ _ h => (nomatch h),fun _ => ⟨conv_iff.mpr rfl,conv_iff.mpr rfl⟩⟩
  | cons s ss ih => simp only [chain,compose_fixes,slot_iff,ih,List.forall_mem_cons]

def pack (t : Tm [] A) : Tm [] o :=
  consTest (.app t one) (consTest (.app t two) (.con 0))

def pair : Tm [] o := consTest one (consTest two (.con 0))

theorem single_equation (ss : List Slot) :
    Conv (pack (chain ss)) pair ↔ ∀ s ∈ ss, s.selects := by
  rw [← two_tests,pack,pair,cons_eq,cons_eq,fixes]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,.refl _⟩⟩

end Matching.Adversary.Powers
