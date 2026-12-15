import FixedBranchTests

/-! # Reading positive instances

The guard on the payment query is inside its first branch. To see
why this succeeds, re-enter the same callback at each physical
site. This is the payment argument of Tsukada's RingPaid. -/
namespace HOM.Unary
open GroundConversion TypedSpines
variable {g : List Ty} {t : Ty} {L I : Type}

def table (L : Type) (q : Guard) (z : Nat) : Columns L :=
  ⟨ev q.root emptyEnv accept,fun _ => applyAlloc (ev q.alloc emptyEnv),
    applyReader (ev q.rd emptyEnv accept z)⟩

variable [DecidableEq I]

theorem fixed (b : FourOrder I L) (col : Columns L) (slots : RawSlots)
    (p : Places col col.root (fun _ _ => slots)) :
    run col b.label b.words b.physical col.root (fun _ _ => id) =
      col.reader col.root (fun w => compose (b.words w) (fun _ => slots w)) := by
  obtain ⟨f,h⟩ := install col b.label b.words b.physical b.distinct _ _ _ p
  rw [h.result]
  apply congrArg
  funext w z
  apply compose_congr
  intro i hi
  rw [h.site i ((word_mem b w i).1 hi)]

def runGuard (b : FourOrder I L) (q : Guard) (z : Nat) :=
  run (table L q z) b.label b.words b.physical (table L q z).root (fun _ _ => id)

open Base

theorem paid_guard (b : FourOrder I L) : runGuard b .paid 0 = 1 := by
  let col := table L .paid 0
  have place (q : Branch) : Places col (proj q) (fun _ => paidSlots) := by
    intro l cb; cases q <;> rfl
  obtain ⟨f,h⟩ := outer b col (proj .zero) _ (place .zero)
  have idle (j) (hj : j ∈ b.physical) : f j .v = id := by rw [h.site j hj]; rfl
  have fire (x) (hx : x ∈ b.physical) : f x .o = id := by
    funext n
    rw [h.site x hx]
    change resumeAt b col f x (proj .one) _ = n
    obtain ⟨g,t⟩ := reenter b col f x hx (proj .one) (four (stay 0) (stay n) (stay 0) (stay 0))
      _ (place .one)
    rw [t.result]
    change readWords b g .v 0 = n
    rw [t.read_deposit hx .v n rfl idle (by intros; rfl)]
  change run col _ _ _ (proj .zero) _ = 1
  rw [h.result]
  change accept (readWords b f .o) = 1
  rw [read_identity _ _ _ fire]
  rfl

theorem run_guard (b : FourOrder I L) (q : Guard) :
    ev q.shell emptyEnv accept (runGuard b q) = 1 := by
  let z := four (stay 0) (stay 0) (stay 0) (stay 0)
  cases q with
  | zero =>
    have a : runGuard b .zero 2 = 2 := by
      unfold runGuard
      rw [fixed b _ z (by intro l cb; rfl)]
      rfl
    exact ite_eq_left a
  | mark =>
    change runGuard b .mark 0 = 1
    unfold runGuard
    rw [fixed b _ z (by intro l cb; rfl)]
    rfl
  | ret i =>
    change runGuard b (.ret i) 0 = 1
    unfold runGuard
    rw [fixed b _ z (by intro l cb; rfl)]
    cases i <;> rfl
  | scrub =>
    change runGuard b .scrub 0 = 1
    unfold runGuard
    rw [fixed b _ (four id id id id) (by intro l cb; rfl)]
    change accept (fun n => compose _ (fun _ => id) (compose _ (fun _ => id)
      (compose _ (fun _ => id) (compose _ (fun _ => id) n)))) = 1
    simp only [all_id]
    rfl
  | wrap i =>
    change runGuard b (.wrap i) 0 = 1
    unfold runGuard
    rw [fixed b _ (four id (stay 0) (stay 0) (stay 0)) (by intro l cb; cases i <;> rfl)]
    change accept (compose _ (fun _ => id)) = 1
    exact ite_eq_left (all_id _ _)
  | paid => exact paid_guard b

variable [DecidableEq L]

theorem pass_model (ls : List L) (all : ∀ l, l ∈ ls) (b : BiOrder I L) :
    Pass ls (model ls all b) accept := by
  refine (pass_iff ..).mpr ⟨?_,depth_model ls all b⟩
  intro q
  unfold trial
  simp only [test_model]
  exact run_guard b.four q

end HOM.Unary
