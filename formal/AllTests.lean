import DemandDecision
import Mixed

/-! Check once whether any finite root budget works. It suffices to
    give each component all its successful tests. -/
namespace Matching.Demand
open Visibility
variable {F : Frame} {a : Ty} {k : Nat} {P : Problem}

def probes (F : Frame) (a : Ty) (x : F.Value a) :=
  (paths F a).rows.filter fun p => (access F a).2 p && (see F a x p).isSome

theorem probes_iff (x : F.Value a) (p : Path F a) : p ∈ probes F a x ↔
    Test F a p ∧ ∃ c, see F a x p = some c := by
  simp only [probes,List.mem_filter,(paths F a).covers p,true_and,Bool.and_eq_true,Test,
    Option.isSome_iff_exists]

def maximum (P : Problem) :=
  let F := model P
  peak (P.unknowns.map fun a => (paths F a).rows.length * peak (F.pool.map heads))

theorem small (F : Frame) (a : Ty) (x : F.Value a) (p : Path F a) :
    size (see F a x p) ≤ peak (F.pool.map heads) := by
  induction a with
  | arr a b _ ih => exact ih _ p.2
  | atom i =>
    change size (F.read x p.val) ≤ _
    unfold Frame.read
    split
    · next h =>
      cases x ⟨p.val,h⟩ with
      | none => exact Nat.zero_le _
      | some c => exact le_peak (List.mem_map.mpr ⟨_,c.property,rfl⟩)
    · exact Nat.zero_le _

theorem total (F : Frame) (a : Ty) (x : F.Value a) (l : List (Path F a)) :
    costs (see F a x) l ≤ l.length * peak (F.pool.map heads) := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons p l ih =>
    rw [costs,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (small F a x p)

def full (P : Problem) (e : Env P) : Plan (model P) P.unknowns :=
  fun {a} i => probes (model P) a (e i)

theorem complete_list (e : Env P) (i : Var P.unknowns a) :
    Fits (model P) (maximum P) a (e i) (full P e i) := by
  refine ⟨fun p m => ((probes_iff _ _).mp m).1,fun p m => ((probes_iff _ _).mp m).2,?_⟩
  apply Nat.le_trans (total _ _ _ _)
  exact Nat.le_trans (Nat.mul_le_mul_right _ (List.length_filter_le _ _))
    (le_peak (List.mem_map.mpr ⟨a,i.mem,rfl⟩))

def sufficientTests (P : Problem) :=
  let F := model P
  let D := F.environments P.unknowns
  D.rows.all fun e =>
    !decide (read P e = some (nf P.rhs)) ||
      D.rows.all fun f => !agrees F e f (full P e) || decide (read P f = some (nf P.rhs))

theorem sufficientTests_iff (P : Problem) :
    sufficientTests P = true ↔ ∀ e : Env P, Success P e →
      ∀ f : Env P, Pass (model P) e f (full P e) → Success P f := by
  simp only [sufficientTests,every,Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff,
    ne_eq,decide_eq_true_eq,agrees_iff,Success]
  constructor
  · intro h e s f p
    exact ((h e).resolve_left (fun a => a s) f).resolve_left (fun a => a p)
  · intro h e
    by_cases s : read P e = some (nf P.rhs)
    · refine Or.inr (fun f => ?_)
      by_cases p : Pass (model P) e f (full P e)
      · exact Or.inr (h e s f p)
      · exact Or.inl p
    · exact Or.inl s

theorem enough (h : sufficientTests P = true) : guard P (maximum P) = true :=
  guard_iff.mpr fun e s =>
    ⟨full P e,fun i => complete_list e i,(sufficientTests_iff _).mp h e s⟩

theorem maximal (P : Problem) : sufficientTests P = true ↔ ∃ k, guard P k = true := by
  refine ⟨fun h => ⟨maximum P,enough h⟩,?_⟩
  rintro ⟨k,h⟩
  apply (sufficientTests_iff P).mpr
  intro e s f t
  obtain ⟨l,g,p⟩ := guard_iff.mp h e s
  apply p f
  intro a i x m
  exact t i x ((probes_iff _ _).mpr ⟨(g i).1 x m,(g i).2.1 x m⟩)

/-- Run the earlier type test first. Both checks can fail. -/
def accepts (P : Problem) := AtomPath.sorted P || sufficientTests P

def solve (P : Problem) :=
  if AtomPath.sorted P then AtomPath.solveSorted P else decideWith P (maximum P)

theorem solve_iff (h : accepts P = true) : solve P = true ↔ Solvable P := by
  unfold solve
  split
  · next s => exact AtomPath.solveSorted_iff s
  · next s => exact decision (enough ((Bool.or_eq_true _ _ |>.mp h).resolve_left s))

def check? (P : Problem) := if accepts P then some (solve P) else none

theorem checked {b : Bool} (h : check? P = some b) : b = true ↔ Solvable P := by
  unfold check? at h
  split at h
  · next p => cases h; exact solve_iff p
  · cases h

end Matching.Demand
