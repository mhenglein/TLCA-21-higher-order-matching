import CallSupport
import Whole

/-! Exact equivalence and stopping obligation for answers with bounded
    permissions. The budget depends on the normal input and target only. -/

namespace Matching.Permissions
open Visibility

variable {P : Problem} {σ : Candidate P} {v : Tm P.unknowns P.result}
  {n : Nat} {xs : List Tag} {m : Mask}

def budget (P : Problem) := cost (nf P.lhs) * heads (nf P.rhs)
def enabled (xs : List Tag) : Mask := fun x => decide (x ∈ xs)
def except (x : Tag) : Mask := fun y => decide (y ≠ x)
def Normal (P : Problem) (v : Tm P.unknowns P.result) :=
  Conv P.lhs v ∧ Long v ∧ code v = nf P.lhs
def LongAnswers (P : Problem) (σ : Candidate P) :=
  ∀ {a} (x : Var P.unknowns a), Long (σ x)

def Hits (P : Problem) (v : Tm P.unknowns P.result) (σ : Candidate P) (m : Mask) :=
  run (high (nf P.rhs)) v σ m = nf P.rhs

theorem normal (P : Problem) : ∃ v, Normal P v := normal_exists _

theorem support (h : Normal P v) (l : LongAnswers P σ) (s : Solves P σ) :
    ∃ xs : List Tag, xs.length ≤ budget P ∧ ∀ m, Hits P v σ m ↔ Covers m xs := by
  obtain ⟨e,f,q⟩ := h
  have eq : nf (sub σ v) = nf P.rhs := ((e.symm.subst σ).trans s).same_nf
  obtain ⟨xs,d,r⟩ := controlled (high (nf P.rhs)) v f σ l
  rw [eq,q] at d
  rw [eq] at r
  refine ⟨xs,d,fun m => ⟨?_,(r m).2.1⟩⟩
  intro g
  exact (r m).2.2 (Nat.le_of_eq (congrArg high g))

theorem sound (h : Normal P v) (l : LongAnswers P σ) (w : Hits P v σ m) :
    Solves P σ := by
  obtain ⟨e,f,_⟩ := h
  obtain ⟨_,_,r⟩ := controlled (high (nf P.rhs)) v f σ l
  obtain ⟨_,d,g⟩ := r m
  have eq := d (g (Nat.le_of_eq (congrArg high w)))
  exact (e.subst σ).trans (conv_iff.mpr (eq.symm.trans w))

theorem on_iff (ys : List Tag) : Covers (enabled ys) xs ↔ xs ⊆ ys := by
  simp only [Covers,enabled,decide_eq_true_eq]
  exact ⟨fun p _ h => p _ h,fun p _ h => p h⟩

theorem except_iff (x : Tag) : Covers (except x) xs ↔ x ∉ xs := by
  simp only [Covers,except,decide_eq_true_eq]
  exact ⟨fun p h => p _ h rfl,fun p _ h r => p (r ▸ h)⟩

/-- The tags whose individual removal fails are exactly the ones
    needed together. No other combination of removals can fail. -/
theorem essential (h : Normal P v) (l : LongAnswers P σ) (s : Solves P σ) :
    ∃ xs : List Tag, xs.length ≤ budget P ∧
      (∀ x, ¬ Hits P v σ (except x) ↔ x ∈ xs) ∧
      ∀ ys, Hits P v σ (enabled ys) ↔ xs ⊆ ys := by
  obtain ⟨xs,d,w⟩ := support h l s
  refine ⟨xs,d,?_,fun ys => (w _).trans (on_iff ys)⟩
  intro x
  rw [w,except_iff]
  exact ⟨Decidable.byContradiction,fun h p => p h⟩

def Limited (P : Problem) (σ : Candidate P) :=
  LongAnswers P σ ∧ ∃ v, Normal P v ∧
    ∃ xs : List Tag, xs.length ≤ budget P ∧ Hits P v σ (enabled xs)

theorem limited_iff (l : LongAnswers P σ) : Limited P σ ↔ Solves P σ := by
  constructor
  · rintro ⟨_,_,h,_,_,w⟩
    exact sound h l w
  · intro s
    obtain ⟨v,h⟩ := normal P
    obtain ⟨xs,d,w⟩ := support h l s
    exact ⟨l,v,h,xs,d,(w _).mpr ((on_iff xs).mpr (fun _ p => p))⟩

theorem exists_iff (P : Problem) : Solvable P ↔ ∃ σ, Limited P σ := by
  constructor
  · intro s
    obtain ⟨_,r⟩ := (eventually P).mp s
    obtain ⟨σ,e,q⟩ := search_iff.mp r
    exact ⟨σ,(limited_iff (fun x => (q x).1)).mpr e⟩
  · rintro ⟨σ,s⟩
    exact ⟨σ,(limited_iff s.1).mp s⟩

def Narrow (P : Problem) (n : Nat) :=
  ∃ σ, Limited P σ ∧ Live.AllLong σ n

theorem exact (P : Problem) (n : Nat) : Live.solve P n = true ↔ Narrow P n := by
  rw [Live.exact_width]
  exact ⟨fun ⟨σ,s,h⟩ => ⟨σ,(limited_iff (fun x => (h x).1)).mpr s,h⟩,
    fun ⟨σ,s,h⟩ => ⟨σ,(limited_iff s.1).mp s,h⟩⟩

/-- It remains to compress the unbounded calls between permitted
    heads. No assumption about that step enters the support bound. -/
theorem decision (f : Problem → Nat)
    (compress : ∀ P, (∃ σ, Limited P σ) → Narrow P (f P)) (P : Problem) :
    Live.solve P (f P) = true ↔ Solvable P := by
  rw [exact,exists_iff]
  exact ⟨fun ⟨σ,s,_⟩ => ⟨σ,s⟩,compress P⟩

end Matching.Permissions
