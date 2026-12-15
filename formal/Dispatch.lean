import Fan
import Family
import Cycle

/-! One-atom inputs at unbounded order. The same theorem also covers
    every target for the left side used in the two width families. -/
namespace Matching.Demand
open Examples Counting Visibility

theorem tester_valid (F : Frame) (r : Nat) :
    Valid F H (F.denote (tester (Γ := []) r)) := by
  have h (i : Nat) : Valid F D (F.interp D i) := (views F _).2 _
  exact fork (i := 0) (a := R) r _ _ (call (a := D) _ (h 3)) (call (a := D) _ (h 4))

theorem shared_left (t : Tm [] A) :
    guard (single left t) (heads (nf t)) = true := by
  apply single_guard
  exact fork (i := 0) (a := Y) 5 _ _ (call (a := H) _ (tester_valid _ 1))
    (call (a := H) _ (tester_valid _ 2))

theorem family_width (n : Nat) :
    n+1 ≤ widthLimit (Recall.instanceAt n) (heads (nf (Recall.target n))) := by
  exact ((Recall.family n).2.2.2.2 _).mp (sufficient
    (P := Recall.instanceAt n) (guard_iff.mp (shared_left (Recall.target n)))
    ⟨_,Recall.success n⟩)

namespace Dispatch
def level : Nat → Ty
  | 0 => A
  | n+1 => level n ⇒ A

abbrev Feed (a : Ty) := (a ⇒ A) ⇒ A
abbrev Want (a : Ty) := Feed a ⇒ A

def send (a : Ty) (i : Nat) : Tm Γ (Feed a) :=
  .lam (.app (.var .vz) (.con i))

def lhs (a : Ty) : Tm [Want a] A :=
  .app (.app (.con 5 : Tm _ Binary) (.app (.var .vz) (send a 1)))
    (.app (.var .vz) (send a 2))

def task (n : Nat) (t : Tm [] A) := single (lhs (level (n+1))) t

theorem covers_all (a : Ty) (t : Tm [] A) :
    guard (single (lhs a) t) (heads (nf t)) = true := by
  apply single_guard
  let F := frame t
  have h (i : Nat) : Valid F (Feed a) (F.denote (send (Γ := []) a i)) :=
    call (a := a) (i := 0) (F.interp a i) ((views F _).2 _)
  exact fork (i := 0) (a := Want a) 5 _ _ (call (a := Feed a) _ (h 1))
    (call (a := Feed a) _ (h 2))

theorem order (n : Nat) : (level n).order = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [level,Ty.order,ih,A]

theorem higher (n : Nat) (t : Tm [] A) :
    (Want (level (n+1))).order = n+5 ∧ AtomPath.sorted (task n t) = false ∧
    (decideWith (task n t) (heads (nf t)) = true ↔ Solvable (task n t)) := by
  refine ⟨?_,?_,decision (covers_all _ t)⟩
  · simp only [Ty.order,order]; omega
  · change (AtomPath.passes true (Want (level (n+1))) && true) = false
    have bad : decide ((level (n+1) ⇒ A).order ≤ 2) = false := by
      simp only [Ty.order,order]
      exact decide_eq_false (by omega)
    simp only [AtomPath.passes,bad,Ty.result,A,ne_eq,not_true_eq_false,
      decide_false,Bool.or_self,Bool.false_and]

def yes (n : Nat) : Tm [] A :=
  .app (.app (.con 5 : Tm _ Binary) (.app (.con 1 : Tm _ (level n ⇒ A)) (.con 3)))
    (.app (.con 2 : Tm _ (level n ⇒ A)) (.con 3))

def no : Tm [] A := .app (.app (.con 5 : Tm _ Binary) (.con 6)) (.con 7)

theorem hit (n : Nat) : Solvable (task n (yes n)) := by
  let u : Tm [] (Want (level n ⇒ A)) :=
    .lam (.app (.var .vz) (.lam (.app (.var .vz) (.con 3))))
  exact ⟨push u empty,conv_iff.mpr rfl⟩

theorem miss (n : Nat) : ¬ Solvable (task n no) := by
  rintro ⟨σ,e⟩
  let a := level (n+1)
  let K : Sig := [(Binary,5),(A,6),(A,7)]
  have outside (r : Nat) (h : r = 1 ∨ r = 2) : (a,r) ∉ K := by
    rcases h with rfl | rfl <;> simp [K]
  have q := e.trimmed K
  change Conv (trim K (sub σ (lhs a))) (trim K no) at q
  erw [trim_sub (lhs a) σ] at q
  have inside : symbols no ⊆ K := fun _ m => m
  rw [trim_fix inside] at q
  have p : (Binary,5) ∈ K := List.mem_cons_self
  simp only [lhs,send,trim,ite_eq_left p,ite_eq_right (outside 1 (Or.inl rfl)),
    ite_eq_right (outside 2 (Or.inr rfl)),sub] at q
  have z := q.same_nf
  let u : Tm [] (Want a) := trim K (σ .vz)
  let v : Tm [] (Feed a) := .lam (.app (.var .vz) (spare _ a))
  let c := nf (.app u v)
  change binary 5 c c = binary 5 (.con 6) (.con 7) at z
  have eq := (Code.app.inj z).2.2
  have neq := (Code.app.inj (Code.app.inj z).2.1).2.2
  cases neq.symm.trans eq

end Dispatch
end Matching.Demand
