import CallbackChoice
import Fourth

/-! A long term selects one path and offers n strictly cheaper
single edits. The path pays for all its enclosing function variables,
apart from the leading block at its own type. -/
namespace Matching.Callback

open Ground (expense)
open CompleteHead (Clean)

abbrev fees := countFunctions (fun _ => 0)
abbrev blockFee := Visibility.arity fees
def cap (P : Problem) := Visibility.largest P fees

def Limited (M : Nat) : Ty → Prop
  | .atom _ => True
  | a ⇒ b => blockFee a ≤ M ∧ Limited M a ∧ Limited M b

def InRange (M : Nat) (Γ : Ctx) := ∀ a ∈ Γ, Limited M a
def Symbols (M : Nat) (A : Sig) := ∀ a j, Allowed A a j → Limited M a

def Path (A : Sig) (M : Nat) (B : Labels Γ) (t : Tm Γ a) :=
  ∃ n, ∃ X : Batch Γ a, Edits A B true n t X ∧ Sound B n X ∧ expense t ≤ n*M + blockFee a

variable {Γ : Ctx} {P : Problem} {M i m : Nat} {a b : Ty} {A : Sig} {B : Labels Γ} {t : Tm Γ a}

theorem Path.clean (p : Path A M B t) : Clean A true t := by
  obtain ⟨_,_,h,_⟩ := p
  exact h.original

theorem cap_piece (p : a ∈ P.palette) : blockFee a ≤ cap P :=
  Visibility.weight_le fees p

theorem piece_limited (p : a ∈ P.palette) : Limited (cap P) a := by
  induction a with
  | atom => trivial
  | arr _ _ ih iu =>
    obtain ⟨h,g⟩ := palette_closed p
    exact ⟨cap_piece h,ih h,iu g⟩

theorem symbol_limited (P : Problem) : Symbols (cap P) P.alphabet := by
  intro a j h
  rcases h with t | ⟨_,rfl,_⟩
  · exact piece_limited (List.mem_flatMap.mpr
      ⟨a,List.mem_append_right _ (List.mem_map.mpr ⟨(a,j),t,rfl⟩),a.mem_pieces⟩)
  · trivial

theorem gate_limited (M i m : Nat) : Limited M (G i m) := by
  induction m with
  | zero => trivial
  | succ m ih => exact ⟨Nat.zero_le _,trivial,ih⟩

theorem gate_order (i m : Nat) : (G i m).order ≤ 3 := by
  induction m with
  | zero => exact Nat.le_add_right 1 2
  | succ m ih => exact Nat.max_le.mpr ⟨Nat.le_succ 2,ih⟩

theorem range_cons (h : InRange M Γ) (p : Limited M a) : InRange M (a :: Γ) :=
  fun _ u => (List.mem_cons.mp u).elim (fun e => e.symm ▸ p) (h _)

theorem Path.small (p : Path A M B t) (h : a.order ≤ 2) :
    ∃ n, ∃ X : Batch Γ a, Edits A B true n t X ∧
      (∀ d (e : Env Γ), Input B d e → Strong (List.range n) a d (readings e X)) ∧
      expense t ≤ n*M := by
  obtain ⟨n,X,q,s,l⟩ := p
  rw [show blockFee a = 0 from free_second a h,Nat.add_zero] at l
  exact ⟨_,_,q,fun d e u => ((s d e u).1 (Nat.le_succ_of_le h)).low h,l⟩

end Matching.Callback
