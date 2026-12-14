import FixedDichotomy

/-! The one-equation corollary uses the original Problem and Scan.bits
directly. In particular no extra pairing or list encoding is needed. -/
namespace Matching.Fixed.Forest

open Scan (O D P One)
open Adversary.Trim (C one)
open HOM.PCP (Input Solution)
variable {Γ Δ : Ctx} {S T : Ty}
open Scan (ty term)
open HOM.BinarySyntax (Shape)
open HOM.Computability (Effective eff_const eff_congr)
open HOM.Computability.Printing (Bits bitsCode emit node emit_node eff_node eff_app)
open HOM.Computability.Alphabet (inputCode)
open MachineDiagonal (Program)

def task (w : Pattern) (p : Input) : Problem :=
  ⟨[U p],O,build (Q p) w,ground (out w)⟩

def Restricted (t : Goal) (r : Problem) :=
  (∃ s, r.unknowns = [s] ∧ One s ∧ s.order = 5) ∧ r.result = O ∧
    HEq r.rhs (ground t) ∧ ∀ K, Uses K (ground t) → Uses K r.lhs

theorem task_restricted (w : Pattern) (p : Input) : Restricted (out w) (task w p) :=
  ⟨⟨_,rfl,new_ok _,new_order _⟩,rfl,HEq.rfl,build_uses p w⟩

theorem task_bits (w : Pattern) :
    Effective inputCode bitsCode (fun p => Scan.bits (task w p)) :=
  Print.packed (t := fun p => build (Q p) w) (ground (out w)) (build_bits w)

theorem task_reduction (w : Pattern) (h : ∀ z, Need z w) (p : Input) :
    Solution p ↔ Solvable (task w p) := by
  have k : Covers [w] := fun z => ⟨w,.head _,h z⟩
  rw [hard_reduction [w] k]
  change (∃ σ : Sub [U p] [], ∀ r ∈ [hardRow p w],
    Conv (sub σ r.1) (ground r.2)) ↔ _
  simp only [List.forall_mem_singleton]
  rfl

theorem hard_target (t : Goal) (h : ¬ Small t) (d : Program) :
    ¬ ∀ r, Restricted t r → Scan.Answers d r := by
  obtain ⟨w,rfl,k⟩ := both_slots t h
  exact fun a => no_machine (task_bits w) (task_reduction w k) d (fun p => a _ (task_restricted w p))

theorem classify_single (t : Goal) :
    (Small t ∧ ∀ s (l : Tm [s] O), Uses alphabet l →
      (guess l t = true ↔ Solvable ⟨[s],O,l,ground t⟩)) ∨
    (¬ Small t ∧ ∀ d : Program, ¬ ∀ r, Restricted t r → Scan.Answers d r) := by
  by_cases e : Small t
  · exact Or.inl ⟨e,fun _ l k => guess_iff l k t e⟩
  · exact Or.inr ⟨e,hard_target t e⟩

theorem one_fork (s : Ty) (l : Tm [s] O) (k : Uses alphabet l) :
    Solvable ⟨[s],O,l,Scan.pair base base⟩ ↔
      Conv (sub (attempt s (.p .a .a)) l) (Scan.pair base base) ∨
      Conv (sub (attempt s .a) l) (Scan.pair base base) := by
  have h := (guess_iff l k _ fork_small).symm
  simp [guess,subs,check_iff] at h
  exact h

theorem branch_above_unary (d : Program) :
    ¬ ∀ r, Restricted (.p .a (.c .a)) r → Scan.Answers d r :=
  hard_target _ (by simp [Small]) d

theorem two_forks (d : Program) :
    ¬ ∀ r, Restricted (.p .a (.p .a .a)) r → Scan.Answers d r :=
  hard_target _ (by simp [Small]) d

end Matching.Fixed.Forest
