import Packing

/-!
The remaining pointwise implication and its exact connection to
termination. No proof of this implication for all inputs is assumed.
-/
namespace Matching.LimitTest

open Rows OneWorld

variable {P : Problem}

/-- A fixed tuple must pass every valid finite relation. -/
def Universal (P : Problem) (e : Assignment (frame P.rhs).Base P.unknowns) :=
  ∀ k, ∀ S : Seed (frame P.rhs) k, valid S P = true → admits P S P.unknowns e = true

theorem universal_iff (e : Assignment (frame P.rhs).Base P.unknowns) :
    Universal P e ↔ ∀ b, ∀ hb : 1 ≤ b, Retains P hb e := by
  constructor
  · intro h b hb a x
    obtain ⟨k,⟨L⟩⟩ := Packing.layout P b
    have ok := Packing.valid_seed L
    have hx := (admits_iff ok e).mp (h k _ ok) x ()
    have ha : a ∈ P.palette := List.mem_flatMap.mpr
      ⟨a,List.mem_append_left _ x.mem,a.mem_pieces⟩
    let w : Packing.Block P b := ⟨root _ hb,fun g => False.elim g⟩
    exact (Packing.lifted L a ha (fun _ => e x)).mp ((lift_iff ok _ _).mpr hx) w
  · intro h k S ok
    refine (admits_iff ok e).mpr ?_
    intro a x t
    exact invariant.mp (h _ (Nat.succ_pos k) x) (system ok) (respects ok) t

theorem fixed {X : Type} (l : List X) (R : Nat → X → Prop)
    (dec : ∀ n m, n ≤ m → ∀ x, R m x → R n x)
    (all : ∀ n, ∃ x ∈ l, R n x) : ∃ x ∈ l, ∀ n, R n x := by
  classical
  induction l with
  | nil => obtain ⟨x,g,_⟩ := all 0; cases g
  | cons x l ih =>
    by_cases p : ∃ n, ¬ R n x
    · obtain ⟨n,hn⟩ := p
      have rest (m) : ∃ y ∈ l, R m y := by
        obtain ⟨y,hy,r⟩ := all (max m n)
        rcases List.mem_cons.mp hy with e | g
        · subst y
          exact (hn (dec _ _ (Nat.le_max_right _ _) _ r)).elim
        · exact ⟨y,g,dec _ _ (Nat.le_max_left _ _) _ r⟩
      obtain ⟨y,hy,r⟩ := ih rest
      exact ⟨y,List.mem_cons_of_mem _ hy,r⟩
    · exact ⟨x,List.mem_cons_self,fun n => Classical.byContradiction fun g => p ⟨n,g⟩⟩

theorem one_tuple (P : Problem) :
    (∀ b, ∀ hb : 1 ≤ b, ∃ e : Assignment (frame P.rhs).Base P.unknowns,
      Reads P e ∧ Retains P hb e) ↔
    ∃ e : Assignment (frame P.rhs).Base P.unknowns, Reads P e ∧ Universal P e := by
  constructor
  · intro h
    let T := (frame P.rhs).environments P.unknowns
    let R := fun (n : Nat) (e : Assignment (frame P.rhs).Base P.unknowns) =>
      Reads P e ∧ Retains P (Nat.succ_pos n) e
    have dec : ∀ n m, n ≤ m → ∀ e, R m e → R n e := by
      intro n m le e p
      exact ⟨p.1,fun x => decrease (Nat.succ_le_succ le) (p.2 x)⟩
    have each (n) : ∃ e ∈ T.rows, R n e := by
      obtain ⟨e,r⟩ := h _ (Nat.succ_pos n)
      exact ⟨@e,T.covers _,r⟩
    obtain ⟨e,_,p⟩ := fixed T.rows R dec each
    refine ⟨@e,(p 0).1,(universal_iff _).mpr ?_⟩
    intro b hb x y
    exact decrease (Nat.le_succ b) ((p b).2 y)
  · rintro ⟨e,r,h⟩ b hb
    exact ⟨@e,r,(universal_iff e).mp h b hb⟩

def Suffices (P : Problem) :=
  ∀ e : Assignment (frame P.rhs).Base P.unknowns, Reads P e → Universal P e → Solvable P

theorem exact_condition (P : Problem) :
    (∃ k r, stage P k = some r) ↔ Suffices P := by
  rw [Packing.stop_at_some_stage,one_tuple]
  exact ⟨fun h e r p => h ⟨@e,r,p⟩,fun h ⟨e,r,p⟩ => h e r p⟩

/-- Used only in proofs and the termination measure, never at run time. -/
noncomputable def last (h : Suffices P) := Classical.choose ((exact_condition P).mpr h)

theorem advance (h : Suffices P) {n : Nat}
    (le : n ≤ last h) (e : stage P n = none) : n < last h := by
  apply Nat.lt_of_le_of_ne le
  intro g
  rw [g] at e
  obtain ⟨r,hr⟩ := Classical.choose_spec ((exact_condition P).mpr h)
  have bad := e.symm.trans hr
  cases bad

def loop (P : Problem) (h : Suffices P) (n : Nat) (le : n ≤ last h) :
    {r : Bool // r = true ↔ Solvable P} :=
  match e : stage P n with
  | some r => ⟨r,verdict e⟩
  | none => loop P h (n+1) (advance h le e)
termination_by last h - n
decreasing_by
  have lt := advance h le e
  omega

def solve (P : Problem) (h : Suffices P) : Bool := (loop P h 0 (Nat.zero_le _)).val

theorem correct (h : Suffices P) : solve P h = true ↔ Solvable P :=
  (loop P h 0 (Nat.zero_le _)).property

end Matching.LimitTest
