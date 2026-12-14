import AdvQueueTrial

/-! Seven fixed interpretations, whatever the length of the script.
Optional additional observations use the same candidate. -/
namespace Matching.Adversary.Queue

open Trim
open Colours (tests Trial thenDo)
open Powers (fixes)

variable {S : Ty} {Γ : Ctx}

abbrev Test (S : Ty) := Tm [] (X S ⇒ A)

def test (z : Tm [] S) (r : Trial) : Test S :=
  .lam (.app (invoke (trial z r) (.var .vz)) (sub empty z))

theorem invokes (z : Tm [] S) (r : Trial) (v : Tm [] (X S)) :
    Conv (.app (test z r) v) (.app (invoke (trial z r) v) z) := by
  apply (Conv.beta _ _).trans
  rw [sub,invoke_sub,Powers.closed_sub]
  exact .refl _

def collect (v : Tm Γ (X S)) : List (Test S) → Tm Γ A
  | [] => I
  | p :: ps => thenDo (.app (sub empty p) v) (collect v ps)

theorem collect_sub (v : Tm Γ (X S)) (σ : Sub Γ []) (ps : List (Test S)) :
    sub σ (collect v ps) = collect (sub σ v) ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change thenDo (.app (sub σ (sub empty p)) (sub σ v)) (sub σ (collect v ps)) = _
    rw [Powers.closed_sub,ih,collect,empty_unique empty vars,sub_id]

theorem collect_fixes (v : Tm [] (X S)) (ps : List (Test S)) :
    fixes (collect v ps) ↔ ∀ p ∈ ps, fixes (.app p v) := by
  induction ps with
  | nil => exact ⟨fun _ _ h => (nomatch h),fun _ => ⟨conv_iff.mpr rfl,conv_iff.mpr rfl⟩⟩
  | cons p ps ih =>
    rw [collect,Colours.serial_test,ih,List.forall_mem_cons,empty_unique empty vars,sub_id]

def wrap (v : Tm Γ A) : Tm Γ o := consTest (.app v one) (consTest (.app v two) (.con 0))

def problem (z : Tm [] S) (extra : List (Test S)) : Problem :=
  ⟨[X S],o,wrap (collect (.var .vz) (tests.map (test z) ++ extra)),Powers.pair⟩

def solves (z : Tm [] S) (extra : List (Test S)) (v : Tm [] (X S)) :=
  Solves (problem z extra) (push v empty)

theorem packed (z : Tm [] S) (extra : List (Test S)) (v : Tm [] (X S)) :
    solves z extra v ↔ (∀ r ∈ tests, fixes (.app (invoke (trial z r) v) z)) ∧
      ∀ p ∈ extra, fixes (.app p v) := by
  let ps := tests.map (test z) ++ extra
  change Conv (wrap (sub (push v empty) (collect (.var .vz) ps))) Powers.pair ↔ _
  rw [collect_sub,sub,push,wrap,Powers.pair,cons_eq,cons_eq]
  have k (t : Tm [] A) :
      (Conv (.app t one) one ∧ Conv (.app t two) two ∧
        Conv (Tm.con (Γ := []) (a := o) 0) (.con 0)) ↔ fixes t :=
    ⟨fun ⟨a,b,_⟩ => ⟨a,b⟩,fun ⟨a,b⟩ => ⟨a,b,.refl _⟩⟩
  rw [k,collect_fixes]
  unfold ps
  rw [List.forall_mem_append,List.forall_mem_map]
  exact and_congr (forall_congr' fun r => forall_congr' fun _ =>
    Colours.respects (invokes _ _ _)) Iff.rfl

theorem verify (z : Tm [] S) (extra : List (Test S)) (w : Script 0) :
    solves z extra (program S w) ↔ healthy w ∧ ∀ p ∈ extra, fixes (.app p (program S w)) := by
  rw [packed]
  simp only [test_program,all_trials]

theorem fixed_iff (z : Tm [] S) (w : Script 0) :
    solves z [] (program S w) ↔ healthy w := by
  rw [verify]
  exact ⟨And.left,fun h => ⟨h,fun _ m => nomatch m⟩⟩

theorem impossible (t : Tm (Colours.Scope 0) Colours.P) (w : Script 0) (z : Tm [] S) :
    ¬ solves z [] (program S (.read t w)) := by
  intro h
  obtain ⟨j,_⟩ := Colours.choose_input t ((fixed_iff _ _).mp h).1
  exact Fin.elim0 j

end Matching.Adversary.Queue
