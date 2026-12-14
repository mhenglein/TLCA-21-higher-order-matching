import SelectorUseExamples
import Family

namespace Matching.SelectorUse

open Matching.Examples Counting Recall

theorem signal (b : Bits) (j : Nat) (y : Var (stack j) D) :
    input b j y = rigid D (tag b y.level) := by
  induction j with
  | zero => cases y with | vs i => cases i
  | succ j ih =>
    cases y with
    | vs x => exact ih _
    | vz =>
      change rigid D (tag b (j+1)) = rigid D (tag b (stack j).length)
      rw [Recall.length]

theorem stop (j : Nat) (u : Tm (stack j) A) (l : Long u)
    (w : read (input off j) u = .con 0) : u = .con 0 := by
  rcases split_long l with ⟨_,_,p⟩|⟨x,_,rfl⟩|⟨y,v,_,rfl⟩
  · exact const_only p w
  · rw [main_read _ _ _ (main off j)] at w
    cases w
  · rw [other_read _ _ _ (aux_key _ y)] at w
    cases w

theorem base_word (j : Nat) (u : Tm (stack j) A) (l : Long u)
    (w : ∀ b, read (input b j) u = word b 0) :
    u = .app (.var (mainVar j)) (.lam (.con 0)) := by
  rcases split_long l with ⟨_,_,p⟩|⟨x,h,rfl⟩|⟨y,v,_,rfl⟩
  · have e := (const_root p (input off j)).trans (const_root p (input on j)).symm
    rw [w,w] at e
    change Code.con 1 = .con 2 at e
    cases e
  · cases h with
    | lam h =>
      rename_i t
      have q := (main_read _ _ _ (main off j) (.lam t)).symm.trans (w off)
      have e : read (input off (j+1)) t = .con 0 := (Code.app.inj (Code.app.inj q).2.1).2.2
      rw [stop _ _ h e]
      rfl
  · have e := (other_read _ _ _ (aux_key j y) v).symm.trans (w off)
    cases e

theorem decode (m j : Nat) (u : Tm (stack j) A) (l : Long u)
    (w : ∀ b, read (input b j) u = word b (m+1)) :
    ∃ y : Var (stack j) D, y.level = m+1 ∧
      ∃ v, Long v ∧ u = .app (.var y) v ∧ ∀ b, read (input b j) v = word b m := by
  let c : Bits := fun i => decide (i = m+1)
  rcases split_long l with ⟨_,_,p⟩|⟨x,_,rfl⟩|⟨y,v,h,rfl⟩
  · have e := (const_root p (input off j)).trans (const_root p (input c j)).symm
    rw [w,w] at e
    change Code.con 3 = .con (tag c (m+1)) at e
    simp [tag,c] at e
  · have e := (main_read _ _ _ (main off j) x).symm.trans (w off)
    cases e
  · have e (b : Bits) := (other_read _ _ _ (signal b j y) v).symm.trans (w b)
    refine ⟨y,?_,v,h,rfl,fun b => (Code.app.inj (e b)).2.2⟩
    have r : tag c y.level = tag c (m+1) := Code.con.inj (Code.app.inj (e c)).2.1
    unfold tag c at r
    by_cases k : y.level = m+1
    · exact k
    · simp [k] at r

end Matching.SelectorUse
