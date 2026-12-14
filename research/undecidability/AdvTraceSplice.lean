import AdvTraceSplit

/-! Recomputing p at the current endpoint can only add a suffix
of old letters. This is the reason for using p id in both switches. -/
namespace Matching.Adversary.Trace

variable {J : Type}

def use (w : Word J) (s : Bits J) (e : Ops) (f : Base → Base) := emit s (insert f e) w

theorem splice {w u : Word J} (p : Fine w) (q : Fine u) (j : J) :
    ∃ t : Word J, Fine t ∧ ∀ s e x,
      let a := use w s e
      let h := fun y => emit s e u (a id y)
      (if s j then a h x else a (fun _ => h x) x) = emit s e t x := by
  by_cases m : has w 0
  · obtain ⟨l,r,k⟩ := first p 0 m
    let z := replaceLetters (fill .empty) w
    let y := Word.seq u z
    have b : Fine y := .seq q (p.replace _ (fill_fine .empty))
    let v := replaceLetters (fill .empty) l
    let a := Word.seq v y
    let tail := replaceLetters (fill y) r
    have g : Fine a := .seq (k.fine.replace _ (fill_fine .empty)) b
    have f : inside tail a := fun i h => Or.inr (reuse k.tail y i h |>.elim id Or.inr)
    refine ⟨_,.more j g f,?_⟩
    intro s e x
    have er (x) : emit s e z x = use w s e id x := emit_id _ _ _ _
    have ey : emit s e y = fun x => emit s e u (use w s e id x) := by
      funext t
      rw [show y = Word.seq u z from rfl,emit,er]
    have vq (d : Base → Base) (t : Base) :
        emit s (insert d e) l t = emit s e v t :=
      (ignore k.fresh _ _ _ id _).trans (emit_id _ _ _ _).symm
    dsimp only
    rw [← ey]
    cases h : s j with
    | false =>
      simp only [Bool.false_eq_true,if_false,emit,h]
      rw [← congrFun ey x]
      change emit s (insert (fun _ => emit s e y x) e) w x = emit s e a x
      rw [k.atRun,vq]
      rfl
    | true =>
      simp only [if_true,emit,h]
      change emit s (insert (emit s e y) e) w x = emit s e a (emit s e tail x)
      rw [k.atRun,vq]
      unfold tail a
      rw [emit_fill s e r y x]
      rfl
  · refine ⟨_,p.replace _ (fill_fine .empty),?_⟩
    intro s e x
    rw [emit_id]
    dsimp only [use]
    split <;> exact ignore m _ _ _ _ _

end Matching.Adversary.Trace
