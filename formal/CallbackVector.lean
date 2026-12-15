import CallbackPrice

namespace Matching.Callback

open CompleteHead (Clean charge cmp_ap cmp_charge)

def vary (v : Vec m α) (j : Fin m) (x : α) : Vec m α :=
  fun p => if p = j then x else v p

variable {α : Type} {Γ : Ctx} {a b : Ty} {m n i : Nat} {B : Labels Γ} {A : Sig}
  {f u : Tm Γ (Iter a b m)} {w : Vec m (Tm Γ a)} {F : Batch Γ (Iter a b m)}
  {j : Fin m} {X : Batch Γ a}

theorem vary_at (v : Vec m α) (j : Fin m) (x : α) : vary v j x j = x := ite_eq_left rfl

theorem vary_off (v : Vec m α) (x : α) {p : Fin m} (q : p ≠ j) :
    vary v j x p = v p := ite_eq_right q

theorem vary_same (v : Vec m α) (j : Fin m) : vary v j (v j) = v := by
  funext p
  by_cases h : p = j
  · subst p; exact vary_at _ _ _
  · exact vary_off _ _ h

theorem Drop.applyAll (p : Drop B u f) (w : Vec m (Tm Γ a)) :
    Drop B (feed u w) (feed f w) := by
  induction m with
  | zero => exact p
  | succ m ih =>
    apply ih (u := .app u (w 0)) (f := .app f (w 0)) (w := fun k => w k.succ)
    exact fun _ _ h => cmp_ap (p _ _ h) (cmp_charge h.1 _)

theorem Edits.all (h : Edits A B false n f F) (p : ∀ k, Clean A true (w k)) :
    Edits A B false n (feed f w) (fun k => feed (F k) w) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    exact ih (h.left (p 0)) (w := fun j => w j.succ) (fun j => p _)

theorem Edits.choose (u : Clean A false f) (v : ∀ j, Clean A true (w j))
    (p : Edits A B true n (w j) X) :
    Edits A B false n (feed f w) (fun k => feed f (vary w j (X k))) := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    cases j using Fin.cases with
    | zero =>
      have e (k : Mode) : feed f (vary w 0 (X k)) =
          feed (a := a) (b := b) (m := m) (.app f (X k)) (fun j => w j.succ) := by
        rw [feed,vary_at]
        simp only [vary,Fin.succ_ne_zero,ite_false]
      simp only [e]
      exact (Edits.right u p).all (w := fun j => w j.succ) (fun _ => v _)
    | succ j =>
      have e (k : Mode) : feed f (vary w j.succ (X k)) =
          feed (a := a) (b := b) (m := m) (.app f (w 0)) (vary (fun l => w l.succ) j (X k)) := by
        rw [feed]
        simp only [vary,Ne.symm (Fin.succ_ne_zero j),Fin.succ_inj,ite_false]
        rfl
      simp only [e]
      exact ih (f := .app f (w 0)) (w := fun l => w l.succ) (j := j)
        ⟨⟨.inl rfl,u.1,(v 0).1⟩,u.2,(v 0).2⟩ (fun _ => v _) p

end Matching.Callback
