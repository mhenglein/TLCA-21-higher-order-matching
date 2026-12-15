import CallbackSafe

namespace Matching.Callback

open CompleteHead (Clean Rates Related Cmp charge cmp_charge cmp_ap ready)

def Drop (B : Labels Γ) (u t : Tm Γ a) :=
  ∀ e d : Rates Γ, Funded B e d → Cmp 1 a (charge e u) (charge d t)

structure Edits (A : Sig) (B : Labels Γ) (q : Bool) (n : Nat) (t : Tm Γ a)
    (X : Batch Γ a) : Prop where
  start : X none = t
  clean : ∀ k, Clean A q (X k)
  fixed : Fixed (List.range n) X
  cheaper : ∀ j, j < n → Drop B (X (some j)) t

def extra (X : Batch Γ a) (n : Nat) (v : Tm Γ a) : Batch Γ a :=
  fun k => if k = some n then v else X k

variable {Γ : Ctx} {a b : Ty} {q : Bool} {B : Labels Γ} {A : Sig} {n i : Nat}
  {f : Tm Γ (a ⇒ b)} {t v : Tm Γ a} {X : Batch Γ a} {F : Batch Γ (a ⇒ b)}

theorem Edits.original (h : Edits A B q n t X) : Clean A q t :=
  h.start ▸ h.clean none

theorem Edits.same (u : Clean A q t) (B : Labels Γ) :
    Edits A B q 0 t (fun _ => t) :=
  ⟨rfl,fun _ => u,fun _ _ => rfl,fun _ l => False.elim (Nat.not_lt_zero _ l)⟩

theorem Edits.right (u : Clean A false f) (p : Edits A B true n t X) :
    Edits A B false n (.app f t) (fun k => .app f (X k)) := by
  refine ⟨congrArg (Tm.app f) p.start,?_,fun _ g => congrArg (Tm.app f) (p.fixed _ g),?_⟩
  · exact fun k => ⟨⟨.inl rfl,u.1,(p.clean k).1⟩,u.2,(p.clean k).2⟩
  · exact fun _ g _ _ h => cmp_ap (cmp_charge h.1 f) (p.cheaper _ g _ _ h)

theorem Edits.left (p : Edits A B false n f F) (u : Clean A true t) :
    Edits A B false n (.app f t) (fun k => .app (F k) t) := by
  refine ⟨congrArg (fun f => Tm.app f t) p.start,?_,
    fun _ g => congrArg (fun f => Tm.app f t) (p.fixed _ g),?_⟩
  · exact fun k => ⟨⟨.inl rfl,(p.clean k).1,u.1⟩,(p.clean k).2,u.2⟩
  · exact fun _ g _ _ h => cmp_ap (p.cheaper _ g _ _ h) (cmp_charge h.1 t)

theorem Edits.endAt {t : Tm Γ (O i)} {X : Batch Γ (O i)} (p : Edits A B false n t X) :
    Edits A B true n t X :=
  ⟨p.start,fun k => ⟨CompleteHead.at_atom (p.clean k).1,(p.clean k).2⟩,p.fixed,p.cheaper⟩

theorem extra_here (X : Batch Γ a) (n : Nat) (v : Tm Γ a) :
    extra X n v (some n) = v := ite_eq_left rfl

theorem extra_skip (X : Batch Γ a) (v : Tm Γ a) {k : Nat} (p : k ≠ n) :
    extra X n v (some k) = X (some k) := ite_eq_right (fun h => p (Option.some.inj h))

theorem Edits.add (h : Edits A B q n t X) (g : Clean A q v) (r : Drop B v t) :
    Edits A B q (n+1) t (extra X n v) := by
  refine ⟨h.start,?_,?_,?_⟩
  · intro k
    unfold extra
    split
    · exact g
    · exact h.clean _
  · intro k p
    have e : ¬ k < n+1 := fun m => p (List.mem_range.mpr m)
    rw [extra_skip _ _ (by omega)]
    exact h.fixed _ (by rw [List.mem_range]; omega)
  · intro k l
    by_cases p : k = n
    · subst k; rw [extra_here]; exact r
    · rw [extra_skip _ _ p]
      exact h.cheaper _ (by omega)

end Matching.Callback
