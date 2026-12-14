import AdvExit

/-! At the final answer atom the data context is empty. Each actual
argument is now a closed expression, so the board's two closure rules
can be applied. An escape instead preserves the earlier answer. -/
namespace Matching.Adversary.Arena

open Trim
open Powers (Model dark Counts nil)
variable {D : Type} {n m : Nat} {Γ Δ : Ctx} {T a b : Ty}
  {L : Language D} {e : Engine D T}

def ChildLaw (L : Language D) (e : Engine D T) :=
  ∀ {n} {h : Family D n [] (Child T)}, Good (L := L) (Child T) h → ChildCases L e h

theorem done_application (p : Valid L e)
    {s : Family D n [] T} {k : Family D n [] Obs}
    (hs : Good (L := L) T s) (hk : Good (L := L) Obs k) :
    Good (L := L) Ans (fun w z l =>
      k w z l (e.done w.mode (w.slots none) (s w z l))) := by
  obtain ⟨x,a,b⟩ := as_term p.pure hs
  simp only [b]
  exact good_app hk (good_primitive (Γ := []) pure_answer (p.done a))

theorem join_application (p : Valid L e) (a : Act)
    {s t : Family D n [] T} {k : Family D n [] Obs} {u : Row D (n+2) → Model A}
    (hs : Good (L := L) T s) (ht : Good (L := L) T t) (hk : Good (L := L) Obs k)
    (hu : Term L A u) :
    Good (L := L) Ans (fun w z l => k w z l
      (e.join w.mode (w.slots none) a (s w z l) (t w z l) (fun i => u (more w i)))) := by
  obtain ⟨x,b,c⟩ := as_term p.pure hs
  obtain ⟨y,d,f⟩ := as_term p.pure ht
  simp only [c,f]
  exact good_app hk (good_primitive (Γ := []) pure_answer (p.join b d hu a))

theorem action_application (p : Valid L e) (a : Act)
    {s t : Family D n [] T} {h : Family D n [] (Child T)} {k : Family D n [] Obs}
    (hs : Good (L := L) T s) (ht : Good (L := L) T t) (hh : ChildCases L e h)
    (hk : Good (L := L) Obs k) :
    Good (L := L) Ans (fun w z l => e.action w.mode (w.slots none) a
      (s w z l) (t w z l) (h w z l) (k w z l)) := by
  rcases hh with ⟨y,g,q⟩|⟨u,r,q⟩
  · have m : (fun w z l => e.action w.mode (w.slots none) a
        (s w z l) (t w z l) (h w z l) (k w z l)) = y :=
      funext fun w => funext fun z => funext fun l => e.escapes _ _ _ _ _ _ _ _ (q w z l)
    rw [m]
    exact g
  · have m : (fun w z l => e.action w.mode (w.slots none) a
        (s w z l) (t w z l) (h w z l) (k w z l)) =
        (fun w z l => k w z l (e.join w.mode (w.slots none) a
          (s w z l) (t w z l) (fun i => u (more w i)))) :=
      funext fun w => funext fun z => funext fun l => e.returns _ _ _ _ _ _ _ _ (q w z l)
    rw [m]
    exact join_application p a hs ht hk r

end Matching.Adversary.Arena
