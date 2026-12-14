import RepeatHeadTwinGaps

/-! The auxiliary term at a block protects its own edit and
all inherited edits at once. A disabled site need only be tested
with all other sites enabled. -/
namespace Matching.RepeatHead

open Examples (A)
open Counting (D)
open Twin (Slots Test Under below deeper)
open Profile (Mask full)

variable {Γ : Ctx} {K : Sig} {z : Slots Γ} {b q : Bool} {s : Test}
  {d n : Nat} {w u : Tm (Under Γ) A} {B : Test → Tm (Under Γ) A}

def packed (w : Tm (Under Γ) A) : Tm Γ XTy :=
  .lam (.lam (.lam (.lam (.lam w))))

def Task (h : Var Γ D) (d : Nat) (w : Tm (Under Γ) A) (b : Bool) (s : Test)
    (c : Tm Γ A) :=
  ∀ m e, eval (codes m) e c =
    pulse s b (m d) (e h) (eval (codes m) e (packed w))

theorem prepare (h : Var Γ D) (d : Nat) (w : Tm (Under Γ) A) (b : Bool) (s : Test) :
    ∃ c, Task h d w b s c :=
  Built.pulseAt (Built.var h) (x := fun m e => eval (codes m) e (packed w))
    ⟨packed w,fun _ _ => rfl⟩ s b d

theorem Task.read {h : Var Γ D} {c : Tm Γ A} {m : Mask}
    (t : Task h d w b s c) (p : Sees (below z) s m w u)
    (e : Inputs Γ) (k : Active s z e) :
    eval (codes m) e c = pulse s b (m d) (e h) (onTail e u) := by
  have y : eval (codes m) e (packed w) = onTail e u := by
    funext a r v l x
    exact p (deeper e a r v l x) k
  exact (t m e).trans (congrArg (pulse s b (m d) (e h)) y)

theorem Proof.block (p : Proof K true (below z) (d+1) n w B)
    (h : Var Γ D) {v : Tm Γ A} (l : Less K q (site (takeH z h) w) v)
    (opt : OptionAt (takeH z h) w b v) :
    WorksAt K q z d (n+1) (site (takeH z h) w) := by
  have u (s : Test) := prepare h d (B s) b s
  let c := fun s => Classical.choose (u s)
  have r (s : Test) : Task h d (B s) b s (c s) := Classical.choose_spec (u s)
  refine ⟨c,?_,?_⟩
  · intro m y s e a
    have eq := (r s).read (p.all m (fun j u => y j (by omega)) s) e a
    rw [y d (Nat.le_refl _)] at eq
    exact eq.trans (opt.exact a)
  · intro j i k
    by_cases e : j = d
    · subst j
      refine ⟨v,l,?_,fun f => False.elim (f rfl)⟩
      intro s g a
      have b : ∀ j, d+1 ≤ j → except d j := fun j v => decide_eq_true (by omega)
      have eq := (r s).read (p.all (except d) b s) g a
      rw [show except d d = false by simp [except]] at eq
      exact eq.trans (opt.disabled a)
    · obtain ⟨v,t,u,_⟩ := p.edit j (by omega) (by omega)
      refine ⟨_,t.site,?_,?_⟩
      · intro s g a
        have eq := (r s).read (u s) g a
        rw [show except j d = true from decide_eq_true e] at eq
        exact eq.trans (opt.enabled a t.stable)
      · intro _ g a
        have l : Blind (takeH z h) g := a
        exact (l.see w).trans (l.see v).symm

end Matching.RepeatHead
