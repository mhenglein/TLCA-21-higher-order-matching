import RepeatHeadAgain

namespace Matching.RepeatHead

open Saturation (Form)

def HasPlan (A : Sig) (q : Bool) (t : Tm Γ a) :=
  ∀ (s : Seen Γ) (d : Nat), ∃ u, Plan A s d (tally t s) q t u

variable {Γ : Ctx} {a b : Ty} {A : Sig} {q : Bool} {t : Tm Γ a}

theorem branch {f : Tm Γ (a ⇒ b)} (l : Form (.app f t) q)
    (hf : HasPlan A false f) (ht : HasPlan A true t)
    (s : Seen Γ) (d : Nat) (v : View f) :
    ∃ u, Plan A s d (inside v (tally f) (tally t) s) q (.app f t) u := by
  cases v with
  | plain f =>
    obtain ⟨_,e⟩ := hf s d
    obtain ⟨_,y⟩ := ht s (d + tally f s)
    exact ⟨_,e.app l y⟩
  | single x =>
    by_cases h : s x
    · obtain ⟨_,e⟩ := ht s (d+1)
      rw [inside,ite_eq_left h]
      exact ⟨_,e.again h⟩
    · obtain ⟨_,e⟩ := ht (note s x) d
      rw [inside,ite_eq_right h]
      exact ⟨_,e.first⟩

theorem tree (l : Form t q) (g : Uses A t) : HasPlan A q t := by
  induction t generalizing q with
  | var | con => exact fun _ _ => ⟨_,unchanged l g⟩
  | lam t ih =>
    cases q
    · change Head _ at l; cases l
    · change Long _ at l
      cases l with
      | lam p =>
        intro s d
        obtain ⟨_,e⟩ := ih (q := true) p g (fresh s) d
        exact ⟨_,e.lam⟩
  | app f x ih it =>
    intro s d
    exact branch l (ih (q := false) (Visit.parts l).1 g.1)
      (it (q := true) (Visit.parts l).2 g.2) s d (view f)

theorem auxiliary (l : Long t) (g : Uses A t) :
    ∃ (u : Patch Γ a) (b : Tm Γ a), Plan A clear 0 (count t) true t u ∧
      ∀ m e, eval (codes m) e b = eval rigid e (u.edit m) := by
  obtain ⟨u,p⟩ := tree (q := true) l g clear 0
  let y : Supply Γ Γ := fun _ _ {_} _ _ => id
  obtain ⟨b,e⟩ := p.make (Δ := Γ) (fun _ e => e) y (fun x => .var x) (fun _ _ => .same _ _)
  exact ⟨u,b,p,fun m v => (e m v).trans (p.agree m v _ fun _ h => nomatch h)⟩

end Matching.RepeatHead
