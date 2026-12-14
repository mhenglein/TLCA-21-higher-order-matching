import GroupApply

/-! Specialize the predicate relation to exact realization under
an arbitrary assignment of inside elements. -/
namespace Matching.Group

open Rows CallDemand

variable {P : Arena} {X I : Type} {a b : Ty} {Γ : Ctx}
  {r : X → Obs P} {e : X → Env P Γ}

def raw (z : Env P Γ) : Assignment P.F.Base Γ := fun j => (z j).val

def valAt (z : Env P Γ) (t : Tm Γ a) (p : Uses P.K t) : D P a :=
  ⟨eval P.F.interp (raw z) t,model_eval (fun j => (z j).property) p⟩

def bits (r : X → Obs P) (e : X → Env P Γ) : Rel X :=
  fun s => ∃ t : Tm Γ (O P), ∃ p : Uses P.K t, ∀ x, s x ↔ Hit (r x) (valAt (e x) t p)

def Rep (r : X → Obs P) (e : X → Env P Γ) (v : X → D P a) :=
  ∃ t : Tm Γ a, ∃ p : Uses P.K t, ∀ x, Le (r x) (v x) (valAt (e x) t p) ∧
    Le (r x) (valAt (e x) t p) (v x)

theorem represented {v : X → D P a} {t : Tm Γ a} (p : Uses P.K t)
    (g : ∀ x, v x = valAt (e x) t p) : Rep r e v :=
  ⟨t,p,fun x => by rw [g]; exact ⟨refl _ _,refl _ _⟩⟩

theorem Rep.ap {f : X → D P (a ⇒ b)} {v : X → D P a}
    (p : Rep r e f) (u : Rep r e v) : Rep r e (fun x => Group.ap (f x) (v x)) := by
  obtain ⟨g,h,a⟩ := p
  obtain ⟨t,l,b⟩ := u
  exact ⟨.app g t,⟨h,l⟩,fun x =>
    ⟨apply_le (a x).1 (b x).1,apply_le (a x).2 (b x).2⟩⟩

theorem expr_rep (u : Expr P I [] a) (s : X → Tape P I) (q : Ok r (bits r e) s) :
    Rep r e (fun x => u.closed (s x)) := by
  induction u with
  | hole j =>
    obtain ⟨t,h,m⟩ := q j
    exact ⟨t,h,fun x =>
      ⟨ground.mpr (fun _ => (m x).mp),ground.mpr (fun _ => (m x).mpr)⟩⟩
  | localVar j => cases j
  | atom u p =>
    let ρ : Ren [] Γ := fun j => nomatch j
    refine represented (Samples.rename_uses u p ρ) ?_
    intro x
    apply Subtype.ext
    change P.F.denote u = eval P.F.interp (raw (e x)) (ren ρ u)
    rw [eval_ren,Frame.denote]
    congr 1
    funext _ j
    cases j
  | app _ _ l g => exact l.ap g

theorem template_rep {v : X → D P a} (p : Template r (bits r e) v) : Rep r e v := by
  obtain ⟨I,_,s,q,u,h⟩ := p
  rw [funext h]
  exact expr_rep u s q

theorem Rep.good {v : X → D P a} (p : Rep r e v) : Good r (bits r e) a v := by
  induction a with
  | atom j =>
    intro eq
    subst j
    obtain ⟨t,h,q⟩ := p
    exact ⟨t,h,fun x => ⟨move (q x).1,move (q x).2⟩⟩
  | arr _ _ _ ih => exact fun _ q => ih (p.ap (template_rep q))

theorem term_good {t : Tm Γ a} (p : Uses P.K t) :
    Good r (bits r e) a (fun x => valAt (e x) t p) :=
  (represented p (fun _ => rfl)).good

end Matching.Group
