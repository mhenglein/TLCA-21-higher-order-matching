import CompleteHeadPlan

namespace Matching.CompleteHead
open Visibility

variable {Γ : Ctx} {a b : Ty} {K : Sig} {r : Labels Γ} {q : Bool}

def count : {Γ : Ctx} → {a : Ty} → Labels Γ → Tm Γ a → Nat
  | _, _, r, .var x => marked (r x)
  | _, _, _, .con _ => 0
  | _, _, r, .lam t => count (add r none) t
  | _, _, r, .app f t => count r f + count r t

def fill (s : Slot a) (p : Mode) (n : Nat) (x : Var Γ a) : Tm Γ a :=
  match s with
  | none => .var x
  | some t => if p = some n then ren vac t else .var x

def edit (p : Mode) : {Γ : Ctx} → {a : Ty} → Labels Γ → Nat → Tm Γ a → Tm Γ a
  | _, _, r, n, .var x => fill (r x) p n x
  | _, _, _, _, .con i => .con i
  | _, _, r, n, .lam t => .lam (edit p (add r none) n t)
  | _, _, r, n, .app f t => .app (edit p r n f) (edit p r (n + count r f) t)

def uses : {Γ : Ctx} → {a : Ty} → Labels Γ → Plan a → Tm Γ a → Nat
  | _, _, r, p, .lam t => uses (add r p.1) p.2 t
  | _, _, r, _, t => count r t

def change (j : Mode) (n : Nat) : {Γ : Ctx} → {a : Ty} → Labels Γ → Plan a → Tm Γ a → Tm Γ a
  | _, _, r, p, .lam t => .lam (change j n (add r p.1) p.2 t)
  | _, _, r, _, t => edit j r n t

theorem original (t : Tm Γ a) (r : Labels Γ) (n : Nat) : edit none r n t = t := by
  induction t generalizing n with
  | var x => cases h : r x <;> simp [edit,fill,h]
  | con => rfl
  | app _ _ ih iu => simp only [edit,ih,iu]
  | lam _ ih => simp only [edit,ih]

theorem unchanged (t : Tm Γ a) (r : Labels Γ) (p : Plan a) (n : Nat) : change none n r p t = t := by
  induction t with
  | var | con | app => exact original _ _ _
  | lam _ ih => simp only [change,ih]

theorem clean_edit {t : Tm Γ a} (h : Prepared K r) (g : Clean K q t) (p : Mode) (n : Nat) :
    Clean K q (edit p r n t) := by
  induction t generalizing q n with
  | @var Γ _ x =>
    simp only [edit,fill]
    split
    · exact g
    · next t eq =>
      split
      · have u := clean_ren (h x t eq) (vac (Γ := Γ))
        cases q
        · exact ⟨relaxed u.1,u.2⟩
        · exact u
      · exact g
  | con => exact g
  | lam _ ih =>
    exact ih (q := true) (prepared_add h (by intro _ e; cases e)) g n
  | app v _ ih iu =>
    have f := ih h ⟨g.1.2.1,g.2.1⟩ n
    have s := iu h ⟨g.1.2.2,g.2.2⟩ (n + count r v)
    exact ⟨⟨g.1.1,f.1,s.1⟩,f.2,s.2⟩

theorem clean_change {t : Tm Γ a} {p : Plan a} (h : Prepared K r) (w : Valid K a p)
    (g : Clean K true t) (j : Mode) (n : Nat) : Clean K true (change j n r p t) := by
  induction t with
  | var | con | app => exact clean_edit h g j n
  | lam _ ih => exact ih (prepared_add h w.1) w.2 g

end Matching.CompleteHead
