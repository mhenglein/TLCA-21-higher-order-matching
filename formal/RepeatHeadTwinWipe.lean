import RepeatHeadTwinStrict

namespace Matching.RepeatHead

open Examples (A)
open Counting (D)
open Twin (Under Slots deeper five)
open Profile (Simple)
open Visit (size)

def retie (h : Var Δ D) (ρ : Ren Γ Δ) : Sub (Under Γ) Δ :=
  push Twin.identity (push Twin.identity (push Twin.identity
    (push (.var h) (push Twin.identity (fun x => .var (ρ x))))))

def wipe : Sub (Under Γ) (Under Γ) := retie (.vs (.vs (.vs .vz))) five
def drop (z : Slots Γ) : Sub (Under Γ) Γ := retie z.h (fun x => x)

variable {Γ Δ : Ctx} {w v : Tm (Under Γ) A} {K : Sig} {z : Slots Γ}

theorem simple_retie (h : Var Δ D) (ρ : Ren Γ Δ) : Simple (retie h ρ) := by
  intro _ x
  cases x
  · exact .inr (.identity _)
  rename_i x
  cases x
  · exact .inr (.identity _)
  rename_i x
  cases x
  · exact .inr (.identity _)
  rename_i x
  cases x
  · exact .inl ⟨_,rfl⟩
  rename_i x
  cases x
  · exact .inr (.identity _)
  · exact .inl ⟨_,rfl⟩

theorem retie_eval (h : Var Δ D) (ρ : Ren Γ Δ) (e : Inputs Δ) (w : Tm (Under Γ) A) :
    eval rigid e (sub (retie h ρ) w) = idleTail (onTail (pull ρ e) w) (e h) := by
  rw [eval_sub]
  apply congrArg (fun y : Inputs (Under Γ) => eval rigid y w)
  funext _ x
  iterate 4
    cases x
    · rfl
    rename_i x
  cases x <;> rfl

theorem drop_eval (z : Slots Γ) (e : Inputs Γ) (w : Tm (Under Γ) A) :
    eval rigid e (sub (drop z) w) = idleTail (onTail e w) (e z.h) :=
  retie_eval _ _ _ _

theorem wipe_eval (p : Conv (sub wipe w) v) (e : Inputs Γ) (a b c d f : Endo) :
    onTail e v a b c d f = idleTail (onTail e w) b :=
  (p.semantic rigid (deeper e a b c d f)).symm.trans (retie_eval _ _ _ _)

theorem Same.map {a : Ty} {t : Tm Γ a} {e g y z : Inputs Γ} (p : Same t e g)
    (h : ∀ {b} (x : Var Γ b), e x = g x → y x = z x) : Same t y z := by
  induction t with
  | var x => exact h x p
  | con _ => trivial
  | app _ _ l r => exact ⟨l p.1 h,r p.2 h⟩
  | lam _ ih =>
    intro x
    apply ih (p x)
    intro _ j k
    cases j with
    | vz => rfl
    | vs j => exact h j k

theorem stable_wipe (p : Conv (sub wipe w) v) : Stable w v := by
  intro e g a
  rw [← p.semantic rigid e,← p.semantic rigid g,eval_sub,eval_sub]
  apply stable w
  apply a.map
  intro _ x k
  cases x with
  | vz => rfl
  | vs x =>
    cases x with
    | vz => rfl
    | vs x =>
      cases x with
      | vz => rfl
      | vs x =>
        cases x with
        | vz => exact k
        | vs x => cases x; exact rfl; exact k

theorem stable_drop {v : Tm Γ A} (h : Conv (sub (drop z) w) v) :
    Stable (site z w) v := by
  intro e g q
  rw [← h.semantic rigid e,← h.semantic rigid g,drop_eval,drop_eval]
  exact (stable w _ _ (q.deeper id (e z.h) id id id)).trans
    (congrArg (idleTail (onTail g w)) q.h)

end Matching.RepeatHead
