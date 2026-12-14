import FixedPure

/-! Count uses of a variable step and uses of a rigid successor
separately. At a ground output there is at most one surviving base
argument. If it survives with no rigid step, the second model sees
the actual Church numeral, even for arbitrary higher-order constants. -/
namespace Matching.Fixed

open Scan (O D P N)
open Adversary.Trim (C one)
open Adversary.Powers (Counts Model black nil dark up observe recognize numeral)
variable {Γ Δ : Ctx} {S : Ty}

def colors : Constants N := fun t i =>
  if h : t = P then
    if i = 2 then h.symm ▸ ((fun _ => Nat.succ) : Val N P) else Scan.zero t
  else Scan.constants t i

def View (v : Nat → Nat → Nat) (u : Option Nat) : Prop :=
  ∃ (k m : Nat) (live : Bool),
    (∀ d n : Nat, v d n = k + m*d + if live then n else 0) ∧
    (k = 0 → live = true → u = some m)

def Tracks : (t : Ty) → (Nat → Nat → Val N t) → Model t → Prop
  | .atom _, v, u => View v u
  | a ⇒ b, F, G => ∀ v u, Tracks a v u → Tracks b (fun d n => F d n (v d n)) (G u)

theorem tracks_zero (t : Ty) : Tracks t (fun _ _ => Scan.zero t) (black t) := by
  induction t with
  | atom => exact ⟨0,0,false,by simp [Scan.zero],by simp⟩
  | arr _ _ _ ih => exact fun _ _ _ => ih

theorem tracks_succ : Tracks D (fun _ _ => Nat.succ) (black D) := by
  rintro v u ⟨k,m,l,h,_⟩
  refine ⟨k+1,m,l,?_,by simp⟩
  intro d n
  change Nat.succ (v d n) = _
  erw [h]
  omega

theorem tracks_symbol (t : Ty) (i : Nat) :
    Tracks t (fun _ _ => colors t i) (dark t i) := by
  by_cases hp : t = P
  · subst t
    by_cases e : i = 2
    · subst i
      exact fun _ _ _ => tracks_succ
    · simp only [colors,dite_true,e,↓reduceIte]
      exact tracks_zero _
  · by_cases hc : t = D
    · subst t
      by_cases e : i = 1
      · subst i
        exact tracks_succ
      · simp only [colors,hp,Scan.constants,dite_true,e,↓reduceIte]
        exact tracks_zero _
    · simp only [colors,hp,Scan.constants,hc]
      exact tracks_zero _

theorem tracks_term (t : Tm Γ S) (e : Nat → Nat → Assignment N Γ) (g : Assignment Counts Γ)
    (h : ∀ {b} (i : Var Γ b), Tracks b (fun d n => e d n i) (g i)) :
    Tracks S (fun d n => eval colors (e d n) t) (eval dark g t) := by
  induction t with
  | var i => exact h i
  | con i => exact tracks_symbol _ _
  | app _ _ l r => exact l _ _ h _ _ (r _ _ h)
  | lam _ ih =>
    intro v u p
    apply ih (fun d n => extend (v d n) (e d n)) (extend u g)
    intro _ i
    cases i with
    | vz => exact p
    | vs i => exact h i

theorem tracks_step : Tracks D (fun d _ => fun (y : Nat) => y + d) up := by
  rintro v u ⟨k,m,l,h,g⟩
  refine ⟨k,m+1,l,?_,?_⟩
  · intro d n
    change HAdd.hAdd (α := Nat) (β := Nat) (v d n) d = _
    erw [h,Nat.succ_mul]
    omega
  · intro hk hl
    rw [g hk hl]
    rfl

theorem tracks_input : Tracks O (fun _ n => n) (some 0) :=
  ⟨0,0,true,by simp,fun _ _ => rfl⟩

def run (q : Tm [] C) (d n : Nat) : Nat := eval colors Scan.Empty q (fun (y : Nat) => y + d) n

theorem view (q : Tm [] C) :
    ∃ (k m : Nat) (live : Bool),
      (∀ d n, run q d n = k + m*d + if live then n else 0) ∧
      (k = 0 → live = true → Conv q (numeral m)) := by
  obtain ⟨k,m,l,h,g⟩ := tracks_term q (fun _ _ => Scan.Empty) nil (fun i => nomatch i)
    _ _ tracks_step _ _ tracks_input
  exact ⟨k,m,l,h,fun a b => recognize.mp (g a b)⟩

end Matching.Fixed
