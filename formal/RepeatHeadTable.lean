import RepeatHeadCount

/-! While inside a guard h, the table supplies independent unary
values for all the marked occurrences of h in its argument. -/
namespace Matching.RepeatHead

open Profile (Mask)
open Star (U)

abbrev Table (Γ : Ctx) := ∀ {i}, Var Γ (U i) → Ports
abbrev State (Δ Γ : Ctx) := Mask → Inputs Δ → Inputs Γ
abbrev Supply (Δ Γ : Ctx) := Mask → Inputs Δ → Table Γ

def Ready (e : State Δ Γ) : Prop :=
  ∀ {a} (x : Var Γ a), Built (Γ := Δ) (a := a) (fun m g => e m g x)

def Open (w : Supply Δ Γ) : Prop :=
  ∀ {i} (x : Var Γ (U i)) j, Built (Γ := Δ) (a := U i) (fun m g => w m g x j)

def Fits (s : Seen Γ) (d n : Nat) (m : Mask) (e : Inputs Γ) (w : Table Γ) : Prop :=
  ∀ {i} (x : Var Γ (U i)), s x → ∀ j, d ≤ j → j < d+n →
    w x j = if m j then e x else id

def slot (w : Table Γ) (x : Var Γ (U i)) (v : Ports) : Table Γ :=
  fun {j} y => if i = j ∧ x.level = y.level then v else w y

def lift (w : Table Γ) : {a : Ty} → Table (a :: Γ)
  | _, _, .vz => fun _ => id
  | _, _, .vs x => w x

variable {Γ Δ : Ctx} {d n k i : Nat} {a : Ty} {s : Seen Γ} {m : Mask}
  {e : Inputs Γ} {w : Table Γ}

theorem Fits.under (f : Fits s d n m e w) (b : Obj a) :
    Fits (fresh s) d n m (extend b e) (lift w) := by
  intro _ x p
  cases x with
  | vz => cases p
  | vs x => exact f x p

theorem Fits.set (f : Fits s d n m e w) (x : Var Γ (U i)) :
    Fits (note s x) d n m e (slot w x (install m (e x) (List.range (d+n)))) := by
  intro j y
  by_cases h : i = j ∧ x.level = y.level
  · obtain ⟨rfl,q⟩ := h
    cases Var.inj q
    intro _ k _ b
    have yes : slot w x (install m (e x) (List.range (d+n))) x =
        install m (e x) (List.range (d+n)) := ite_eq_left (by simp)
    refine (congrFun yes k).trans ?_
    by_cases z : m k = true
    · exact (ite_eq_left ⟨List.mem_range.mpr b,z⟩).trans (ite_eq_left z).symm
    · exact (ite_eq_right (fun u => z u.2)).trans (ite_eq_right z).symm
  · intro t k l b
    have no : note s x y = s y := ite_eq_right h
    exact (congrFun (ite_eq_right h) k).trans (f _ (no.symm.trans t) k l b)

theorem Open.set {Ω : Ctx} {u : Supply Δ Γ} (p : Open u)
    (x : Var Γ (U i)) (ρ : Ren Δ Ω) (v : Mask → Inputs Ω → Ports)
    (b : ∀ j, Built (Γ := Ω) (a := U i) (fun m e => v m e j)) :
    Open (Γ := Γ) (Δ := Ω) (fun m e => slot (u m (pull ρ e)) x (v m e)) := by
  intro j y k
  by_cases h : i = j ∧ x.level = y.level
  · obtain ⟨rfl,q⟩ := h
    cases Var.inj q
    exact (b k).same_as fun _ _ => congrFun (ite_eq_left (by simp)) k
  · exact ((p y k).ren ρ).same_as fun _ _ => congrFun (ite_eq_right h) k

end Matching.RepeatHead
