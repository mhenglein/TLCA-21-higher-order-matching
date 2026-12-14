import AdvColourCode

/-! Monotonicity at the structured Church observations on arbitrary
bodies, even when some positions carry two colours. -/
namespace Matching.Adversary.Colours

open Trim
open Switch (Run lo hi Safe Supply action)
open Powers (dark nil observe recognize)

abbrev Profile (n : Nat) := Fin n → Mask

def context : Nat → Ctx → Ctx
  | 0, Γ => Γ
  | n+1, Γ => P :: context n Γ

abbrev Scope (n : Nat) := context n []
variable {Γ : Ctx} {n : Nat}

def feed : {n : Nat} → (Fin n → Tm [] P) → Sub Γ [] → Sub (context n Γ) []
  | 0, _, σ => σ
  | n+1, f, σ => push (f 0) (feed (n := n) (fun i => f i.succ) σ)

def row (x : Profile n) : Sub (Scope n) [] := feed (fun i => code (x i)) empty

def below (x y : Profile n) := ∀ i j, x i j = true → y i j = true

def ramp (a b : Bool) (s : Run Unit) : Tm [] A :=
  if a = b then knob a else action () s

theorem ramp_safe (a b : Bool) : Safe (fun s _ => eval dark nil (ramp a b s)) := by
  by_cases h : a = b
  · simp only [ramp,h,if_true]; exact Switch.closed _
  · simp only [ramp,h,if_false]; exact Switch.action_safe _

theorem ramp_low {a b : Bool} (h : a = true → b = true) : ramp a b lo = knob a := by
  cases a <;> cases b <;> first | rfl | exact (Bool.false_ne_true (h rfl)).elim

theorem ramp_high {a b : Bool} (h : a = true → b = true) : ramp a b hi = knob b := by
  cases a <;> cases b <;> first | rfl | exact (Bool.false_ne_true (h rfl)).elim

def change (m l : Mask) (s : Run Unit) : Tm [] P :=
  .app (.app (.app triple (ramp (m 0) (l 0) s)) (ramp (m 1) (l 1) s)) (ramp (m 2) (l 2) s)

def move (x y : Profile n) (s : Run Unit) : Sub (Scope n) [] :=
  feed (fun i => change (x i) (y i) s) empty

theorem move_safe (x y : Profile n) : Supply (move x y) := by
  induction n with
  | zero => intro _ i; cases i
  | succ n ih =>
    intro _ i
    cases i with
    | vz =>
      exact (((Switch.closed triple).ap (ramp_safe _ _)).ap (ramp_safe _ _)).ap (ramp_safe _ _)
    | vs j => exact ih (fun i => x i.succ) (fun i => y i.succ) j

theorem lower (x y : Profile n) (p : below x y) : @move n x y lo = @row n x := by
  have e : (fun i => change (x i) (y i) lo) = fun i => code (Γ := []) (x i) := by
    funext i
    rw [change,ramp_low (p i 0),ramp_low (p i 1),ramp_low (p i 2)]
    rfl
  unfold move row
  rw [e]

theorem upper (x y : Profile n) (p : below x y) : @move n x y hi = @row n y := by
  have e : (fun i => change (x i) (y i) hi) = fun i => code (Γ := []) (y i) := by
    funext i
    rw [change,ramp_high (p i 0),ramp_high (p i 1),ramp_high (p i 2)]
    rfl
  unfold move row
  rw [e]

def value (v : Tm (Scope n) P) (x : Profile n) := sub (row x) v

theorem no_drop (v : Tm (Scope n) P) (m : Mask) {x y : Profile n} (p : below x y)
    (a : Conv (.app (arm (value v x) m) two) two)
    (b : Conv (.app (arm (value v y) m) two) one) : False := by
  let t : Tm (Scope n) C := .app (.app (sub empty (project m)) v) two
  have k (z : Profile n) : sub (row z) t = .app (arm (value v z) m) two := by
    change Tm.app (.app (sub (row z) (sub empty (project m))) _) two = _
    rw [Powers.closed_sub]
    rfl
  have d : Switch.Curve (fun s => observe (sub (move x y s) t)) :=
    Switch.measured _ (move_safe x y) _
  have l : observe (sub (move x y lo) t) = some 2 := by
    rw [lower _ _ p,k]
    exact recognize.mpr a
  have r : observe (sub (move x y hi) t) = some 1 := by
    rw [upper _ _ p,k]
    exact recognize.mpr b
  have := d.rises l r
  omega

end Matching.Adversary.Colours
