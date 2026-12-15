import VisitMinimum

/-! A single closed control. On an auxiliary pair of unary slots it
either forwards both identities, or uses a second call. -/
namespace Matching.RepeatHead

open Profile (Mask full Callback)
open Relay (Family Safe Counts swap swap_safe)
open Star (U)

abbrev R (i : Nat) := Profile.Relay i 2

/-- k I (λw. k (λ_. w) I) -/
def echo (i : Nat) : Tm [] (R i) :=
  .lam (.app (.app (.var .vz) (.lam (.var .vz)))
    (.lam (.app (.app (.var (.vs .vz)) (.lam (.var (.vs .vz)))) (.lam (.var .vz)))))

structure Token (a : Ty) where
  run : Family a
  safe : Safe a run
  counted : Counts a (run full id)

def knob (i j : Nat) : Token (R i) where
  run := swap j (echo i)
  safe := swap_safe j (echo i)
  counted := Relay.unmarked 0 .keep (echo i)

def lit (a : Ty) (j : Nat) : Token a where
  run _ := Relay.symbols a j
  safe := Relay.Safe.symbol _ _
  counted := Relay.unmarked (Γ := []) 0 .keep (.con j : Tm [] a)

/-- The two alphabets coexist only in the auxiliary program. -/
def token (a : Ty) (j : Nat) : Token a :=
  if j % 2 = 0 then lit a (j/2)
  else if h : R a.result = a then h ▸ knob a.result (j/2)
  else lit a (j/2)

def kit (m : Mask) : Relay.Kit Relay.Image := fun a j => (token a j).run m
def codes (m : Mask) : Constants Tree := fun a j => ((token a j).run m id).2

theorem codes_lit (m : Mask) (a : Ty) (j : Nat) : codes m a (2*j) = rigid a j := by
  have n : 2*j % 2 = 0 := by omega
  rw [codes, token,ite_eq_left n,show 2*j/2 = j by omega]
  rfl

theorem codes_echo (m : Mask) (i j : Nat) (w : Obj (Callback i 2)) :
    codes m (R i) (2*j+1) w = w id (if m j then fun z => w (fun _ => z) id else id) := by
  have u : (2*j+1) % 2 ≠ 0 := by omega
  rw [codes,token,ite_eq_right u,dite_eq_left (show R (R i).result = R i from rfl),
    show (2*j+1)/2 = j by omega]
  change (if m j then Relay.strip (echo i) else Relay.fallback i 2).2 w = _
  cases m j <;> rfl

end Matching.RepeatHead
