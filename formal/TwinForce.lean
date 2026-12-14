import TwinProduct
import TraceCutChange

/-! Fixed parameters C, V, y, s, F and x. Every descent
binds p and q in the outer caller, u and v in the inner
caller, and k in the first child of y. -/
namespace Matching.Twin

open Examples
open Counting (D R)
open Choice (Duo Want)

abbrev K := D ⇒ D ⇒ A
abbrev J := K ⇒ K ⇒ A
abbrev S := D ⇒ D ⇒ D
abbrev Params := [J,J,Duo,S,D,A]
abbrev External := [A,D]
abbrev Under (Γ : Ctx) := D :: D :: D :: D :: D :: Γ

structure Slots (Γ : Ctx) where
  c : Var Γ J
  v : Var Γ J
  y : Var Γ Duo
  s : Var Γ S
  h : Var Γ D
  x : Var Γ A

def top : Slots Params :=
  ⟨.vz,.vs .vz,.vs (.vs .vz),.vs (.vs (.vs .vz)),.vs (.vs (.vs (.vs .vz))),
    .vs (.vs (.vs (.vs (.vs .vz))))⟩

def two (j : Var Γ a) : Var (D :: D :: Γ) a := .vs (.vs j)
def four (j : Var Γ a) : Var (D :: D :: D :: D :: Γ) a := two (two j)
def five (j : Var Γ a) : Var (Under Γ) a := .vs (four j)

def below (z : Slots Γ) : Slots (Under Γ) :=
  ⟨five z.c,five z.v,five z.y,five z.s,.vs (.vs (.vs .vz)),five z.x⟩

def offer (h : Var Γ D) : Tm Γ K :=
  .lam (.lam (.app (.var (two h)) (.app (.var (.vs .vz)) (.con 0))))

def eta (h : Var Γ D) : Tm Γ D := .lam (.app (.var (.vs h)) (.var .vz))

def leftBody (s : Var Γ S) (w : Tm (Under Γ) A) : Tm (D :: D :: D :: D :: Γ) R :=
  .lam (.app (.app (.app (.var (five s)) (eta (.vs (.vs .vz)))) (eta .vz))
    (.app (.var .vz) w))

def rightBody : Tm (D :: Γ) R :=
  .lam (.app (.var (.vs .vz)) (.app (.var .vz) (.con 0)))

def place (b : Bool) (t : Tm [] Want) (y : Var Γ Duo) : Tm Γ Duo :=
  if b then .app (ren (Γ := []) (fun j => nomatch j) t) (.var y) else .var y

def step (z : Slots Γ) (op : Tm (D :: D :: D :: D :: Γ) Duo) (w : Tm (Under Γ) A) :
    Tm Γ A :=
  .app (.app (.var z.c) (offer z.h)) (.lam (.lam
    (.app (.app (.var (two z.v)) (offer (.vs .vz))) (.lam (.lam
      (.app (.app op (leftBody z.s w)) rightBody))))))

def build (b : Bool) : Script → {Γ : Ctx} → Slots Γ → Tm Γ A
  | [], _, z => .app (.var z.h) (.var z.x)
  | t :: ts, _, z => step z (place b t (four z.y)) (build b ts (below z))

def filled (ts : Script) := build true ts top
def original (n : Nat) := build false (List.replicate n Choice.useBoth) top

end Matching.Twin
