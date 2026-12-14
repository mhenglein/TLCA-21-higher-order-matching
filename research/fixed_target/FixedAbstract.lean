import ScanPost
import AdvProduct

/-! Abstract the base point and successor in every source row.
The two extra parameters also let a witness use these symbols.
All three translations below produce terms without rigid constants. -/
namespace Matching.Fixed

open Scan (GT GV GTm mono O D N)
open TypedSpines (arrows)
variable {a b : GT} {g d : List GT} {Γ Δ : Ctx} {ts : List GT}
open Adversary.Trim (C one)
open Adversary.Powers (numeral)

abbrev Vars (g : List GT) (Γ : Ctx) := ∀ {a}, GV g a → Var Γ (mono a)

def lift (ρ : Vars g Γ) : Vars (a :: g) (mono a :: Γ)
  | _, .z => .vz
  | _, .s i => .vs (ρ i)

def abstractAt : {g : List GT} → {a : GT} → {Γ : Ctx} →
    GTm g a → Var Γ O → Var Γ D → Vars g Γ → Tm Γ (mono a)
  | _, _, _, .var i, _, _, ρ => .var (ρ i)
  | _, _, _, .a, x, _, _ => .var x
  | _, _, _, .c, _, f, _ => .var f
  | _, _, _, .app u v, x, f, ρ => .app (abstractAt u x f ρ) (abstractAt v x f ρ)
  | _, _, _, .lam w, x, f, ρ => .lam (abstractAt w (.vs x) (.vs f) (lift ρ))

abbrev New (a : GT) := D ⇒ O ⇒ mono a

def witness (v : GTm [] a) : Tm [] (New a) :=
  .lam (.lam (abstractAt v .vz (.vs .vz) (fun i => nomatch i)))

def body (t : GTm [a] .o) : Tm [mono a,O,D,New a] O :=
  abstractAt t (.vs .vz) (.vs (.vs .vz)) (lift (g := []) (fun i => nomatch i))

def row (t : GTm [a] .o) : Tm [New a] C :=
  .lam (.lam (.app (.lam (body t))
    (.app (.app (.var (.vs (.vs .vz))) (.var (.vs .vz))) (.var .vz))))

def close (v : Tm [] (New a)) : Tm [] (mono a) :=
  .app (.app v (.con 1)) (.con 0)

theorem new_order (m : HOM.Matching) : (New (arrows m.parameters)).order = 5 := by
  change max 3 (max 2 (mono (arrows m.parameters)).order) = 5
  rw [Scan.degree,m.fifth]
  rfl

theorem row_holds (r : HOM.Row ts) (v : GTm [] (arrows ts)) :
    r.Holds v ↔ GroundConversion.ev (HOM.Surface.left r)
      (GroundConversion.ext (GroundConversion.ev v GroundConversion.emptyEnv)
        GroundConversion.emptyEnv) = r.target.toNat := by
  have k := GroundConversion.ev_sub (HOM.Surface.left r) (HOM.Surface.replacement v)
    GroundConversion.emptyEnv
    (GroundConversion.ext (GroundConversion.ev v GroundConversion.emptyEnv) GroundConversion.emptyEnv)
    (by intro _ i; cases i with
      | z => rfl
      | s i => cases i)
  rw [HOM.Surface.left,HOM.Surface.feed_sub] at k
  rw [HOM.Row.holds_iff,HOM.Surface.left,← k]
  rfl

end Matching.Fixed
