import TwinForce

namespace Matching.Twin

open Examples
open Counting (D)
open Choice (Duo)
open TraceCut (Trial)

def identity : Tm Γ D := .lam (.var .vz)

def applyC (j : Var Γ K) : Tm Γ D :=
  .lam (.app (.app (.var (.vs j)) (.lam (.var (.vs .vz)))) identity)

def repeatCall : Tm Γ J :=
  .lam (.lam (.app (.app (.var .vz) identity)
    (.lam (.app (.app (.var (.vs .vz)) (applyC (.vs (.vs .vz))))
      (.lam (.var (.vs .vz)))))))

def countLeft : Tm Γ J :=
  .lam (.lam (.app (.app (.var .vz) (applyC (.vs .vz))) identity))

def countRight : Tm Γ J :=
  .lam (.lam (.app (.app (.var .vz) identity) (applyC (.vs .vz))))

def which (b : Bool) : Tm Γ S :=
  if b then .lam (.lam (eta (.vs .vz))) else .lam (.lam (eta .vz))

def Test.operator : Test → Tm Γ J
  | .order => repeatCall
  | .count => countLeft
  | .other => countRight

def Test.pair (s : Test) : Tm Γ Duo :=
  if s.side then Choice.leftDuo else Choice.rightDuo

def supply (v : Tm External J) (y : Tm External Duo) (s : Tm External S) :
    Sub Params External :=
  push repeatCall (push v (push y (push s (push (.var (.vs .vz)) (push (.var .vz) empty)))))

def Test.give (s : Test) : Sub Params External :=
  supply s.operator s.pair (which s.side)

def blackout : Sub Params External :=
  supply (.lam (.lam (.con 0))) (.lam (.lam (.con 0))) (.lam (.lam (.lam (.con 0))))

def main : Tm External A := .app (.var (.vs .vz)) (.var .vz)
def trial (s : Test) : Trial Params := ⟨s.give⟩
def blind : Trial Params := ⟨blackout⟩
def group := [trial .order,trial .count,trial .other,blind]

def Works (t : Tm Params A) :=
  (∀ s : Test, Conv (sub s.give t) main) ∧ Conv (sub blackout t) (.con 0)

end Matching.Twin
