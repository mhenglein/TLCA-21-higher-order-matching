import TwinObstruction

/-! Two tests of the enclosing V suffice to reconstruct the
whole environment. Access to V goes beyond the inner gate
interface. Both tests give a constant on the last trial, so they
do not split the whole group by selecting a side everywhere. -/
namespace Matching.Twin

open Examples
open Counting (D R)
open Choice (Duo)

abbrev Bin := A ⇒ A ⇒ A
abbrev Low := [Bin,Bin,D,A]

def probe (b : Bool) : Tm Params Bin :=
  .lam (.lam (.app (.app (.var (.vs (.vs top.v)))
    (.lam (.lam (.var (.vs (.vs (.vs .vz)))))))
    (.lam (.lam (.app (if b then .var (.vs .vz) else .var .vz) (.var (.vs (.vs .vz))))))))

def encode : Sub Low Params :=
  push (probe true) (push (probe false) (push (.var top.h) (push (.var top.x) empty)))

def choose (g : Var Γ Bin) (t u : Tm Γ A) : Tm Γ A :=
  .app (.app (.var g) t) u

def applyTwo (f : Tm (a :: a :: Γ) (a ⇒ a ⇒ A)) : Tm (a :: a :: Γ) A :=
  .app (.app f (.var (.vs .vz))) (.var .vz)

def caller : Tm Low J :=
  .lam (.lam (choose (.vs (.vs .vz)) (applyTwo countLeft)
    (choose (.vs (.vs (.vs .vz))) (applyTwo countRight) (applyTwo repeatCall))))

def pair : Tm Low Duo :=
  .lam (.lam (choose (.vs (.vs (.vs .vz))) (applyTwo Choice.rightDuo)
    (applyTwo Choice.leftDuo)))

def side : Tm Low S :=
  .lam (.lam (.lam (choose (.vs (.vs (.vs (.vs .vz)))) (.app (.var (.vs .vz)) (.var .vz))
    (.app (.var (.vs (.vs .vz))) (.var .vz)))))

def decodeAll : Sub Params Low :=
  push repeatCall (push caller (push pair (push side
    (push (.var (.vs (.vs .vz))) (push (.var (.vs (.vs (.vs .vz)))) empty)))))

def Recovers (σ : Sub Params External) :=
  ∀ {a} (j : Var Params a), Conv (sub σ (sub encode (decodeAll j))) (σ j)

theorem recovery (σ : Sub Params External)
    (v : Conv (sub σ (sub encode caller)) (σ top.v))
    (y : Conv (sub σ (sub encode pair)) (σ top.y))
    (s : Conv (sub σ (sub encode side)) (σ top.s))
    (c : σ top.c = repeatCall) : Recovers σ := by
  intro a j
  cases j with
  | vz =>
    change Conv _ (σ top.c)
    rw [c]
    exact conv_iff.mpr rfl
  | vs j =>
    cases j with
    | vz => exact v
    | vs j =>
      cases j with
      | vz => exact y
      | vs j =>
        cases j with
        | vz => exact s
        | vs j =>
          cases j with
          | vz => exact .refl _
          | vs j =>
            cases j with
            | vz => exact .refl _
            | vs j => cases j

theorem restored (s : Test) : Recovers s.give := by
  cases s <;> exact recovery _ (conv_iff.mpr rfl) (conv_iff.mpr rfl) (conv_iff.mpr rfl) rfl

theorem restored_blind : Recovers blackout :=
  recovery _ (conv_iff.mpr rfl) (conv_iff.mpr rfl) (conv_iff.mpr rfl) rfl

theorem Recovers.any {σ : Sub Params External} (h : Recovers σ) (t : Tm Params a) :
    Conv (sub σ (sub encode (sub decodeAll t))) (sub σ t) := by
  apply conv_iff.mpr
  simp only [nf,eval_sub]
  have e : (fun {a} (j : Var Params a) =>
      eval rigid (fun x => eval rigid (fun i => eval rigid reflectVars (σ i)) (encode x))
        (decodeAll j)) = (fun {a} (i : Var Params a) => eval rigid reflectVars (σ i)) := by
    funext b j
    have q := (h j).semantic rigid reflectVars
    simp only [eval_sub] at q
    exact q
  rw [e]

theorem joint (t : Tm Params A) : Works (sub encode (sub decodeAll t)) ↔ Works t := by
  constructor
  · intro p
    exact ⟨fun s => (Recovers.any (restored s) t).symm.trans (p.1 s),
      (Recovers.any restored_blind t).symm.trans p.2⟩
  · intro p
    exact ⟨fun s => (Recovers.any (restored s) t).trans (p.1 s),
      (Recovers.any restored_blind t).trans p.2⟩

end Matching.Twin
