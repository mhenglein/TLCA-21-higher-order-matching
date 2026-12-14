import StretchPlug

namespace Matching.StretchOps

open Callback (O D K H G Iter Vec Block feed raise closeBlock)
open Visibility
open TraceCut (Fits)
open Callback (PartialFit fit_app)

variable {Γ Δ : Ctx} {a b : Ty} {n i r m : Nat}

theorem fits_supply (x : Vec r (Tm Γ (O i))) (v : ∀ j, Fits n (x j)) (h : count Γ + 1 ≤ n) :
    Fits n (supply x) := by
  have d : count Γ ≤ n := Nat.le_trans (Nat.le_succ _) h
  have q : count (G i r :: Γ) ≤ n := by
    rw [step_count]
    apply Nat.le_trans _ h
    apply Nat.add_le_add_left
    cases G i r <;> simp [Ground.charge]
  have z (j : Fin r) : Fits n (ren (shift (a := G i r)) (x j)) :=
    ⟨(Cellular.keeps _ _).1 (v j).1,Live.ren_narrow _ _ (v j).2⟩
  have normal {a b : Ty} {m : Nat} (f : Tm (G i r :: Γ) (Iter a b m)) (t : Vec m (Tm (G i r :: Γ) a))
      (p : Head f) (u : Live.narrow n f = true) (k : ∀ j, Fits n (t j)) :
      Head (feed f t) ∧ Live.narrow n (feed f t) = true := by
    induction m with
    | zero => exact ⟨p,u⟩
    | succ m ih =>
      exact ih (.app f (t 0)) (fun j => t j.succ)
        (.app p (k 0).1) (fit_app q u (k 0).2) (fun _ => k _)
  have w := normal (a := O i) (b := O i) (m := r) (.var .vz) _
    (.var _) (Cellular.within _ q) z
  exact ⟨.lam (.base w.1),(Bool.and_eq_true _ _).mpr ⟨Cellular.within _ d,w.2⟩⟩

theorem lift_projection (y : Var Γ (Signal i r m)) (ρ : Ren Γ Δ) (x : Vec r (Tm Δ (O i))) :
    Conv (feed (ren ρ (projection y)) x)
      (feed (.var (ρ y)) (fun _ => supply x)) := by
  apply converted
  intro e
  rw (config := { transparency := .default })
    [eval_feed,eval_ren,eval_projection,mkG,poured,eval_feed]
  unfold obsGate
  apply congrArg (play (i := i) (r := r) (m := m) (e (ρ y)))
  funext j
  exact (eval_supply _ _).symm

theorem Plug.project (y : Var Γ (Signal i r m)) : Plug (projection y) := by
  intro Δ ρ n h
  apply partial_feed (a := O i) (b := O i)
  intro v q
  have f := Plug.direct y ρ h
  exact (f.feed _ (fun _ => fits_supply _ q h)).congr (lift_projection _ _ _)

end Matching.StretchOps
