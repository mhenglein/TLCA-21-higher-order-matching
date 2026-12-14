import AdvPlanWire

/-! A literal plan satisfies every calibration. A game demands
the identity wire only when the plan wins at the prescribed profile. -/
namespace Matching.Adversary.Arena.Code

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}
variable {B : Board (Fin d)} {P : Palette (Fin d)} {a : Act}
  {s t : State d} {u : Replies d} {v : Port (Fin d)} {w : Children (Fin d)}

theorem verify_ok {f x y} (p : x = one) (q : y = one) (h : f one = one) :
    verify f x y one = one := by
  subst x; subst y
  exact (mul_cold _ _).mpr ⟨rfl,h⟩

theorem wire_same (p : Plan n) (c : Fin d) : wire B P p (same c) one = one := by
  induction p with
  | stop => exact (mul_cold _ _).mpr ⟨rfl,same_port _⟩
  | step a i j w ih =>
    have h : wire B P w (more (same c) (c,c)) one = one := by
      unfold same
      rw [more_constant]
      exact ih
    exact verify_ok (same_port c) (same_port c) h

theorem wire_group (p : Plan n) (c : Fin d) (x : Env (Fin d) n) :
    wire B P p (group c x) one = one := by
  induction p with
  | stop i => exact (mul_cold _ _).mpr ⟨rfl,group_port c (x i)⟩
  | step a i j w ih =>
    exact verify_ok (group_port c (x i)) (group_port c (x j))
      (product_unit (v := children (wire B P w) (group c x)) (fun z => ih (bind x z)) P.pairs)

theorem wire_game (p : Plan n) (b : Bool) (x : Env (Fin d) n)
    (h : plays (B.game b) p x) : wire B P p (game b x) = id := by
  induction p with
  | stop i =>
    funext z
    apply (singleton_port (.game b) (x i)
      (fun j => pick ((B.game b).accept j) z)).trans
    change (B.game b).accept (x i) = true at h
    rw [h]
    rfl
  | step a i j w ih =>
    obtain ⟨f,e,k⟩ := h
    let v := children (wire B P w) (game b x)
    have l (z) : v (f z) = id := ih _ (k z)
    funext z
    let m (q) := fun t => entry v ((B.game b).next a q t) z
    apply (singleton_port (.game b) (x i)
      (fun q => port (.game b) (x j) (m q))).trans
    apply (singleton_port (.game b) (x j) (m (x i))).trans
    unfold m
    rw [e,entry,l,l]
    rfl

theorem play_pass (p : Plan n) {q : Demand (Fin d) n}
    (h : ∀ b x, q b x → plays (B.game b) p x) : Pass B q (wire B P p) := by
  constructor
  · intro r k
    cases k with
    | high => rw [wire_hi]; exact id_fix
    | low => rw [wire_lo]; exact id_fix
    | mix => rw [wire_mix]; exact id_fix
    | game b x e => rw [wire_game p b x (h b x e)]; exact id_fix
  · intro r k
    cases k with
    | same => exact wire_same _ _
    | group => exact wire_group _ _ _
  · rw [wire_kill]
    rfl

end Matching.Adversary.Arena.Code
