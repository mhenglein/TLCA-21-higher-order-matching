import StretchCopies

namespace Matching.StretchOps

open Callback (O D K H G Iter Vec Block feed raise closeBlock)
open Visibility
open Live (refs narrow width)

inductive Image (Γ : Ctx) : {a : Ty} → Tm Γ a → Nat → Prop
  | var (x : Var Γ a) : Image Γ (.var x) x.level
  | diag (y : Var Γ (G i (r+1))) : Image Γ (diagonal y) y.level

inductive Front (n : Nat) {Γ Δ : Ctx} : {a : Ty} → Tm Γ a → Tm Δ a → Prop
  | head {u : Tm Γ a} {v : Tm Δ a} (h : Head v) (q : narrow n v = true)
      (s : refs v ⊆ refs u) : Front n u v
  | diag {u : Tm Γ (D i)} (y : Var Δ (G i (r+1))) (s : y.level ∈ refs u) :
      Front n u (diagonal y)

def Along (σ : Sub Γ Δ) :=
  Γ.length = Δ.length ∧ ∀ {a} (x : Var Γ a), Image Δ (σ x) x.level

variable {Γ Δ : Ctx} {a b : Ty} {i n j r : Nat} {σ : Sub Γ Δ} {t : Tm Δ a}

theorem Image.shift (p : Image Δ t j) : Image (b :: Δ) (ren Matching.shift t) j := by
  cases p with
  | var x => exact .var _
  | diag y =>
    unfold diagonal duplicate
    rw [ren,Callback.feed_ren]
    exact .diag (.vs y)

theorem Along.more (p : Along σ) : Along (slift (b := a) σ) := by
  refine ⟨congrArg Nat.succ p.1,?_⟩
  intro b x
  cases x with
  | vz => rw [Var.level,p.1]; exact .var _
  | vs j => exact (p.2 j).shift

theorem Image.base (p : Image Δ t j) (x : Var Γ a) (l : j = x.level)
    (h : narrow n (.var x) = true) :
    Front n (.var x) t := by
  cases p with
  | var z =>
    have s : refs (.var z) ⊆ refs (.var x) := by
      cases a <;> simp [refs,l]
    exact .head (.var _) (decide_eq_true (Nat.le_trans (narrower s) (Live.root h))) s
  | diag y => exact .diag y (List.mem_singleton.mpr l)

end Matching.StretchOps
