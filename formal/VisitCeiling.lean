import VisitRoute

namespace Matching.Visit

open Saturation (Form)
open StretchOps (Context Scale Alphabet scaled_head count step_count)
open Ground (expense)

def Reserve (A : Sig) (M : Nat) (ρ : Ren Γ Δ) (t : Tm Δ a) (c z : Nat) :=
  ∀ ss, Along A Γ ρ t ss → count Δ + c + ss.length * M ≤ z

variable {Γ Δ : Ctx} {a b : Ty} {q : Bool} {F : Frame} {M d c z : Nat} {A : Sig}
  {ρ : Ren Γ Δ} {t : Tm Δ a} {f : Tm Δ (a ⇒ b)}

theorem Reserve.room (h : Reserve A M ρ t c z) : count Δ ≤ z := by
  have e := h [] (.stop _ _)
  omega

theorem Reserve.left (h : Reserve A M ρ (.app f t) c z) : Reserve A M ρ f c z :=
  fun ss j => h ss (.left j)

theorem Reserve.right (h : Reserve A M ρ (.app f t) c z) : Reserve A M ρ t c z :=
  fun ss j => h ss (.right j)

theorem Reserve.enter {u : Tm (a :: Δ) b} (h : Reserve A M ρ (.lam u) c z)
    (e : Ground.charge a ≤ c) :
    Reserve A M (fun j => Var.vs (ρ j)) u (c - Ground.charge a) z := by
  intro ss j
  have := h ss (.lam j)
  rw [step_count]
  omega

theorem Valid.reserve {w : Tm Δ (.atom i)} (h : Valid F M A q w) (e : count Δ ≤ z) :
    Reserve A M sameΓ w M (band F M z) := by
  intro ss j
  exact Nat.add_le_add (Nat.add_le_add_right e _)
    (Nat.mul_le_mul_right _ (h.asLong.min.local_bound h.asLong.form h.use j h.context e))

theorem Reserve.mark {g : Tm Γ (Profile.Callback b.result k ⇒ b)} {s : Positive.Args Γ b}
    {x : Tm Δ (Profile.Callback b.result k)} (h : Reserve A M ρ (run ρ g s x) c z)
    (v : Valid F M A q (run ρ g s x)) : Reserve A M ρ x (c+M) z := by
  intro ss j
  have e := h _ (step v.asLong.form v.use j)
  rw [List.length_cons,Nat.succ_mul] at e
  omega

end Matching.Visit
