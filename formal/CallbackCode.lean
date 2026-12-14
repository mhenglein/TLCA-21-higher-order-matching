import CallbackBranch

namespace Matching.Callback

variable {Γ Δ : Ctx} {a b : Ty} {m i : Nat}

def raisedRen (a : Ty) : (m : Nat) → {Γ Δ : Ctx} → Ren Γ Δ → Ren (Block a m Γ) (Block a m Δ)
  | 0, _, _, ρ => ρ
  | m+1, _, _, ρ => raisedRen a m (rlift (b := a) ρ)

theorem raise_ren (ρ : Ren Γ Δ) (x : Var Γ b) :
    raisedRen a m ρ (raise a m x) = raise a m (ρ x) := by
  induction m generalizing Γ Δ with
  | zero => rfl
  | succ m ih => exact ih (rlift ρ) (.vs x)

theorem bound_ren (ρ : Ren Γ Δ) (j : Fin m) :
    raisedRen a m ρ (bound a m j) = bound a m j := by
  induction m generalizing Γ Δ with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    cases j using Fin.cases with
    | zero => exact raise_ren (m := m) (a := a) (rlift ρ) .vz
    | succ j => exact ih (rlift ρ) j

theorem close_ren (ρ : Ren Γ Δ) (t : Tm (Block a m Γ) b) :
    ren ρ (closeBlock m t) = closeBlock m (ren (raisedRen a m ρ) t) := by
  induction m generalizing Γ Δ with
  | zero => rfl
  | succ m ih => exact congrArg Tm.lam (ih (rlift ρ) t)

theorem point_ren (ρ : Ren Γ Δ) (v : Ports Γ i m) (j : Fin m) (x : Tm Γ (O i)) (p : Fin m) :
    ren ρ (point v j x p) = point (fun k => ρ (v k)) j (ren ρ x) p := by
  unfold point
  split <;> rfl

theorem drive_ren (n : Nat) (ρ : Ren Γ Δ) (g : Panel Γ i m) (v : Ports Γ i m)
    (j : Fin m) (s : Word m) (x : Tm Γ (O i)) :
    ren ρ (drive n g v j s x) = drive n (fun t => ρ (g t)) (fun k => ρ (v k)) j s (ren ρ x) := by
  induction n generalizing Γ Δ s with
  | zero => simp only [drive,feed_ren,point_ren,ren]
  | succ n ih =>
    rw [drive,drive,feed_ren]
    apply congrArg (feed (a := O i) (b := O i) (m := m) (.var (ρ (g s))))
    funext p
    split
    · exact point_ren _ _ _ _ _
    · rw [ren,ren,ren,ih]
      split
      · rfl
      · rw [ren_ren,ren_ren]
        rfl

theorem program_ren (ρ : Ren Γ Δ) (g : Panel Γ i m) (j : Fin m) :
    ren ρ (program g j) = program (fun t => ρ (g t)) j := by
  unfold program
  rw [close_ren,drive_ren]
  simp only [raise_ren,bound_ren,straight,ren]
  rfl

end Matching.Callback
