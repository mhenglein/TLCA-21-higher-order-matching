import CallbackCurry

/-! Realize the bounded scan as a typed term. The auxiliary
variables have ground arguments only. -/
namespace Matching.Callback

abbrev Panel (Γ : Ctx) (i m : Nat) := Word m → Var Γ (G i m)
abbrev Ports (Γ : Ctx) (i m : Nat) := Vec m (Var Γ (K i))

variable {Γ Δ : Ctx} {m i : Nat}

def straight (k : Var Γ (K i)) : Tm Γ (O i) :=
  .app (.var k) (.lam (.var .vz))

def point (v : Ports Γ i m) (j : Fin m) (x : Tm Γ (O i)) (p : Fin m) :=
  if p = j then x else straight (v p)

def drive {i m : Nat} : (n : Nat) → {Γ : Ctx} → Panel Γ i m → Ports Γ i m →
    Fin m → Word m → Tm Γ (O i) → Tm Γ (O i)
  | 0, _, g, v, j, s, x =>
      feed (a := O i) (b := O i) (.var (g s)) (point v j x)
  | n+1, _, g, v, j, s, x =>
      feed (a := O i) (b := O i) (.var (g s)) fun p =>
        if p ∈ s then point v j x p
        else .app (.var (v p)) (.lam
          (drive n (fun t => .vs (g t)) (fun k => .vs (v k)) j (p :: s)
            (if p = j then .var .vz else ren shift x)))

def program (g : Panel Γ i m) (j : Fin m) : Tm Γ (H i m) :=
  closeBlock (a := K i) m (drive m (fun s => raise (K i) m (g s))
    (bound (K i) m) j [] (straight (bound (K i) m j)))

def loadG (e : Env Γ) (g : Panel Γ i m) : Gates m :=
  fun s => gate (i := i) (e (g s))

def loadR (e : Env Γ) (v : Ports Γ i m) : Row m := fun p => e (v p)

variable {c : Bool} {A : Sig}

theorem run_point (e : Env Γ) (v : Ports Γ i m) (j : Fin m) (x : Tm Γ (O i)) (p : Fin m) :
    value c e (point v j x p) = answer (loadR e v) j (value c e x) p := by
  unfold point answer
  by_cases h : p = j
  · rw [ite_eq_left h]; exact (ite_eq_left h).symm
  · rw [ite_eq_right h]; exact (ite_eq_right h).symm

theorem point_clean (v : Ports Γ i m) (j : Fin m) {x : Tm Γ (O i)}
    (u : CompleteHead.Clean A true x) (p : Fin m) :
    CompleteHead.Clean A true (point v j x p) := by
  unfold point
  split
  · exact u
  · exact ⟨⟨.inr ⟨_,rfl⟩,.inl rfl,.inr ⟨_,rfl⟩⟩,trivial,trivial⟩

theorem clean_drive (n : Nat) (g : Panel Γ i m) (v : Ports Γ i m) (j : Fin m) (s : Word m)
    {x : Tm Γ (O i)} (u : CompleteHead.Clean A true x) :
    CompleteHead.Clean A true (drive n g v j s x) := by
  have ready {Γ : Ctx} (z : Var Γ (G i m)) (w : Vec m (Tm Γ (O i)))
      (p : ∀ j, CompleteHead.Clean A true (w j)) :
      CompleteHead.Clean A true (feed (a := O i) (b := O i) (.var z) w) := by
    have h := clean_feed (a := O i) (b := O i) (f := .var z) ⟨.inl rfl,trivial⟩ p
    exact ⟨CompleteHead.at_atom h.1,h.2⟩
  induction n generalizing Γ s with
  | zero => exact ready _ _ (point_clean v j u)
  | succ n ih =>
    rw [drive]
    apply ready
    intro p
    split
    · exact point_clean v j u _
    · have l : CompleteHead.Clean A true
          (if p = j then (.var .vz : Tm (O i :: Γ) (O i)) else ren shift x) := by
        split
        · exact ⟨.inr ⟨_,rfl⟩,trivial⟩
        · exact CompleteHead.clean_ren u _
      have h := ih (fun t => .vs (g t)) (fun k => .vs (v k)) (p :: s) l
      exact ⟨⟨.inr ⟨_,rfl⟩,.inl rfl,h.1⟩,trivial,h.2⟩

theorem clean_program (A : Sig) (g : Panel Γ i m) (j : Fin m) :
    CompleteHead.Clean A true (program g j) :=
  clean_close (clean_drive _ _ _ _ _ ⟨⟨.inr ⟨_,rfl⟩,.inl rfl,.inr ⟨_,rfl⟩⟩,trivial,trivial⟩)

end Matching.Callback
