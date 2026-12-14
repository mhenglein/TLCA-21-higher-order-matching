import CompleteHeadCheck

/-! Propose the completion by merging syntactic calls indexed by
the level of the unknown and the position in its argument list.
The verifier separately checks it against all actual calls. -/
namespace Matching.CompleteHead

variable {Γ Δ : Ctx} {a b : Ty} {r : Kinds Γ} {ι : Keep Γ Δ} {q : Bool} {K : Sig}

theorem clean_spare (K : Sig) (Γ : Ctx) (a : Ty) (q : Bool) : Clean K q (spare Γ a) := by
  induction a generalizing Γ q with
  | atom => exact ⟨Or.inr ⟨_,rfl⟩,Or.inr ⟨_,rfl,rfl⟩⟩
  | arr a _ _ ih => exact ih (a :: Γ) true

theorem clean_image {t : Tm Γ a} {u : Tm Δ a} (l : Ready q t) (eq : image r ι t = some u) :
    Clean K q u := by
  induction t generalizing q Δ with
  | var x =>
    simp only [image] at eq
    split at eq
    · cases eq; exact clean_spare _ _ _ _
    · obtain ⟨y,_,rfl⟩ := Option.map_eq_some_iff.mp eq
      exact ⟨l,trivial⟩
  | con => cases eq; exact clean_spare _ _ _ _
  | lam _ ih =>
    obtain ⟨w,h,rfl⟩ := Option.map_eq_some_iff.mp eq
    exact ih (q := true) l h
  | app _ _ ih iu =>
    simp only [image] at eq
    split at eq
    · cases eq; exact clean_spare _ _ _ _
    · obtain ⟨x,h,w⟩ := Option.bind_eq_some_iff.mp eq
      obtain ⟨y,z,rfl⟩ := Option.map_eq_some_iff.mp w
      have f := ih l.2.1 h
      have s := iu l.2.2 z
      exact ⟨⟨l.1,f.1,s.1⟩,f.2,s.2⟩

abbrev Position := Nat × Nat

def position : {Γ : Ctx} → {a : Ty} → Tm Γ a → Option Position
  | _, _, .var x => some (x.level,0)
  | _, _, .app f _ => (position f).map fun p => (p.1,p.2+1)
  | _, _, _ => none

def propose (a : Ty) (key : Position) (f : Tm Γ (b ⇒ c)) (t : Tm Γ b) : Slot a :=
  if position f = some key then
    if h : b = a then h ▸ image (fun _ => .rigid) exclude t else none
  else none

def scan (b : Ty) (key : Position) : {Γ : Ctx} → {a : Ty} → Tm Γ a → Slot b
  | _, _, .var _ | _, _, .con _ => none
  | _, _, .lam t => scan b key t
  | _, _, .app f t => merge (propose b key f t) (merge (scan b key f) (scan b key t))

theorem suitable_none : Suitable K (none : Slot a) := by intro _ e; cases e

theorem scan_good {t : Tm Γ a} (l : Ready q t) (b : Ty) (key : Position) :
    Suitable K (scan b key t) := by
  induction t generalizing q with
  | var | con => exact suitable_none
  | lam _ ih => exact ih (q := true) l
  | app f t ih iu =>
    rw [scan]
    have h : Suitable K (propose b key f t) := by
      unfold propose
      split
      · split
        · next e =>
          subst b
          exact fun _ h => clean_image l.2.2 h
        · exact suitable_none
      · exact suitable_none
    exact suitable_merge h (suitable_merge (ih l.2.1) (iu l.2.2))

end Matching.CompleteHead
