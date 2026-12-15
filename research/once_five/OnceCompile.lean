import OnceRaw

/-! Specialization by argument depth.
The relation tests functions under extensions by ground variables.
At order two we can recover a representative without adding any
function variables. -/
namespace Matching.OnceFive
open Ground
variable {Γ Δ Ξ : Ctx} {a b : Ty} {P : Problem} {n j : Nat}

def Red (P : Problem) (j : Nat) : (a : Ty) → {Γ : Ctx} → Tm Γ a → Prop
  | .atom i, _, t => Ty.atom i ∈ P.palette → Can P j t
  | a ⇒ b, Γ, t => ∀ {Δ : Ctx} (ρ : Ren Γ Δ), Δ ⊆ P.palette →
      (higher Δ).length ≤ (higher Γ).length →
      ∀ u : Tm Δ a, Red P j a u → Red P j b (.app (ren ρ t) u)

theorem Red.weaken {t : Tm Γ a} (h : Red P j a t)
    (ρ : Ren Γ Δ) (e : (higher Δ).length ≤ (higher Γ).length) :
    Red P j a (ren ρ t) := by
  cases a with
  | atom => exact fun m => (h m).renamed ρ
  | arr =>
    rw [Red] at h ⊢
    intro Ξ τ k q
    rw [ren_ren]
    exact h _ k (Nat.le_trans q e)

theorem Red.conv {t u : Tm Γ a} (h : Red P j a u) (e : Conv t u) :
    Red P j a t := by
  induction a generalizing Γ with
  | atom => exact fun m => (h m).conv e
  | arr a b _ ih =>
    rw [Red] at h ⊢
    intro Δ ρ k q s r
    exact ih (h ρ k q s r) (.app (e.rename ρ) (.refl s))

theorem Red.apply {t : Tm Γ (a ⇒ b)} {u : Tm Γ a}
    (h : Red P j (a ⇒ b) t) (c : Γ ⊆ P.palette) (s : Red P j a u) :
    Red P j b (.app t u) := by
  rw [Red] at h
  have r := h (fun i => i) c (Nat.le_refl _) u s
  rw [ren_id] at r
  exact r

theorem extendCtx (c : Γ ⊆ P.palette) (m : a ∈ P.palette) : a :: Γ ⊆ P.palette :=
  List.cons_subset.mpr ⟨m,c⟩

theorem low (z : Stable P n j) (a : Ty) :
    ∀ {Γ : Ctx} {t : Tm Γ a}, Room P n Γ → a ∈ P.palette →
    (a.order ≤ 2 → Red P j a t → Can P j t) ∧
    (a.order ≤ 3 → Can P j t → Red P j a t) := by
  induction a with
  | atom => exact fun _ m => ⟨fun _ h => h m,fun _ h _ => h⟩
  | arr a b l r =>
    intro Γ t g m
    obtain ⟨ma,mb⟩ := palette_closed m
    constructor
    · intro o h
      obtain ⟨p,q⟩ := Nat.max_le.mp o
      have s : (higher (a :: Γ)).length ≤ (higher Γ).length := by
        rw [higher_cons,free_first a (by omega),Nat.add_zero]; exact Nat.le_refl _
      have u : Room P n (a :: Γ) := ⟨extendCtx g.1 ma,Nat.le_trans s g.2⟩
      have v := (l u ma).2 (by omega) (pack z u ma (.var .vz))
      rw [Red] at h
      exact (bind z g m ((r u mb).1 q (h shift u.1 s _ v))).conv (.eta _)
    · intro o h
      obtain ⟨p,q⟩ := Nat.max_le.mp o
      rw [Red]
      intro Δ ρ k e v hv
      have d : Room P n Δ := ⟨k,Nat.le_trans e g.2⟩
      exact (r d mb).2 q (combine z d m (h.renamed ρ) ((l d ma).1 (by omega) hv))

theorem spare_red (z : Stable P n j) (g : Room P n Γ) (a : Ty) :
    Red P j a (spare Γ a) := by
  induction a generalizing Γ with
  | atom => exact fun m => pack z g m .con
  | arr a b _ ih =>
    rw [Red]
    intro Δ ρ k q s _
    rw [ren_spare]
    exact (ih ⟨k,Nat.le_trans q g.2⟩).conv (app_spare s)

theorem pure_red (z : Stable P n j) (t : Tm Γ a) (σ : Sub Γ Δ)
    (g : Room P n Δ) (h : ∀ {b} (x : Var Γ b), Red P j b (σ x)) :
    Red P j a (sub σ (trim [] t)) := by
  induction t generalizing Δ with
  | var x => exact h x
  | con =>
    simp only [trim,List.not_mem_nil,ite_false,sub_spare]
    exact spare_red z g _
  | app _ _ l r => exact Red.apply (l σ g h) g.1 (r σ g h)
  | lam t ih =>
    rw [trim,sub,Red]
    intro Ξ ρ k q s hs
    rw [ren]
    apply Red.conv _ (Conv.beta _ s)
    rw [under_lam]
    apply ih _ ⟨k,Nat.le_trans q g.2⟩
    intro b x
    cases x with
    | vz => exact hs
    | vs x => exact (h x).weaken ρ q

/-- Select the first substitution at retained depths, the second at
all other depths. Locally bound variables are lifted in both. -/
def mix (K : List Nat) : {Γ Δ : Ctx} → {a : Ty} → Nat → Tm Γ a →
    Sub Γ Δ → Sub Γ Δ → Tm Δ a
  | _, _, _, d, .var x, σ, τ => if d ∈ K then σ x else τ x
  | _, _, _, _, .con i, _, _ => .con i
  | _, _, _, d, .app f s, σ, τ => .app (mix K d f σ τ) (mix K (d+1) s σ τ)
  | _, _, _, d, .lam t, σ, τ => .lam (mix K d t (slift σ) (slift τ))

variable {K : List Nat} {d : Nat}

theorem mix_sub (t : Tm Γ a) (σ τ : Sub Γ Δ) (δ : Sub Δ Ξ) :
    sub δ (mix K d t σ τ) =
      mix K d t (fun i => sub δ (σ i)) (fun i => sub δ (τ i)) := by
  induction t generalizing Δ Ξ d with
  | var => simp only [mix]; split <;> rfl
  | con => rfl
  | app _ _ l r => simp only [mix,sub,l,r]
  | lam t ih =>
    simp only [mix,sub,ih]
    congr 2 <;> funext _ i <;> cases i
    all_goals first | rfl | simp only [slift,sub_ren,ren_sub,shift]

theorem beta_mix (t : Tm (a :: Γ) b) (σ τ : Sub Γ Δ) (ρ : Ren Δ Ξ) (s : Tm Ξ a) :
    Conv (.app (ren ρ (mix K d (.lam t) σ τ)) s)
      (mix K d t (push s (fun i => ren ρ (σ i))) (push s (fun i => ren ρ (τ i)))) := by
  rw [mix,ren]
  apply (Conv.beta _ _).trans
  have h (u : Tm (a :: Δ) b) : sub (single s) (ren (rlift ρ) u) =
      sub (push s (fun i => Tm.var (ρ i))) u := by
    rw [sub_ren]; congr 1; funext _ i; cases i <;> rfl
  rw [h,mix_sub]
  have e (v : Sub Γ Δ) :
      (fun {c} (i : Var (a :: Γ) c) => sub (push s (fun i => Tm.var (ρ i))) (slift v i)) =
        @push _ _ a s (fun i => ren ρ (v i)) := by
    funext c i
    cases i with
    | vz => rfl
    | vs i =>
      rw [slift,sub_ren,push]
      exact (sub_ren (v i) ρ vars).symm.trans (sub_id _)
  rw [e σ,e τ]
  exact .refl _

end Matching.OnceFive
