import Fourth

/-! Finite search with applications of lambdas. The bound is on contexts
in a construction with renaming, not on the final normal form. -/
namespace Matching.OnceFive
open Ground Saturation

def leaves (Γ : Ctx) (a : Ty) : List (Tm Γ a) :=
  (locals Γ).filterMap (fun p => if e : p.1 = a then some (e ▸ p.2) else none)

def abstraction (g : (Γ : Ctx) → Options Γ) (Γ : Ctx) : Options Γ
  | .atom _ => []
  | a ⇒ b => (g (a :: Γ) b).map Tm.lam

/-- A spare of each type is allowed. Only ground ones will be needed. -/
def raw (T : Ctx) : Nat → (Γ : Ctx) → Options Γ
  | 0, _, _ => []
  | k+1, Γ, a => (.con 0 :: leaves Γ a) ++ abstraction (raw T k) Γ a ++
      T.flatMap fun c => (raw T k Γ (c ⇒ a)).flatMap fun f =>
        (raw T k Γ c).map (Tm.app f)

inductive Built (T : Ctx) : Nat → {Γ : Ctx} → {a : Ty} → Tm Γ a → Prop where
  | var (x : Var Γ a) : Built T (n+1) (.var x)
  | con : Built T (n+1) (.con 0 : Tm Γ a)
  | lam {t : Tm (a :: Γ) b} : Built T n t → Built T (n+1) (.lam t)
  | app {f : Tm Γ (a ⇒ b)} {t : Tm Γ a} : a ∈ T →
      Built T n f → Built T n t → Built T (n+1) (.app f t)

variable {Γ Δ : Ctx} {a b : Ty} {P : Problem} {n j : Nat}
theorem enumerated {T : Ctx} {t : Tm Γ a} (h : Built T n t) : t ∈ raw T n Γ a := by
  induction h with
  | @var Γ a _ x =>
    rw [raw]
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ ?_))
    exact List.mem_filterMap.mpr ⟨_,locals_mem x,by simp⟩
  | con => rw [raw]; exact List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
  | lam _ ih =>
    rw [raw]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩))
  | app m _ _ l r =>
    rw [raw]
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,m,
      List.mem_flatMap.mpr ⟨_,l,List.mem_map.mpr ⟨_,r,rfl⟩⟩⟩)

theorem grow {T : Ctx} {t : Tm Γ a} (h : Built T n t) (le : n ≤ j) : Built T j t := by
  induction h generalizing j with
  | var => cases j with | zero => omega | succ => exact .var _
  | con => cases j with | zero => omega | succ => exact .con
  | lam _ ih => cases j with | zero => omega | succ => exact .lam (ih (by omega))
  | app m _ _ l r => cases j with | zero => omega | succ => exact .app m (l (by omega)) (r (by omega))

theorem move {T : Ctx} {t : Tm Γ a} (h : Built T n t)
    {σ : Sub Γ Δ} (s : Simple σ) : Built T n (sub σ t) := by
  induction h generalizing Δ with
  | var x =>
    rw [sub]
    rcases s x with ⟨y,r⟩ | ⟨i,e,r⟩
    · dsimp only at r; rw [r]; exact .var _
    · dsimp only at r; rw [r]; exact .con
  | con => exact .con
  | lam _ ih => exact .lam (ih (simple_lift s _))
  | app m _ _ l r => exact .app m (l s) (r s)

theorem rename {T : Ctx} {t : Tm Γ a} (h : Built T n t) (ρ : Ren Γ Δ) :
    Built T n (ren ρ t) := by
  induction h generalizing Δ with
  | var => exact .var _
  | con => exact .con
  | lam _ ih => exact .lam (ih _)
  | app m _ _ l r => exact .app m (l _) (r _)

def seen (P : Problem) (n j : Nat) (r : Row (frame P.rhs)) :=
  r.1 ∈ problemMenu P (widthCap P n) ∧ ∃ t : Tm r.1.1 r.1.2,
    Built P.palette j t ∧ behavior (frame P.rhs) t = r.2.2

def Stable (P : Problem) (n j : Nat) := ∀ r, seen P n (j+1) r → seen P n j r

theorem stop (P : Problem) (n : Nat) : ∃ j ≤ limit P n, Stable P n j := by
  apply stabilizes (allRows (frame P.rhs) (problemMenu P (widthCap P n))) (seen P n)
  · rintro _ _ ⟨m,t,h,e⟩
    exact ⟨m,t,grow h (Nat.le_succ _),e⟩
  · rintro _ ⟨⟨Γ,a⟩,k,f⟩ ⟨m,_⟩
    exact List.mem_flatMap.mpr ⟨_,m,List.mem_flatMap.mpr
      ⟨k,by cases k <;> simp,List.mem_map.mpr ⟨f,Table.covers _ _,rfl⟩⟩⟩

def Room (P : Problem) (n : Nat) (Γ : Ctx) :=
  Γ ⊆ P.palette ∧ (higher Γ).length ≤ n

def Can (P : Problem) (j : Nat) (t : Tm Γ a) :=
  ∃ u : Tm Γ a, Built P.palette j u ∧ Agree (frame P.rhs) t u

theorem pack (z : Stable P n j) (g : Room P n Γ) (m : a ∈ P.palette)
    {t : Tm Γ a} (l : Built P.palette (j+1) t) : Can P j t := by
  obtain ⟨Θ,r,_,σ,ρ,s,p⟩ := fit (t := t) g.1 g.2 m
  obtain ⟨_,u,h,e⟩ := z (row (frame P.rhs) (sub σ t) true)
    ⟨menu_mem r.1 r.2 m,_,move l s,rfl⟩
  change Tm Θ a at u
  have q : Agree (frame P.rhs) (sub σ t) u := by
    change behavior (frame P.rhs) u = behavior (frame P.rhs) (sub σ t) at e
    intro x y xy
    change Eqv _ _ (behavior _ (sub σ t) x) (behavior _ u y)
    rw [e]
    exact itself _ _ _ _ xy
  exact ⟨_,rename h ρ,chain p (weaken q ρ)⟩

theorem Can.renamed {t : Tm Γ a} (h : Can P j t) (ρ : Ren Γ Δ) :
    Can P j (ren ρ t) := by
  obtain ⟨_,b,q⟩ := h
  exact ⟨_,rename b ρ,weaken q ρ⟩

theorem Can.conv {t u : Tm Γ a} (h : Can P j u) (e : Conv t u) : Can P j t := by
  obtain ⟨_,b,q⟩ := h
  exact ⟨_,b,fun v w h => by rw [e.semantic]; exact q v w h⟩

theorem combine (z : Stable P n j) (g : Room P n Γ) (m : (a ⇒ b) ∈ P.palette)
    {f : Tm Γ (a ⇒ b)} {t : Tm Γ a} (l : Can P j f) (r : Can P j t) :
    Can P j (.app f t) := by
  obtain ⟨_,u,e⟩ := l
  obtain ⟨_,v,d⟩ := r
  obtain ⟨ma,mb⟩ := palette_closed m
  obtain ⟨_,w,p⟩ := pack z g mb (.app ma u v)
  exact ⟨_,w,chain (Ground.app e d) p⟩

theorem bind (z : Stable P n j) (g : Room P n Γ) (m : (a ⇒ b) ∈ P.palette)
    {t : Tm (a :: Γ) b} (l : Can P j t) : Can P j (.lam t) := by
  obtain ⟨_,u,e⟩ := l
  obtain ⟨_,w,p⟩ := pack z g m (.lam u)
  exact ⟨_,w,chain (Ground.lam e) p⟩

end Matching.OnceFive
