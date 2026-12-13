import Positive

namespace Matching.Positive

inductive Args (Γ : Ctx) : Ty → Type
  | stop : Args Γ (.atom i)
  | more : Tm Γ a → Args Γ b → Args Γ (a ⇒ b)

variable {a b : Ty} {Γ Δ : Ctx} {F : Frame}

def fill : {a : Ty} → Args Γ a → Tm Γ a → Tm Γ (.atom a.result)
  | _, .stop, t => t
  | .arr _ b, .more u s, t => fill (a := b) s (.app t u)

def run (F : Frame) : {a : Ty} → Args Γ a → F.Value a → F.Base 0
  | _, .stop, x => x
  | _, .more u s, x => run F s (x (F.denote u))

theorem run_fill (F : Frame) (s : Args Γ a) (t : Tm Γ a) :
    F.denote (fill s t) = run F s (F.denote t) := by
  induction s with
  | stop => rfl
  | more u s ih => exact ih (.app t u)

def AllTests (F : Frame) (a : Ty) (Γ : Ctx) (x y : F.Value a) :=
  ∀ {Δ : Ctx} (ρ : Ren Γ Δ), Weak ρ → ∀ s : Args Δ a,
    Extends (F.read (run F s x) Δ.length) (F.read (run F s y) Δ.length)

/-- Comparing functions on the same syntactic arguments suffices. Only
    the proposed replacement must be syntactically definable in this step. -/
theorem promote (t : Tm Γ a) (x : F.Value a) (p : AllTests F a Γ x (F.denote t)) :
    Preserves F a Γ x (F.denote t) := by
  induction a generalizing Γ with
  | atom i =>
    rw [Preserves]
    exact fun ρ h => p ρ h .stop
  | arr a b _ ih =>
    rw [Preserves]
    intro Δ ρ h u v z
    have same : AllTests F b Δ (x (F.denote u)) (F.denote (.app (ren ρ t) u)) := by
      intro Ξ τ k s
      have r := p _ (h.comp k) (.more (ren τ u) s)
      rw [run,run,kept F u τ k] at r
      have e : F.denote (.app (ren ρ t) u) = (F.denote t) (F.denote u) := by
        change (F.denote (ren ρ t)) (F.denote u) = _
        rw [kept F _ _ h]
      rw [e]
      exact r
    have f := ih _ _ same
    have q := @identity _ _ F t
    rw [Preserves] at q
    have e : F.denote (.app (ren ρ t) u) = (F.denote t) (F.denote u) := by
      change (F.denote (ren ρ t)) (F.denote u) = _
      rw [kept F _ _ h]
    rw [e] at f
    exact transitive f (q ρ h u v z)

structure Probe (a : Ty) where
  ctx : Ctx
  args : Args ctx a

def top : Ren [] Γ := fun i => nomatch i
theorem top_weak : Weak (top (Γ := Γ)) := by intro _ i; cases i

def ask (p : Probe a) (t : Tm [] a) :=
  fill p.args (ren top t)

theorem observed (F : Frame) (p : Probe a) (t : Tm [] a) :
    F.observe (ask p t) = F.read (run F p.args (F.denote t)) p.ctx.length := by
  change F.read (F.denote (fill p.args (ren top t))) p.ctx.length = _
  rw [run_fill,kept F _ _ top_weak]

abbrev Key (F : Frame) (a : Ty) := F.Value (a ⇒ .atom 0) × Fin F.limit

def keys (F : Frame) (a : Ty) : Table (Key F a) :=
  (F.table (a ⇒ .atom 0)).product
    (Table.ofList (List.finRange F.limit) List.mem_finRange)

def Captures (F : Frame) (t : Tm [] a) (k : Key F a) (p : Probe a) :=
  run F p.args = k.1 ∧ p.ctx.length = k.2.val ∧ ∃ c, F.observe (ask p t) = some c

theorem sample {X Y : Type} (l : List X) (R : X → Y → Prop) :
    ∃ ps : List Y, ps.length ≤ l.length ∧
      (∀ p ∈ ps, ∃ k, R k p) ∧
      (∀ k ∈ l, (∃ p, R k p) → ∃ p ∈ ps, R k p) := by
  induction l with
  | nil => exact ⟨[],Nat.le_refl _,by simp,by simp⟩
  | cons x xs ih =>
    obtain ⟨ps,d,m,w⟩ := ih
    by_cases h : ∃ p, R x p
    · obtain ⟨p,h⟩ := h
      refine ⟨p :: ps,Nat.succ_le_succ d,?_,?_⟩
      · intro q e
        rcases List.mem_cons.mp e with rfl | i
        · exact ⟨x,h⟩
        · exact m _ i
      · intro k e y
        rcases List.mem_cons.mp e with rfl | i
        · exact ⟨p,List.mem_cons_self,h⟩
        obtain ⟨q,j,g⟩ := w _ i y
        exact ⟨q,List.mem_cons_of_mem _ j,g⟩
    · refine ⟨ps,Nat.le_succ_of_le d,m,?_⟩
      intro k e y
      rcases List.mem_cons.mp e with rfl | i
      · exact False.elim (h y)
      · exact w _ i y

def PositiveSuite (F : Frame) (t : Tm [] a) (ps : List (Probe a)) :=
  ps.length ≤ (keys F a).rows.length ∧
    ∀ p ∈ ps, p.ctx.length < F.limit ∧ nf (ask p t) ∈ F.pool

def Passes (t u : Tm [] a) (ps : List (Probe a)) :=
  ∀ p ∈ ps, Conv (ask p t) (ask p u)

theorem finite_tests (F : Frame) (t : Tm [] a) :
    ∃ ps : List (Probe a), PositiveSuite F t ps ∧
      ∀ u : Tm [] a, Passes t u ps → Preserves F a [] (F.denote t) (F.denote u) := by
  obtain ⟨ps,d,g,w⟩ := sample (keys F a).rows (Captures F t)
  refine ⟨ps,⟨d,?_⟩,?_⟩
  · intro p m
    obtain ⟨k,_,e,c,h⟩ := g p m
    have hc := (F.accurate_nf _).1 c h
    have z : c ∈ F.pool := by
      rw [observed,Frame.read] at h
      split at h
      · obtain ⟨q,_,rfl⟩ := Option.map_eq_some_iff.mp h
        exact q.property
      · cases h
    exact ⟨e ▸ k.2.isLt,hc ▸ z⟩
  · intro u pass
    apply promote
    intro Δ ρ hr s c h
    have l : Δ.length < F.limit := by
      rw [Frame.read] at h
      split at h
      · assumption
      · cases h
    let k : Key F a := (run F s,⟨Δ.length,l⟩)
    have m : Captures F t k ⟨Δ,s⟩ :=
      ⟨rfl,rfl,c,(observed F _ _).trans h⟩
    obtain ⟨p,i,z,e,_⟩ := w k ((keys F a).covers k) ⟨_,m⟩
    have same : F.denote (ask p t) = F.denote (ask p u) := (pass _ i).semantic _ _
    have eq : F.observe (ask p t) = F.observe (ask p u) :=
      congrArg (fun x => F.read x p.ctx.length) same
    rw [observed,observed,z,e] at eq
    exact eq.symm.trans h

end Matching.Positive
