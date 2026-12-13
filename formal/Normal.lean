import Semantics

namespace Matching

/- Canonical forms: only fully applied neutral terms at the base, lambdas at arrows. -/
mutual
  inductive Long : {Γ : Ctx} → {a : Ty} → Tm Γ a → Prop where
    | base {t : Tm Γ (.atom i)} : Head t → Long t
    | lam {t : Tm (a :: Γ) b} : Long t → Long (.lam t)
  inductive Head : {Γ : Ctx} → {a : Ty} → Tm Γ a → Prop where
    | var (x : Var Γ a) : Head (.var x)
    | con (i : Nat) : Head (.con i : Tm Γ a)
    | app {f : Tm Γ (a ⇒ b)} {s : Tm Γ a} : Head f → Long s → Head (.app f s)
end

/-- A tree with de Bruijn levels and explicit application domains. -/
inductive Code where
  | var (level : Nat)
  | con (serial : Nat)
  | app (domain : Ty) (f s : Code)
  | lam (body : Code)
  deriving DecidableEq, Repr

variable {Γ Δ Ξ : Ctx} {a b : Ty}

def Var.level : {Γ : Ctx} → {a : Ty} → Var Γ a → Nat
  | _ :: Γ, _, .vz => Γ.length
  | _, _, .vs i => i.level

theorem Var.lt (i : Var Γ a) : i.level < Γ.length := by
  induction i with
  | vz => exact Nat.lt_succ_self _
  | vs _ ih => exact Nat.lt_succ_of_lt ih

theorem Var.inj {i j : Var Γ a} (h : i.level = j.level) : i = j := by
  induction i with
  | vz =>
    cases j with
    | vz => rfl
    | vs j => exact False.elim ((Nat.ne_of_lt j.lt) h.symm)
  | vs i ih =>
    cases j with
    | vz => exact False.elim ((Nat.ne_of_lt i.lt) h)
    | vs j => exact congrArg Var.vs (ih h)

def code : {Γ : Ctx} → {a : Ty} → Tm Γ a → Code
  | _, _, .var x => .var x.level
  | _, _, .con i => .con i
  | _, _, @Tm.app _ a _ f s => .app a (code f) (code s)
  | _, _, .lam t => .lam (code t)

theorem code_inj {t u : Tm Γ a} (h : code t = code u) : t = u := by
  induction t with
  | var x =>
    cases u <;> simp only [code, Code.var.injEq, reduceCtorEq] at h
    exact congrArg Tm.var (Var.inj h)
  | con i => cases u <;> simp_all [code]
  | lam t ih =>
    cases u <;> simp only [code, Code.lam.injEq, reduceCtorEq] at h
    exact congrArg Tm.lam (ih h)
  | app f s ihf ihs =>
    cases u <;> simp only [code, Code.app.injEq, reduceCtorEq] at h
    obtain ⟨rfl,hf,hs⟩ := h
    rw [ihf hf, ihs hs]

abbrev Tree (_ : Nat) := Nat → Code
abbrev Obj := Val Tree
abbrev Spine := Nat → Code

structure Bridge (a : Ty) where
  down : Obj a → Spine
  up : Spine → Obj a

/-- Quote and reflect by structural recursion on type. -/
def bridge : (a : Ty) → Bridge a
  | .atom _ => ⟨fun v => v, fun c => c⟩
  | .arr a b =>
    let A := bridge a
    let B := bridge b
    ⟨fun f n => .lam (B.down (f (A.up (fun _ => .var n))) (n+1)),
     fun s x => B.up (fun n => .app a (s n) (A.down x n))⟩

def rigid : Constants Tree := fun a i => (bridge a).up (fun _ => .con i)
def reflectVars : Assignment Tree Γ := fun {a} x => (bridge a).up (fun _ => .var x.level)

def nf (t : Tm Γ a) : Code := (bridge a).down (eval rigid reflectVars t) Γ.length

theorem Conv.same_nf {t u : Tm Γ a} (h : Conv t u) : nf t = nf u := by
  unfold nf
  rw [h.semantic rigid reflectVars]

/-- A weakening leaves the old levels unchanged. -/
def Weak (ρ : Ren Γ Δ) := ∀ {a} (x : Var Γ a), (ρ x).level = x.level

theorem Weak.comp {ρ : Ren Γ Δ} {τ : Ren Δ Ξ} (h : Weak ρ) (k : Weak τ) :
    Weak (fun i => τ (ρ i)) := fun x => (k (ρ x)).trans (h x)

theorem weak_shift : Weak (shift : Ren Γ (a :: Γ)) := fun _ => rfl
theorem weak_id : Weak (Γ := Γ) (fun x => x) := fun _ => rfl

def Represent (t : Tm Γ a) (w : Code) :=
  ∃ u : Tm Γ a, Conv t u ∧ Long u ∧ code u = w

/-- The relation at an atom must hold beneath arbitrarily many new binders.
    At an arrow it tests every related argument in every such extension. -/
def Rel : (a : Ty) → {Γ : Ctx} → Tm Γ a → Obj a → Prop
  | .atom _, Γ, t, v => ∀ {Δ : Ctx} (ρ : Ren Γ Δ), Weak ρ →
      Represent (ren ρ t) (v Δ.length)
  | .arr a b, Γ, t, v => ∀ {Δ : Ctx} (ρ : Ren Γ Δ), Weak ρ →
      ∀ (u : Tm Δ a) (w : Obj a), Rel a u w → Rel b (.app (ren ρ t) u) (v w)

theorem Rel.weaken {t : Tm Γ a} {v : Obj a} (h : Rel a t v)
    (ρ : Ren Γ Δ) (k : Weak ρ) : Rel a (ren ρ t) v := by
  cases a <;> simp only [Rel] at h ⊢ <;> intro Ξ τ w <;>
    rw [ren_ren] <;> exact h _ (k.comp w)

theorem Rel.conv {t u : Tm Γ a} {v : Obj a} (e : Conv t u)
    (h : Rel a u v) : Rel a t v := by
  induction a generalizing Γ with
  | atom _ =>
    rw [Rel] at h ⊢
    intro Δ ρ k
    obtain ⟨s, p, l, r⟩ := h ρ k
    exact ⟨s, (e.rename ρ).trans p, l, r⟩
  | arr a b _ ih =>
    rw [Rel] at h ⊢
    intro Δ ρ k s w hw
    exact ih (.app (e.rename ρ) (.refl s)) (h ρ k s w hw)

def Neutral (t : Tm Γ a) (s : Spine) :=
  ∀ {Δ : Ctx} (ρ : Ren Γ Δ), Weak ρ →
    ∃ u : Tm Δ a, Conv (ren ρ t) u ∧ Head u ∧ code u = s Δ.length

theorem readback (a : Ty) :
    (∀ {Γ : Ctx} (t : Tm Γ a) (v : Obj a), Rel a t v →
      Represent t ((bridge a).down v Γ.length)) ∧
    (∀ {Γ : Ctx} (t : Tm Γ a) (s : Spine), Neutral t s →
      Rel a t ((bridge a).up s)) := by
  induction a with
  | atom i =>
    constructor
    · intro Γ t v h
      rw [Rel] at h
      have p := h _ weak_id
      rw [ren_id] at p
      exact p
    · intro Γ t s h
      rw [Rel]
      intro Δ ρ k
      obtain ⟨u, e, l, r⟩ := h ρ k
      exact ⟨u, e, .base l, r⟩
  | arr a b ha hb =>
    constructor
    · intro Γ t v h
      rw [Rel] at h
      have x : Neutral (.var (.vz : Var (a :: Γ) a)) (fun _ => .var Γ.length) := by
        intro Δ ρ k
        exact ⟨.var (ρ .vz), .refl _, .var _, congrArg Code.var (k .vz)⟩
      obtain ⟨u, e, l, r⟩ := hb.1 _ _ (h (shift : Ren Γ (a :: Γ)) weak_shift _ _ (ha.2 (.var .vz) (fun _ => .var Γ.length) @x))
      exact ⟨.lam u, (Conv.eta t).trans (.lam e), .lam l, congrArg Code.lam r⟩
    · intro Γ t s h
      rw [Rel]
      intro Δ ρ k u w hw
      apply hb.2 _ (fun n => .app a (s n) ((bridge a).down w n))
      intro Ξ τ j
      obtain ⟨f, e, l, r⟩ := h _ (k.comp j)
      obtain ⟨z, e', l', r'⟩ := ha.1 _ _ (hw.weaken τ j)
      simp only [ren, ren_ren]
      exact ⟨.app f z, .app e e', .app l l', by simp only [code, r, r']⟩

theorem fundamental (t : Tm Γ a) (σ : Sub Γ Δ) (e : Assignment Tree Γ)
    (h : ∀ {b} (x : Var Γ b), Rel b (σ x) (e x)) :
    Rel a (sub σ t) (eval rigid e t) := by
  induction t generalizing Δ with
  | var x => exact h x
  | @con Γ a i =>
    apply (readback a).2 _ (fun _ => .con i)
    exact fun _ _ => ⟨.con i, .refl _, .con _, rfl⟩
  | app f s ih ih' =>
    have hf := @ih Δ σ e h
    rw [Rel] at hf
    have z := hf _ weak_id _ _ (ih' σ e h)
    rw [ren_id] at z
    exact z
  | lam t ih =>
    rw [Rel]
    intro Ξ ρ k s w hw
    apply Rel.conv (Conv.beta (ren (rlift ρ) (sub (slift σ) t)) s)
    rw [under_lam]
    apply ih _ (extend w e)
    intro b x
    cases x with
    | vz => exact hw
    | vs x => exact (h x).weaken ρ k

theorem normal_exists (t : Tm Γ a) : Represent t (nf t) := by
  apply (readback a).1
  have h : ∀ {b} (x : Var Γ b), Rel b (vars x) (reflectVars x) := by
    intro b x
    apply (readback b).2 _ (fun _ => .var x.level)
    intro Δ ρ k
    exact ⟨.var (ρ x), .refl _, .var _, congrArg Code.var (k x)⟩
  have r := fundamental t vars reflectVars h
  rw [sub_id] at r
  exact r

theorem conv_iff {t u : Tm Γ a} : Conv t u ↔ nf t = nf u := by
  refine ⟨Conv.same_nf, fun h => ?_⟩
  obtain ⟨s, e, _, p⟩ := normal_exists t
  obtain ⟨z, f, _, q⟩ := normal_exists u
  have : s = z := code_inj (p.trans (h.trans q.symm))
  exact e.trans (this ▸ f.symm)

def check (t u : Tm Γ a) := decide (nf t = nf u)
theorem check_iff {t u : Tm Γ a} : check t u = true ↔ Conv t u := by
  simp only [check, decide_eq_true_eq, conv_iff]

end Matching
