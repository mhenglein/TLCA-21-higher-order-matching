import StirlingBoundLower

/-! The one-atom condition and parameters in Definitions 2.3 and 3.6-3.8.
    The right terms are binder-free so there are no forbidden names. -/
namespace Matching.StirlingBound
noncomputable section

variable {I : Type} {Γ : Ctx} {A : Ty}

def monoType : Ty → Bool
  | .atom i => decide (i = 0)
  | .arr a b => monoType a && monoType b

inductive Single : {Γ : Ctx} → {a : Ty} → Tm Γ a → Prop where
  | var {Γ : Ctx} {a : Ty} (x : Var Γ a) : monoType a = true → Single (.var x)
  | con {Γ : Ctx} {a : Ty} (i : Nat) : monoType a = true → Single (.con i : Tm Γ a)
  | lam {Γ : Ctx} {a b : Ty} {t : Tm (a :: Γ) b} :
      monoType a = true → Single t → Single (.lam t)
  | app {Γ : Ctx} {a b : Ty} {t : Tm Γ (a ⇒ b)} {u : Tm Γ a} :
      Single t → Single u → Single (.app t u)

theorem single_run (d : Domain I) (op : I → Tm Γ B) (leaf : (I → Bool) → Tm Γ o)
    (hq : ∀ i, Single (op i)) (hl : ∀ f, Single (leaf f)) :
    Single (run d (fun i => branch (op i)) leaf) :=
  run_closed d _ _ Single (fun i _ _ a b => .app (.app (hq i) a) b) hl

theorem single_select (b : Bool) : Single (selectTm (Γ := Γ) b) := by
  cases b <;> exact .var _ rfl

theorem single_projection (b : Bool) : Single (projection (Γ := Γ) b) :=
  .lam rfl (.lam rfl (single_select _))

def SingleLib (lib : Library I A) := ∀ {Γ : Ctx} i, Single (lib.term (Γ := Γ) i)

theorem single_qs : SingleLib qs := by
  intro Γ f
  exact .lam rfl (.lam rfl (.lam rfl (.lam rfl (.lam rfl (.lam rfl (.lam rfl
    (single_run five (fun i => .var (bitVar (Γ := Γ) i)) (fun t => selectTm (f t))
      (fun _ => .var _ rfl) (fun _ => single_select _))))))))

theorem single_tuple (t : Tuple) : Single (readTuple (Γ := Γ) t) :=
  .app (.app (.app (.app (.app (.var _ rfl) (single_projection _)) (single_projection _))
    (single_projection _)) (single_projection _)) (single_projection _)

theorem single_zs : SingleLib zs := by
  intro Γ s
  exact .lam rfl (.lam rfl (.lam rfl (single_run tuples (readTuple (Γ := Γ))
    (fun f => selectTm (s f)) single_tuple (fun _ => single_select _))))

theorem single_step (d : Domain I) (lib : Library I A) (h : SingleLib lib)
    (ok : monoType A = true) : SingleLib (step d lib) := by
  have k : monoType (Probe A) = true := by simp [monoType,ok]
  intro Γ s
  exact .lam k (.lam rfl (.lam rfl (single_run d
    (fun i => (.app (.var (.vs (.vs .vz))) (lib.term i) : Tm (o :: o :: Probe A :: Γ) B))
    (fun f => selectTm (s f)) (fun i => .app (.var _ k) (h i)) (fun _ => single_select _))))

structure OneAtom (p : Experiment I A) : Prop where
  ty : monoType A = true
  table : SingleLib p.table
  probe : SingleLib p.probe

theorem one_seven : OneAtom orderSeven :=
  ⟨rfl,single_zs,single_step _ qs single_qs rfl⟩

theorem one_nine : OneAtom orderNine :=
  ⟨rfl,single_step _ zs single_zs rfl,
    single_step _ gs (single_step _ qs single_qs rfl) rfl⟩

theorem single_goal (w b : Bool) : Single (goal (Γ := Γ) w b) := by
  cases w <;> cases b
  · exact .con _ rfl
  · exact .con _ rfl
  · exact .app (.con _ rfl) (.con _ rfl)
  · exact .app (.con _ rfl) (.con _ rfl)

theorem single_test {p : Experiment I A} (h : OneAtom p) (leaf : (I → Bool) → Bool) :
    Single (test p leaf) := by
  have k : monoType (Probe A) = true := by simp [monoType,h.ty]
  exact .lam k (single_run p.tests.dom
    (fun i => (.app (.var .vz) (p.table.term i) : Tm [Probe A] B))
    (fun f => goal p.wrap (leaf f)) (fun i => .app (.var _ k) (h.table i))
    (fun _ => single_goal _ _))

theorem single_witness {p : Experiment I A} (h : OneAtom p) (H : I → Bool) :
    Single (witness p H) := by
  have k : monoType (Y A) = true := by simp [monoType,h.ty]
  exact .lam k (.app (.var _ k) (h.probe H))

def width : Ty → Nat
  | .atom _ => 0
  | .arr _ b => width b + 1

def arity : Ty → Nat
  | .atom _ => 0
  | .arr a b => max (width b + 1) (max (arity a) (arity b))

def termArity : {Γ : Ctx} → {a : Ty} → Tm Γ a → Nat
  | _, a, .var _ | _, a, .con _ => arity a
  | _, _, @Tm.lam a _ b t => max (arity (a ⇒ b)) (termArity t)
  | _, a, .app f s => max (arity a) (max (termArity f) (termArity s))

def binders : {Γ : Ctx} → {a : Ty} → Tm Γ a → Nat
  | _, _, .var _ | _, _, .con _ => 0
  | _, _, .app f u => binders f + binders u
  | _, _, .lam t => binders t + 1

/-- Count each nonempty saturated spine once at its last application.
Opening a binder or substituting its forbidden constant adds no node. -/
def rightSize : {Γ : Ctx} → {a : Ty} → Tm Γ a → Nat
  | _, _, .var _ | _, _, .con _ => 0
  | _, _, .lam t => rightSize t
  | _, .atom _, .app f u => rightSize f + rightSize u + 1
  | _, .arr _ _, .app f u => rightSize f + rightSize u

def alpha (p : Experiment I A) :=
  max (arity (X A)) (max (termArity (goal (Γ := []) p.wrap false))
    (termArity (goal (Γ := []) p.wrap true)))

def delta (p : Experiment I A) :=
  rightSize (goal (Γ := []) p.wrap false) + rightSize (goal (Γ := []) p.wrap true)

theorem no_forbidden (w b : Bool) : binders (goal (Γ := []) w b) = 0 := by
  cases w <;> cases b <;> rfl

theorem dimensions_seven :
    (X Z).order = 7 ∧ alpha orderSeven = 7 ∧ delta orderSeven = 0 := by decide

theorem dimensions_nine :
    (X U).order = 9 ∧ alpha orderNine = 7 ∧ delta orderNine = 2 := by decide

end
end Matching.StirlingBound
