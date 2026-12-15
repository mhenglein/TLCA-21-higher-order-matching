import Search

/-! A target-specific full model, following the finite-completeness principle
of Statman. At each atom record a partial readback table indexed by binder
depth. Clipping loses information, but can never invent a successful readback. -/
namespace Matching

def Code.parts : Code → List Code
  | .lam b => .lam b :: b.parts
  | .app a f t => .app a f t :: (f.parts ++ t.parts)
  | c => [c]

def Code.binders : Code → Nat
  | .lam b => b.binders + 1
  | .app _ f t => max f.binders t.binders
  | _ => 0

theorem Code.held (c : Code) : c ∈ c.parts := by
  cases c <;> exact List.mem_cons_self

structure Frame where
  pool : List Code
  limit : Nat

def frame {Γ : Ctx} {a : Ty} (t : Tm Γ a) : Frame :=
  ⟨(nf t).parts, Γ.length + (nf t).binders + 1⟩

namespace Frame

abbrev Cell (F : Frame) := Option {c : Code // c ∈ F.pool}
abbrev Base (F : Frame) (_ : Nat) := Fin F.limit → F.Cell
abbrev Value (F : Frame) := Val F.Base
abbrev PartialCode := Nat → Option Code

variable (F : Frame)
def clip (s : PartialCode) : Fin F.limit → F.Cell := fun i =>
  match s i.val with
  | none => none
  | some c => if h : c ∈ F.pool then some ⟨c,h⟩ else none

def read (v : Fin F.limit → F.Cell) : PartialCode := fun n =>
  if h : n < F.limit then (v ⟨n,h⟩).map Subtype.val else none

theorem clipped (s : PartialCode) (n : Nat) (c : Code) :
    F.read (F.clip s) n = some c ↔ n < F.limit ∧ s n = some c ∧ c ∈ F.pool := by
  by_cases h : n < F.limit
  · simp only [read, clip, dite_eq_left h]
    cases e : s n with
    | none => simp [h]
    | some d =>
      by_cases m : d ∈ F.pool
      · simp [m,h]
        intro r; exact r ▸ m
      · simp [m,h]
        intro r; exact r ▸ m
  · simp [read,h]

def combine (a : Ty) (f u : Option Code) : Option Code :=
  match f, u with
  | some x, some y => some (.app a x y)
  | _, _ => none

structure View (F : Frame) (a : Ty) where
  down : F.Value a → PartialCode
  up : PartialCode → F.Value a

def view : (a : Ty) → View F a
  | .atom _ => ⟨F.read, F.clip⟩
  | .arr a b =>
    let A := view a
    let B := view b
    ⟨fun f n => (B.down (f (A.up (fun _ => some (.var n)))) (n+1)).map Code.lam,
     fun s x => B.up (fun n => combine a (s n) (A.down x n))⟩

variable {Γ : Ctx} {a b : Ty}

def interp : Constants F.Base := fun a i => (F.view a).up (fun _ => some (.con i))
def env : Assignment F.Base Γ := fun {a} x =>
  (F.view a).up (fun _ => some (.var x.level))
def denote (t : Tm Γ a) := eval F.interp F.env t
def observe (t : Tm Γ a) := (F.view a).down (F.denote t) Γ.length

def Fits (n : Nat) (c : Code) := c.parts ⊆ F.pool ∧ n + c.binders < F.limit

def Accurate (n : Nat) (c : Code) (p : Option Code) :=
  (∀ z, p = some z → z = c) ∧ (F.Fits n c → p = some c)

theorem exactCode (n : Nat) (c : Code) : F.Accurate n c (some c) :=
  ⟨fun _ e => (Option.some.inj e).symm,fun _ => rfl⟩

theorem acc_lam {n : Nat} {c : Code} {p : Option Code}
    (h : F.Accurate (n+1) c p) : F.Accurate n (.lam c) (p.map Code.lam) := by
  constructor
  · intro z e
    obtain ⟨d,hd,rfl⟩ := Option.map_eq_some_iff.mp e
    exact congrArg Code.lam (h.1 _ hd)
  · rintro ⟨mem,lt⟩
    change n + (c.binders + 1) < F.limit at lt
    have h' := h.2 ⟨fun _ p => mem (List.mem_cons_of_mem _ p), by omega⟩
    rw [h']; rfl

theorem acc_app {n : Nat} {f s : Code} {p q : Option Code}
    (hf : F.Accurate n f p) (hs : F.Accurate n s q) :
    F.Accurate n (.app a f s) (combine a p q) := by
  constructor
  · intro z e
    cases p with
    | none => cases e
    | some x =>
      cases q with
      | none => cases e
      | some y =>
        cases e
        rw [hf.1 _ rfl,hs.1 _ rfl]
  · rintro ⟨mem,lt⟩
    change n + max f.binders s.binders < F.limit at lt
    have left := hf.2 ⟨fun _ k => mem (List.mem_cons_of_mem _ (List.mem_append_left _ k)),
      by omega⟩
    have right := hs.2 ⟨fun _ k => mem (List.mem_cons_of_mem _ (List.mem_append_right _ k)),
      by omega⟩
    rw [left,right]; rfl

def ReadHead (t : Tm Γ a) :=
  ∃ s, F.denote t = (F.view a).up s ∧ F.Accurate Γ.length (code t) (s Γ.length)

theorem from_head {t : Tm Γ (.atom i)} (h : F.ReadHead t) :
    F.Accurate Γ.length (code t) (F.observe t) := by
  obtain ⟨s,e,h⟩ := h
  unfold observe
  rw [e]
  constructor
  · intro z hz; exact h.1 _ ((F.clipped _ _ _).mp hz).2.1
  · intro x
    exact (F.clipped _ _ _).mpr ⟨Nat.lt_of_le_of_lt (Nat.le_add_right _ _) x.2,
      h.2 x, x.1 (Code.held _)⟩

theorem recovered (t : Tm Γ a) :
    (Long t → F.Accurate Γ.length (code t) (F.observe t)) ∧
    (Head t → ∃ s, F.denote t = (F.view a).up s ∧
      F.Accurate Γ.length (code t) (s Γ.length)) := by
  induction t with
  | @lam a Γ b t ih =>
    constructor
    · intro h
      cases h with
      | lam l =>
        have env_eq : @extend Γ a F.Base ((F.view a).up (fun _ => some (.var Γ.length)))
            F.env = @env F (a :: Γ) := by
          funext _ i; cases i <;> rfl
        change F.Accurate Γ.length (.lam (code t))
          (((F.view b).down (eval F.interp (extend
            ((F.view a).up (fun _ => some (.var Γ.length))) F.env) t) (Γ.length+1)).map Code.lam)
        rw [env_eq]
        exact F.acc_lam (ih.1 l)
    · intro h; cases h
  | var i =>
    have k : F.ReadHead (.var i) :=
      ⟨fun _ => some (.var i.level),rfl,F.exactCode _ _⟩
    exact ⟨by intro h; cases h; exact F.from_head k, fun _ => k⟩
  | @con Γ a i =>
    have k : F.ReadHead (.con i : Tm Γ a) :=
      ⟨fun _ => some (.con i),rfl,F.exactCode _ _⟩
    exact ⟨by intro h; cases h; exact F.from_head k, fun _ => k⟩
  | @app Γ a b f t ihf iht =>
    have k : Head (.app f t) → F.ReadHead (.app f t) := by
      intro head
      cases head with
      | app hf ht =>
        obtain ⟨s,e,q⟩ := ihf.2 hf
        unfold ReadHead
        unfold denote at e ⊢
        rw [eval,e]
        exact ⟨fun n => combine a (s n) ((F.view a).down (F.denote t) n),
          rfl,F.acc_app q (iht.1 ht)⟩
    refine ⟨?_,k⟩
    intro l
    cases l with
    | base p => exact F.from_head (k p)

theorem accurate_nf (t : Tm Γ a) : F.Accurate Γ.length (nf t) (F.observe t) := by
  obtain ⟨u,e,l,q⟩ := normal_exists t
  have d : F.denote t = F.denote u := e.semantic _ _
  rw [← q,observe,d]
  exact (F.recovered u).1 l

end Frame

variable {Γ : Ctx} {a : Ty}

/-- A single finite full model and assignment, computed from u alone,
    separate u from every term not convertible to it. -/
theorem separates (u t : Tm Γ a) :
    (frame u).denote t = (frame u).denote u ↔ Conv t u := by
  constructor
  · intro h
    have exactU := ((frame u).accurate_nf u).2
      ⟨fun _ p => p,Nat.lt_succ_self _⟩
    have r : (frame u).observe t = some (nf u) := by
      unfold Frame.observe at exactU ⊢
      rw [h,exactU]
    exact conv_iff.mpr ((((frame u).accurate_nf t).1 _ r).symm)
  · intro h; exact h.semantic _ _

def values (F : Frame) (σ : Sub Γ []) : Assignment F.Base Γ :=
  fun x => F.denote (σ x)

theorem solves_iff_model (P : Problem) (σ : Candidate P) :
    Solves P σ ↔
    eval (frame P.rhs).interp (values (frame P.rhs) σ) P.lhs = (frame P.rhs).denote P.rhs := by
  unfold Solves
  rw [← separates]
  unfold Frame.denote
  rw [eval_sub]
  rfl

theorem replace_values {P : Problem} {σ τ : Candidate P} (h : Solves P σ)
    (same : ∀ {a} (i : Var P.unknowns a),
      (frame P.rhs).denote (σ i) = (frame P.rhs).denote (τ i)) :
    Solves P τ := by
  have q : @values _ (frame P.rhs) σ = @values _ (frame P.rhs) τ := by
    funext _ i; exact same i
  rw [solves_iff_model,q] at h
  exact (solves_iff_model _ _).mpr h

end Matching
