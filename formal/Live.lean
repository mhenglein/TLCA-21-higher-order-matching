import Fourth

/-! Count only the distinct free variables of function type at each subterm.
    Binder identifiers are levels. At a lambda the new level disappears. -/
namespace Matching.Live

open Ground Saturation

variable {Γ Δ : Ctx} {a b : Ty} {n j : Nat}

def refs : {Γ : Ctx} → {a : Ty} → Tm Γ a → List Nat
  | _, .atom _, .var _ => []
  | _, .arr _ _, .var x => [x.level]
  | _, _, .con _ => []
  | _, _, .app f t => refs f ++ refs t
  | Γ, _, .lam t => (refs t).filter (fun i => decide (i < Γ.length))

theorem owner {t : Tm Γ a} (h : j ∈ refs t) :
    ∃ b c, ∃ i : Var Γ (b ⇒ c), i.level = j := by
  induction t with
  | @var Γ a i =>
    cases a with
    | atom => cases h
    | arr b c => exact ⟨b,c,i,(List.mem_singleton.mp h).symm⟩
  | con => simp [refs] at h
  | app f t l r => rw [refs] at h; exact (List.mem_append.mp h).elim l r
  | @lam a Γ b t ih =>
    obtain ⟨k,u⟩ := List.mem_filter.mp h
    obtain ⟨b,c,i,e⟩ := ih k
    have w : j < Γ.length := of_decide_eq_true u
    cases i with
    | vz => exact False.elim ((Nat.ne_of_lt w) e.symm)
    | vs i => exact ⟨_,_,i,e⟩

theorem in_scope {t : Tm Γ a} (h : j ∈ refs t) : j < Γ.length := by
  obtain ⟨_,_,i,rfl⟩ := owner h
  exact i.lt

def active (t : Tm Γ a) := (List.range Γ.length).filter (fun i => decide (i ∈ refs t))

theorem mem {t : Tm Γ a} : j ∈ active t ↔ j ∈ refs t := by
  simp only [active,List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨in_scope h,h⟩⟩

theorem unique (t : Tm Γ a) : (active t).Nodup :=
  List.Pairwise.filter _ List.nodup_range

def width {Γ : Ctx} {a : Ty} (t : Tm Γ a) := (active t).length

def narrow (n : Nat) : {Γ : Ctx} → {a : Ty} → Tm Γ a → Bool
  | _, _, t@(.var _) => decide (width t ≤ n)
  | _, _, .con _ => true
  | _, _, t@(.app f s) => decide (width t ≤ n) && (narrow n f && narrow n s)
  | _, _, t@(.lam b) => decide (width t ≤ n) && narrow n b

theorem root {t : Tm Γ a} (p : narrow n t = true) : width t ≤ n := by
  cases t with
  | var => exact of_decide_eq_true p
  | con i =>
    have z : active (.con i : Tm Γ a) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro j h
      have k := mem.mp h
      simp [refs] at k
    rw [width,z]
    exact Nat.zero_le _
  | lam | app => exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp p).1

def Moves (σ : Sub Γ Δ) (φ : Nat → Nat) :=
  ∀ {b c} (i : Var Γ (b ⇒ c)), ∃ j, σ i = .var j ∧ φ i.level = j.level

def index : {Γ : Ctx} → {a : Ty} → Tm Γ a → Nat
  | _, _, .var i => i.level
  | _, _, _ => 0

def mapping : {Γ Δ : Ctx} → Sub Γ Δ → Nat → Nat
  | [], _, _, _ => 0
  | _ :: Γ, _, σ, i =>
    if i = Γ.length then index (σ .vz) else mapping (fun x => σ (.vs x)) i

theorem maps {σ : Sub Γ Δ} (x : Var Γ a) : mapping σ x.level = index (σ x) := by
  induction x with
  | vz => rw [Var.level,mapping,ite_eq_left rfl]
  | vs i ih =>
    rw [Var.level,mapping,ite_eq_right (Nat.ne_of_lt i.lt)]
    exact ih (σ := fun x => σ (.vs x))

theorem moves {σ : Sub Γ Δ} (s : Simple σ) : Moves σ (mapping σ) := by
  intro b c i
  rcases s i with ⟨j,h⟩ | ⟨_,h,_⟩
  · refine ⟨j,h,?_⟩
    dsimp only at h
    rw [maps,h,index]
  · cases h

variable {σ : Sub Γ Δ} {φ : Nat → Nat}

def up (Γ Δ : Ctx) (φ : Nat → Nat) (i : Nat) :=
  if i = Γ.length then Δ.length else φ i

theorem lift (h : Moves σ φ) : Moves (slift (b := a) σ) (up Γ Δ φ) := by
  intro b c x
  cases x with
  | vz => exact ⟨.vz,rfl,by simp [up,Var.level]⟩
  | vs x =>
    obtain ⟨y,e,l⟩ := h x
    exact ⟨.vs y,congrArg (ren shift) e,by rw [Var.level,up,ite_eq_right (Nat.ne_of_lt x.lt)]; exact l⟩

theorem move_lt (h : Moves σ φ) {t : Tm Γ a} (p : j ∈ refs t) : φ j < Δ.length := by
  obtain ⟨_,_,i,rfl⟩ := owner p
  obtain ⟨v,_,e⟩ := h i
  exact e ▸ v.lt

theorem change_refs (t : Tm Γ a) (s : Simple σ) (h : Moves σ φ) :
    j ∈ refs (sub σ t) ↔ ∃ i ∈ refs t, φ i = j := by
  induction t generalizing Δ j φ with
  | @var Γ a i =>
    cases a with
    | atom u =>
      rcases s i with ⟨v,e⟩ | ⟨_,_,e⟩ <;> dsimp only at e <;> simp [sub,e,refs]
    | arr =>
      obtain ⟨v,e,q⟩ := h i
      dsimp only at e
      simp [sub,e,refs,q,eq_comm]
  | con => simp [sub,refs]
  | app f t l r =>
    simp only [sub,refs,List.mem_append,l s h,r s h]
    constructor
    · rintro (⟨i,k,q⟩ | ⟨i,k,q⟩)
      · exact ⟨i,Or.inl k,q⟩
      · exact ⟨i,Or.inr k,q⟩
    · rintro ⟨i,k|k,q⟩
      · exact Or.inl ⟨i,k,q⟩
      · exact Or.inr ⟨i,k,q⟩
  | @lam a Γ b t ih =>
    simp only [sub,refs,List.mem_filter,decide_eq_true_eq,ih (simple_lift s a) (lift h)]
    constructor
    · rintro ⟨⟨i,m,e⟩,lt⟩
      have k := in_scope m
      rw [List.length_cons] at k
      have z : i ≠ Γ.length := by
        intro e'
        rw [up,ite_eq_left e'] at e
        exact Nat.ne_of_lt lt e.symm
      exact ⟨i,⟨m,by omega⟩,by rwa [up,ite_eq_right z] at e⟩
    · rintro ⟨i,⟨m,lt⟩,rfl⟩
      have x : i ∈ refs (.lam t) := List.mem_filter.mpr ⟨m,decide_eq_true lt⟩
      exact ⟨⟨i,m,by rw [up,ite_eq_right (Nat.ne_of_lt lt)]⟩,move_lt h x⟩

end Matching.Live
