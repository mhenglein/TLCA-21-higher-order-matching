import Normal

namespace Matching

/-- The budget counts lambdas and fully applied head nodes down a branch.
    Extra arguments of the same head do not cost extra levels. -/
def depth : {Γ : Ctx} → {a : Ty} → Tm Γ a → Nat
  | _, _, .var _ | _, _, .con _ => 1
  | _, _, .lam t => depth t + 1
  | _, _, .app f s => max (depth f) (depth s + 1)

abbrev Sig := List (Ty × Nat)

/-- Rigid symbols outside the input can be replaced by a dummy at each atom.
    Serial 0 need not be fresh for positive equations. -/
def Allowed (K : Sig) (a : Ty) (i : Nat) :=
  (a,i) ∈ K ∨ (∃ j, a = Ty.atom j ∧ i = 0)

def Uses (K : Sig) : {Γ : Ctx} → {a : Ty} → Tm Γ a → Prop
  | _, _, .var _ => True
  | _, a, .con i => Allowed K a i
  | _, _, .app f s => Uses K f ∧ Uses K s
  | _, _, .lam t => Uses K t

abbrev Choice (Γ : Ctx) := Σ a, Tm Γ a
abbrev Options (Γ : Ctx) := ∀ a, List (Tm Γ a)

variable {Γ : Ctx} {a b : Ty} {i n : Nat} {K : Sig}

def locals : (Γ : Ctx) → List (Choice Γ)
  | [] => []
  | a :: Γ => ⟨a, .var .vz⟩ :: (locals Γ).map fun p => ⟨p.1, ren shift p.2⟩

theorem locals_mem (x : Var Γ a) : (⟨a,.var x⟩ : Choice Γ) ∈ locals Γ := by
  induction x with
  | vz => exact List.mem_cons_self
  | vs x ih => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, ih, rfl⟩)

def roots (Γ : Ctx) (K : Sig) (i : Nat) : List (Choice Γ) :=
  ⟨.atom i, .con 0⟩ :: (locals Γ ++ K.map fun p => ⟨p.1,.con p.2⟩)

/-- Complete a head by generating its arguments in order. At the end
    require exactly the requested atom, even for the empty spine. -/
def finish (L : Options Γ) (i : Nat) : (a : Ty) → Tm Γ a → List (Tm Γ (.atom i))
  | .atom j, f => if h : j = i then [h ▸ f] else []
  | .arr a b, f => (L a).flatMap fun s => finish L i b (.app f s)

def atoms (K : Sig) (L : Options Γ) (i : Nat) : List (Tm Γ (.atom i)) :=
  (roots Γ K i).flatMap fun p => finish L i p.1 p.2

def gen (K : Sig) : Nat → (Γ : Ctx) → Options Γ
  | 0, _, _ => []
  | n+1, Γ, .atom i => atoms K (gen K n Γ) i
  | n+1, Γ, .arr a b => (gen K n (a :: Γ) b).map Tm.lam

theorem head_mem {L : Options Γ} (ih : ∀ {b} (u : Tm Γ b), Long u →
    Uses K u → depth u ≤ n → u ∈ L b)
    {t : Tm Γ a} (h : Head t) (good : Uses K t) (le : depth t ≤ n+1)
    {z : Tm Γ (.atom i)} (hz : z ∈ finish L i a t) :
    z ∈ atoms K L i := by
  unfold atoms
  apply List.mem_flatMap.mpr
  induction t with
  | var x => exact ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ (locals_mem x)), hz⟩
  | @con Γ a k =>
    rcases (show Allowed K a k from good) with hK | ⟨j,rfl,rfl⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr
        ⟨(a,k), hK, rfl⟩)), hz⟩
    · by_cases hij : j = i
      · subst j
        exact ⟨_, List.mem_cons_self, hz⟩
      · simp [finish, hij] at hz
  | lam => cases h
  | app f s ihf _ =>
    cases h with
    | app hf hs =>
      have lb := Nat.max_le.mp le
      have arg := ih s hs good.2 (Nat.le_of_succ_le_succ lb.2)
      apply ihf (L := L) (z := z) ih hf good.1 lb.1
      rw [finish]
      exact List.mem_flatMap.mpr ⟨_,arg,hz⟩

theorem depth_pos (t : Tm Γ a) : 0 < depth t := by
  cases t with
  | var | con | lam => exact Nat.zero_lt_succ _
  | app => exact Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) (Nat.le_max_right _ _)

theorem gen_complete {t : Tm Γ a} (h : Long t) (good : Uses K t)
    (le : depth t ≤ n) : t ∈ gen K n Γ a := by
  induction n generalizing Γ a with
  | zero => exact False.elim ((Nat.not_le_of_gt (depth_pos _)) le)
  | succ n ih =>
    cases h with
    | lam h => exact List.mem_map.mpr ⟨_, ih h good (Nat.le_of_succ_le_succ le), rfl⟩
    | base h =>
      rw [gen]
      exact head_mem (fun _ h u d => ih h u d) h good le (by simp [finish])

def Bounded (K : Sig) (n : Nat) (t : Tm Γ a) :=
  Long t ∧ Uses K t ∧ depth t ≤ n

theorem locals_var {p : Choice Γ} (hp : p ∈ locals Γ) : ∃ x, p.2 = Tm.var x := by
  induction Γ with
  | nil => cases hp
  | cons a Γ ih =>
    rcases List.mem_cons.mp hp with rfl | h
    · exact ⟨_,rfl⟩
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    obtain ⟨x,hx⟩ := ih hq
    exact ⟨.vs x, congrArg (ren shift) hx⟩

theorem roots_sound {p : Choice Γ} (hp : p ∈ roots Γ K i) :
    Head p.2 ∧ Uses K p.2 ∧ depth p.2 = 1 := by
  rcases List.mem_cons.mp hp with rfl | h
  · exact ⟨.con _, Or.inr ⟨_,rfl,rfl⟩, rfl⟩
  rcases List.mem_append.mp h with h | h
  · obtain ⟨x,hx⟩ := locals_var h
    rw [hx]
    exact ⟨.var _, trivial, rfl⟩
  · obtain ⟨⟨a,k⟩,hk,rfl⟩ := List.mem_map.mp h
    exact ⟨.con _, Or.inl hk, rfl⟩

theorem finish_sound {L : Options Γ}
    (ih : ∀ {b} (u : Tm Γ b), u ∈ L b → Bounded K n u)
    {t : Tm Γ a} (h : Head t) (good : Uses K t) (le : depth t ≤ n+1)
    {z : Tm Γ (.atom i)} (hz : z ∈ finish L i a t) :
    Bounded K (n+1) z := by
  induction a with
  | atom j =>
    by_cases hji : j = i
    · subst j
      simp [finish] at hz
      subst z
      exact ⟨.base h, good, le⟩
    · simp [finish,hji] at hz
  | arr a b _ ihb =>
    rw [finish] at hz
    obtain ⟨u,hu,hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨l,g,d⟩ := ih u hu
    exact ihb (.app h l) ⟨good,g⟩ (Nat.max_le.mpr ⟨le, Nat.succ_le_succ d⟩) hz

theorem gen_sound {t : Tm Γ a} (h : t ∈ gen K n Γ a) : Bounded K n t := by
  induction n generalizing Γ a with
  | zero => cases h
  | succ n ih =>
    cases a with
    | atom i =>
      rw [gen, atoms] at h
      obtain ⟨p,hp,hf⟩ := List.mem_flatMap.mp h
      obtain ⟨l,g,d⟩ := roots_sound hp
      exact finish_sound (fun _ h => ih h) l g (Nat.le_trans (Nat.le_of_eq d) (Nat.succ_le_succ (Nat.zero_le n))) hf
    | arr a b =>
      rw [gen] at h
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
      obtain ⟨l,g,d⟩ := ih hu
      exact ⟨.lam l,g,Nat.succ_le_succ d⟩

theorem gen_iff {t : Tm Γ a} : t ∈ gen K n Γ a ↔ Bounded K n t :=
  ⟨gen_sound, fun ⟨l,g,d⟩ => gen_complete l g d⟩

end Matching
