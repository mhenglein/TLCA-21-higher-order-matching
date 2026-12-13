import Binders

/-! Families evaluated with no pruning, or with one numbered layer cut.
At an atom the number of layers that can affect readback is bounded by the
head count of the uncut readback. A neutral head reserves one unit. -/
namespace Matching.Visibility

def heads : Code → Nat
  | .var _ | .con _ => 1
  | .lam t => heads t
  | .app _ f t => heads f + heads t

abbrev Mode := Option Nat
abbrev Family (a : Ty) := Mode → Obj a
abbrev Forest := Mode → Spine

def Sparse (d : Nat) (s : Forest) := ∀ n, ∃ bad : List Nat,
    bad.length + d ≤ heads (s none n) ∧
    ∀ k, k ∉ bad → s (some k) n = s none n

def Safe : (a : Ty) → Family a → Prop
  | .atom _, v => Sparse 0 v
  | .arr a b, f => ∀ x : Family a, Safe a x → Safe b (fun p => f p (x p))

def Reads (a : Ty) (f : Family a) := Sparse 0 (fun p => (bridge a).down (f p))

def Bare (a : Ty) (f : Family a) :=
  ∃ s : Forest, Sparse 1 s ∧ ∀ p, f p = (bridge a).up (s p)

variable {Γ : Ctx} {a b : Ty} {v : Family a} {f : Family (a ⇒ b)}

theorem bare_var (a : Ty) (n : Nat) :
    Bare a (fun _ => (bridge a).up (fun _ => .var n)) :=
  ⟨fun _ _ => .var n,fun _ => ⟨[],Nat.le_refl _,fun _ _ => rfl⟩,fun _ => rfl⟩

theorem bare_const (a : Ty) (i : Nat) : Bare a (fun _ => rigid a i) :=
  ⟨fun _ _ => .con i,fun _ => ⟨[],Nat.le_refl _,fun _ _ => rfl⟩,fun _ => rfl⟩

theorem bare_app (hf : Bare (a ⇒ b) f) (hv : Reads a v) :
    Bare b (fun p => f p (v p)) := by
  obtain ⟨s,hs,e⟩ := hf
  refine ⟨fun p n => .app a (s p n) ((bridge a).down (v p) n),?_,?_⟩
  · intro n
    obtain ⟨l,d,r⟩ := hs n
    obtain ⟨m,d',r'⟩ := hv n
    simp only at d' r'
    refine ⟨l ++ m,?_,?_⟩
    · simp only [List.length_append,heads]
      omega
    · intro k hk
      dsimp only
      rw [r k (fun h => hk (List.mem_append_left _ h)),
          r' k (fun h => hk (List.mem_append_right _ h))]
  · intro p
    dsimp only
    rw [e]
    rfl

theorem safe_reads_bare (a : Ty) :
    (∀ v : Family a, Safe a v → Reads a v) ∧
    (∀ v : Family a, Bare a v → Safe a v) := by
  induction a with
  | atom i =>
    constructor
    · exact fun _ h => h
    · rintro v ⟨s,hs,e⟩
      rw [Safe]
      intro n
      obtain ⟨l,d,r⟩ := hs n
      have eq : ∀ p, v p = s p := e
      refine ⟨l,?_,?_⟩
      · rw [eq]; omega
      · intro k hk; rw [eq,eq,r k hk]
  | arr a b ha hb =>
    constructor
    · intro f hf n
      rw [Safe] at hf
      let x : Family a := fun _ => (bridge a).up (fun _ => .var n)
      obtain ⟨l,d,r⟩ := hb.1 _ (hf x (ha.2 x (bare_var a n))) (n+1)
      exact ⟨l,d,fun k hk => congrArg Code.lam (r k hk)⟩
    · intro f hf
      rw [Safe]
      exact fun x h => hb.2 _ (bare_app hf (ha.1 _ h))

theorem cut_head {i : Nat} {u v : Family (.atom i)} (k : Nat) (h : Bare (.atom i) u)
    (e : ∀ p, p ≠ some k → v p = u p) : Safe (.atom i) v := by
  obtain ⟨s,hs,q⟩ := h
  have eq : ∀ p, p ≠ some k → v p = s p := fun p ne => (e p ne).trans (q p)
  rw [Safe]
  intro n
  obtain ⟨l,d,r⟩ := hs n
  refine ⟨k :: l,?_,?_⟩
  · rw [eq none (by simp)]
    exact d
  · intro j hj
    have ne : some j ≠ some k := fun w => hj (List.mem_cons.mpr (.inl (Option.some.inj w)))
    rw [eq _ ne,eq none (by simp),r j (fun z => hj (List.mem_cons_of_mem _ z))]

abbrev Envs (Γ : Ctx) := Mode → Assignment Tree Γ
def Interpreted (t : Tm Γ a) (e : Envs Γ) : Family a :=
  fun p => eval rigid (e p) t

theorem safe_term (t : Tm Γ a) (e : Envs Γ)
    (he : ∀ {b} (x : Var Γ b), Safe b (fun p => e p x)) :
    Safe a (Interpreted t e) := by
  induction t with
  | var x => exact he x
  | con i => exact (safe_reads_bare _).2 _ (bare_const _ i)
  | app f t ihf iht =>
    have z := ihf e he
    rw [Safe] at z
    exact z _ (iht e he)
  | lam t ih =>
    rw [Safe]
    intro x hx
    apply ih (fun p => extend (x p) (e p))
    intro b i
    cases i with
    | vz => exact hx
    | vs j => exact he j

theorem missing (l : List Nat) {n : Nat} (h : l.length ≤ n) :
    ∃ k ≤ n, k ∉ l := by
  apply Classical.byContradiction
  intro h'
  have subset : List.range (n+1) ⊆ l := by
    intro i hi
    exact Classical.byContradiction fun e =>
      h' ⟨i,Nat.le_of_lt_succ (List.mem_range.mp hi),e⟩
  have q := List.nodup_range.length_le_of_subset subset
  rw [List.length_range] at q
  omega

end Matching.Visibility
