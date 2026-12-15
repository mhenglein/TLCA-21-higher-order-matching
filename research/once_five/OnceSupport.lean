import OnceDepth

/-! Simultaneous support. At each depth of the witness all the actual
arguments can be closed by spares, unless that depth is in one small
list. Compare with Visibility.Sparse, which changes one index at a time. -/
namespace Matching.OnceFive
open Visibility (heads)
variable {Γ Δ Ξ : Ctx} {a b : Ty} {d : Nat}

abbrev Runs (a : Ty) := List Nat → Obj a

def Covers (s : Spine) (w : List Nat → Spine) :=
  ∀ i, ∃ K : List Nat, K.length ≤ heads (s i) ∧
    ∀ L, K ⊆ L → w L i = s i

def Tracks : (a : Ty) → Obj a → Runs a → Prop
  | .atom _, v, w => Covers v w
  | a ⇒ b, f, g => ∀ v w, Tracks a v w → Tracks b (f v) (fun L => g L (w L))

theorem apps {x y s t : Code} (a : Ty) (e : x = y) (f : s = t) :
    Code.app a x s = Code.app a y t := by rw [e,f]

theorem quote (a : Ty) :
    (∀ v w, Tracks a v w → Covers ((bridge a).down v) (fun L => (bridge a).down (w L))) ∧
    (∀ s w, Covers s w → Tracks a ((bridge a).up s) (fun L => (bridge a).up (w L))) := by
  induction a with
  | atom => exact ⟨fun _ _ h => h,fun _ _ h => h⟩
  | arr a b l r =>
    constructor
    · intro f g h i
      let s : Spine := fun _ => .var i
      have v := l.2 s (fun _ => s) (fun _ => ⟨[],Nat.zero_le _,fun _ _ => rfl⟩)
      rw [Tracks] at h
      obtain ⟨K,k,u⟩ := r.1 _ _ (h _ _ v) (i+1)
      exact ⟨K,k,fun L e => congrArg Code.lam (u L e)⟩
    · intro s w h
      rw [Tracks]
      intro x y e
      apply r.2 (fun i => .app a (s i) ((bridge a).down x i))
        (fun L i => .app a (w L i) ((bridge a).down (y L) i))
      intro i
      obtain ⟨K,k,u⟩ := h i
      obtain ⟨M,m,v⟩ := l.1 x y e i
      refine ⟨K ++ M,by rw [List.length_append,heads]; exact Nat.add_le_add k m,?_⟩
      intro L f
      exact apps a (u L (fun _ p => f (List.mem_append_left _ p)))
        (v L (fun _ p => f (List.mem_append_right _ p)))

theorem tracked_const (a : Ty) (i : Nat) : Tracks a (rigid a i) (fun _ => rigid a i) :=
  (quote a).2 (fun _ => .con i) (fun _ _ => .con i)
    (fun _ => ⟨[],Nat.zero_le _,fun _ _ => rfl⟩)

/-- A single retained label suffices even when the alternative
interpretation is arbitrary at the omitted indices. -/
theorem switch (a : Ty) (s : Spine) (i : Nat) (v : Runs a)
    (e : ∀ L, i ∈ L → v L = (bridge a).up s) :
    Tracks a ((bridge a).up s) v := by
  suffices h : ∀ (t : Spine) (w : List Nat → Spine),
      (∀ k, ∃ K : List Nat, i ∈ K ∧ K.length ≤ heads (t k) ∧
        ∀ L, K ⊆ L → w L k = t k) →
      ∀ z : Runs a, (∀ L, i ∈ L → z L = (bridge a).up (w L)) →
        Tracks a ((bridge a).up t) z by
    apply h s (fun _ => s) _ v e
    intro k
    have pos (c : Code) : 1 ≤ heads c := by
      induction c with
      | var | con => exact Nat.le_refl _
      | lam _ p => exact p
      | app _ _ _ p _ => exact Nat.le_trans p (Nat.le_add_right _ _)
    exact ⟨[i],List.mem_cons_self,pos _,fun _ _ => rfl⟩
  clear e v s
  induction a with
  | atom =>
    intro t w h z u k
    obtain ⟨K,b,l,q⟩ := h k
    refine ⟨K,l,?_⟩
    intro L m
    rw [u L (m b)]
    exact q L m
  | arr a b _ ih =>
    intro t w h z u
    rw [Tracks]
    intro x y r
    apply ih (fun k => .app a (t k) ((bridge a).down x k))
      (fun L k => .app a (w L k) ((bridge a).down (y L) k))
    · intro k
      obtain ⟨K,b,l,q⟩ := h k
      obtain ⟨M,m,v⟩ := (quote a).1 x y r k
      refine ⟨K ++ M,List.mem_append_left _ b,
        by rw [List.length_append,heads]; exact Nat.add_le_add l m,?_⟩
      intro L f
      exact apps a (q L (fun _ p => f (List.mem_append_left _ p)))
        (v L (fun _ p => f (List.mem_append_right _ p)))
    · intro L f
      rw [u L f]
      rfl

theorem track_term (t : Tm Γ a) (e : Assignment Tree Γ)
    (w : List Nat → Assignment Tree Γ)
    (h : ∀ {b} (i : Var Γ b), Tracks b (e i) (fun L => w L i)) :
    Tracks a (eval rigid e t) (fun L => eval rigid (w L) t) := by
  induction t with
  | var x => exact h x
  | con i => exact tracked_const _ i
  | app f x l r =>
    have k := l e w h
    rw [Tracks] at k
    exact k _ _ (r e w h)
  | lam t ih =>
    rw [Tracks]
    intro x y v
    apply ih (extend x e) (fun L => extend (y L) (w L))
    intro b i
    cases i with
    | vz => exact v
    | vs i => exact h i

def blank : Sub Γ Δ := fun {a} _ => spare Δ a

theorem argument (t : Tm Γ a) (d : Nat) :
    Tracks a (eval rigid reflectVars t) (fun L =>
      eval rigid reflectVars (if d ∈ L then t else sub blank t)) := by
  let w : List Nat → Assignment Tree Γ :=
    fun L {_} i => if d ∈ L then reflectVars i else eval rigid (reflectVars (Γ := Γ)) (blank i)
  have p (L : List Nat) :
      eval rigid reflectVars (if d ∈ L then t else sub blank t) = eval rigid (w L) t := by
    by_cases k : d ∈ L
    · simp only [w,k,ite_true]
    · simp only [w,k,ite_false,eval_sub]
  rw [funext p]
  apply track_term t reflectVars w
  intro b i
  apply switch b (fun _ => .var i.level) d
  intro L k
  simp only [w,k,ite_true]
  rfl

theorem track_mix (t : Tm Γ a) (σ τ : Sub Γ Δ)
    (e : Assignment Tree Δ) (w : List Nat → Assignment Tree Δ)
    (h : ∀ {b} (i : Var Γ b) (k : Nat), Tracks b (eval rigid e (σ i))
      (fun L => eval rigid (w L) (if k ∈ L then σ i else τ i))) (d : Nat) :
    Tracks a (eval rigid e (sub σ t)) (fun L => eval rigid (w L) (mix L d t σ τ)) := by
  induction t generalizing Δ d with
  | var i => exact h i d
  | con i => exact tracked_const _ i
  | app f s l r =>
    have k := l σ τ e w h d
    rw [Tracks] at k
    exact k _ _ (r σ τ e w h (d+1))
  | lam t ih =>
    rw [Tracks]
    intro x y v
    apply ih (slift σ) (slift τ) (extend x e) (fun L => extend (y L) (w L)) _ d
    intro b i k
    cases i with
    | vz => simpa only [slift,ite_self,eval,extend] using v
    | vs i =>
      simp only [slift,← apply_ite (ren shift),eval_ren,extend,shift]
      exact h i k

theorem restore {t : Tm Γ a} (A : Sub Γ Δ) {B : Tm Δ a} (e : Conv (sub A t) B) :
    ∃ K : List Nat, K.length ≤ heads (nf B) ∧
      Conv (sub A (mix K 0 t vars (fun x => sub blank (A x)))) B := by
  let τ : Sub Γ Δ := fun x => sub blank (A x)
  have v := track_mix t A τ reflectVars (fun _ => reflectVars)
    (fun x d => argument (A x) d) 0
  obtain ⟨K,l,q⟩ := (quote a).1 _ _ v Δ.length
  have s := q K (fun _ p => p)
  change K.length ≤ heads (nf (sub A t)) at l
  rw [e.same_nf] at l
  change nf (mix K 0 t A τ) = nf (sub A t) at s
  refine ⟨K,l,conv_iff.mpr ?_⟩
  rw [mix_sub]
  have h : (fun {b} (x : Var Γ b) => sub A (sub blank (A x))) = @τ := by
    funext b x
    rw [sub_sub]
    simp only [blank,sub_spare,τ]
    rfl
  rw [h]
  exact s.trans e.same_nf

end Matching.OnceFive
