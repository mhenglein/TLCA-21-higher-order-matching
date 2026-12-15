import RigidMinimum

/-! Stronger than the depth bound needed by the solver. Label each
parameter occurrence separately, even inside a term that is not normal.
Application splits the interval of labels between its two subtrees. -/
namespace Matching.OnceSix.Rigid.Sites
open OnceFive
open Visibility (heads)
variable {Γ Δ Ξ : Ctx} {a : Ty} {m d : Nat} {K : List Nat} {S : Sig}

def sites (m : Nat) : {Γ : Ctx} → {a : Ty} → Tm Γ a → Nat
  | _, _, .var x => tax m x
  | _, _, .con _ => 0
  | _, _, .app f s => sites m f + sites m s
  | _, _, .lam t => sites m t

def loss (m : Nat) (K : List Nat) : {Γ : Ctx} → {a : Ty} → Nat → Tm Γ a → Nat
  | _, _, d, .var x => if d ∈ K then 0 else tax m x
  | _, _, _, .con _ => 0
  | _, _, d, .app f s => loss m K d f + loss m K (d + sites m f) s
  | _, _, d, .lam t => loss m K d t

theorem covered (t : Tm Γ a) (e : loss m K d t = 0) (i : Nat)
    (l : d ≤ i) (u : i < d + sites m t) : i ∈ K := by
  induction t generalizing d with
  | var x =>
    rw [sites,tax] at u
    rw [loss,tax] at e
    split at u
    · have r : i = d := by omega
      subst i
      split at e
      · assumption
      · contradiction
    · omega
  | con => rw [sites] at u; omega
  | app f s p q =>
    rw [sites] at u
    rw [loss] at e
    by_cases w : i < d + sites m f
    · exact p (Nat.eq_zero_of_add_eq_zero_right e) l w
    · exact q (Nat.eq_zero_of_add_eq_zero_left e) (Nat.le_of_not_lt w) (by omega)
  | lam t ih => exact ih e l u

theorem number (t : Tm Γ a) (e : loss m K 0 t = 0) : sites m t ≤ K.length := by
  have h : List.range (sites m t) ⊆ K := by
    intro i u
    exact covered t e i (Nat.zero_le _) (by simpa only [Nat.zero_add] using List.mem_range.mp u)
  simpa only [List.length_range] using List.nodup_range.length_le_of_subset h

def select (m : Nat) (K : List Nat) : {Γ Δ : Ctx} → {a : Ty} → Nat → Tm Γ a →
    Sub Γ Δ → Sub Γ Δ → Tm Δ a
  | _, _, _, d, .var x, σ, τ => if d ∈ K then σ x else τ x
  | _, _, _, _, .con i, _, _ => .con i
  | _, _, _, d, .app f s, σ, τ =>
    .app (select m K d f σ τ) (select m K (d + sites m f) s σ τ)
  | _, _, _, d, .lam t, σ, τ => .lam (select m K d t (slift σ) (slift τ))

theorem select_sub (t : Tm Γ a) (σ τ : Sub Γ Δ) (δ : Sub Δ Ξ) :
    sub δ (select m K d t σ τ) =
      select m K d t (fun i => sub δ (σ i)) (fun i => sub δ (τ i)) := by
  induction t generalizing Δ Ξ d with
  | var => simp only [select]; split <;> rfl
  | con => rfl
  | app _ _ l r => simp only [select,sub,l,r]
  | lam t ih =>
    simp only [select,sub,ih]
    congr 2 <;> funext _ i <;> cases i
    all_goals first | rfl | simp only [slift,sub_ren,ren_sub,shift]

theorem track_select (t : Tm Γ a) (σ τ : Sub Γ Δ)
    (e : Assignment Tree Δ) (w : List Nat → Assignment Tree Δ)
    (h : ∀ {b} (i : Var Γ b) (k : Nat), Tracks b (eval rigid e (σ i))
      (fun L => eval rigid (w L) (if k ∈ L then σ i else τ i))) (d : Nat) :
    Tracks a (eval rigid e (sub σ t)) (fun L => eval rigid (w L) (select m L d t σ τ)) := by
  induction t generalizing Δ d with
  | var i => exact h i d
  | con i => exact tracked_const _ i
  | app f s l r =>
    have k := l σ τ e w h d
    rw [Tracks] at k
    exact k _ _ (r σ τ e w h (d + sites m f))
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

theorem restore_sites {t : Tm Γ a} (A : Sub Γ Δ) {B : Tm Δ a} (e : Conv (sub A t) B) :
    ∃ K : List Nat, K.length ≤ heads (nf B) ∧
      Conv (sub A (select Γ.length K 0 t vars (fun x => sub blank (A x)))) B := by
  let τ : Sub Γ Δ := fun x => sub blank (A x)
  have v := track_select (m := Γ.length) t A τ reflectVars (fun _ => reflectVars)
    (fun x d => argument (A x) d) 0
  obtain ⟨K,l,q⟩ := (quote a).1 _ _ v Δ.length
  have s := q K (fun _ p => p)
  change K.length ≤ heads (nf (sub A t)) at l
  rw [e.same_nf] at l
  change nf (select Γ.length K 0 t A τ) = nf (sub A t) at s
  refine ⟨K,l,conv_iff.mpr ?_⟩
  rw [select_sub]
  have h : (fun {b} (x : Var Γ b) => sub A (sub blank (A x))) = @τ := by
    funext b x
    rw [sub_sub]
    simp only [blank,sub_spare,τ]
    rfl
  rw [h]
  exact s.trans e.same_nf

theorem select_used (K : List Nat) (d : Nat) (t : Tm Γ a) (u : Uses S t) (τ : Sub Γ Γ)
    (h : ∀ {b} (i : Var Γ b), Uses S (τ i)) : Uses S (select m K d t vars τ) := by
  induction t generalizing d with
  | var i =>
    rw [select]
    split
    · trivial
    · exact h i
  | con _ => exact u
  | app f _ l r => exact ⟨l d u.1 τ h,r (d + sites m f) u.2 τ h⟩
  | lam _ ih =>
    rw [select,identity_lift,Uses]
    apply ih d u
    intro _ i
    cases i with
    | vz => trivial
    | vs i => exact renamed _ (h i) _

theorem select_gap (t : Tm Γ a) (d : Nat) {τ : Sub Γ Γ} {e f : Rates Γ}
    (w : Tariff m τ e f) : Gap a (loss m K d t) (price e t) (price f (select m K d t vars τ)) := by
  induction t generalizing d with
  | var x =>
    simp only [loss,select]
    split
    · exact w.2.1 x
    · exact w.2.2 x
  | con _ => exact (measures _).1 0 0 0 (Nat.le_refl _)
  | app fn _ l r =>
    have p := l d w
    rw [Gap] at p
    exact p _ _ _ (r (d + sites m fn) w)
  | lam _ ih =>
    rw [select,identity_lift]
    exact binder fun _ _ _ k => ih d (uplift w k)

/-- No order bound. The number of all parameter occurrences in this
beta-normal body is at most the number of heads of the observed answer. -/
theorem few_sites (A : Sub Γ Δ) (ok : ∀ {b} (i : Var Γ b), Uses S (A i))
    (t : Tm Γ a) (u : Uses S t) :
    ∃ v : Tm Γ a, Uses S v ∧ Conv (sub A v) (sub A t) ∧
      Normal v ∧ sites Γ.length v ≤ heads (nf (sub A t)) := by
  obtain ⟨v,⟨w,e⟩,min⟩ := least (cost A) (fun r => Uses S r ∧ Conv (sub A r) (sub A t))
    t ⟨u,.refl _⟩
  have rate := initial A
  have n : Normal v := by
    rcases Rigid.beta_step v w with n|⟨y,o,k,d⟩
    · exact n
    · have h := min y ⟨o,(k.symm.subst A).trans e⟩
      have s := cheaper A 1 (d _ _ rate.2.1)
      omega
  obtain ⟨K,l,q⟩ := restore_sites A e
  have p := min _ ⟨select_used (m := Γ.length) K 0 v w (fun i => sub blank (A i))
    (fun i => sub_used (A i) (ok i) _ fun _ => spare_used _ _),q⟩
  have d := cheaper A _ (select_gap (K := K) v 0 rate)
  have z : loss Γ.length K 0 v = 0 := by omega
  exact ⟨v,w,e,n,Nat.le_trans (number v z) l⟩

end Matching.OnceSix.Rigid.Sites
