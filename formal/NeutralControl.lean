import FiniteModel

/-! One successful quotation in a frame F guarantees equality of two
quotations in a different frame G. The first run may have a different
type context after substitution. It need not produce the other target. -/
namespace Matching.Neutral

def Guard (s u v : Frame.PartialCode) :=
  ∀ n c, s n = some c → u = v

def Control (F G : Frame) : (a : Ty) → F.Value a → G.Value a → G.Value a → Prop
  | .atom _, x, y, z => ∀ n c, F.read x n = some c → y = z
  | .arr a b, f, g, h => ∀ x y z, Control F G a x y z → Control F G b (f x) (g y) (h z)

variable {F G : Frame} {a b : Ty} {i : Nat} {Γ Δ Θ : Ctx}

theorem join {s u v t p q : Frame.PartialCode} (a : Ty) (l : Guard s u v)
    (r : Guard t p q) :
    Guard (fun n => Frame.combine a (s n) (t n))
      (fun n => Frame.combine a (u n) (p n)) (fun n => Frame.combine a (v n) (q n)) := by
  intro n c e
  dsimp only at e
  cases w : s n with
  | none => rw [w] at e; contradiction
  | some f =>
    cases h : t n with
    | none => rw [w,h] at e; simp [Frame.combine] at e
    | some x => rw [l _ _ w,r _ _ h]

theorem view (F G : Frame) (a : Ty) :
    (∀ x y z, Control F G a x y z →
      Guard ((F.view a).down x) ((G.view a).down y) ((G.view a).down z)) ∧
    (∀ s u v, Guard s u v →
      Control F G a ((F.view a).up s) ((G.view a).up u) ((G.view a).up v)) := by
  induction a with
  | atom i =>
    constructor
    · intro x y z p n c e
      exact congrArg (G.view (.atom i)).down (p _ _ e)
    · intro s u v p n c e
      exact congrArg (G.view (.atom i)).up (p n c ((F.clipped s n c).mp e).2.1)
  | arr a b ia ib =>
    constructor
    · intro f g h p n c e
      funext j
      simp only [Frame.view] at e ⊢
      obtain ⟨w,r,_⟩ := Option.map_eq_some_iff.mp e
      have q := ia.2 (fun _ => some (.var n)) (fun _ => some (.var j)) _ (fun _ _ _ => rfl)
      have eq := ib.1 _ _ _ (p _ _ _ q) (n+1) w r
      rw [eq]
    · intro s u v p x y z r
      exact ib.2 _ _ _ (join a p (ia.1 _ _ _ r))

theorem term (t : Tm Γ a) (e : Assignment F.Base Γ) (u v : Assignment G.Base Γ)
    (r : ∀ {b} (j : Var Γ b), Control F G b (e j) (u j) (v j)) :
    Control F G a (eval F.interp e t) (eval G.interp u t) (eval G.interp v t) := by
  induction t with
  | var x => exact r x
  | con j => exact (view F G _).2 (fun _ => some (.con j)) _ _ (fun _ _ _ => rfl)
  | app _ _ l m => exact l e u v r _ _ _ (m e u v r)
  | lam _ ih =>
    intro x y z g
    apply ih (extend x e) (extend y u) (extend z v)
    intro b j
    cases j with
    | vz => exact g
    | vs k => exact r k

theorem same (F G : Frame) (t : Tm Δ a) :
    Control F G a (F.denote t) (G.denote t) (G.denote t) :=
  term t F.env G.env G.env (fun x => (view F G _).2 (fun _ => some (.var x.level))
    _ _ (fun _ _ _ => rfl))

theorem guard_sub (t : Tm Γ a) (σ : Sub Γ Δ) (τ υ : Sub Γ Θ)
    (r : ∀ {b} (j : Var Γ b), Control F G b (F.denote (σ j)) (G.denote (τ j)) (G.denote (υ j))) :
    Guard ((F.view a).down (F.denote (sub σ t)))
      ((G.view a).down (G.denote (sub τ t))) ((G.view a).down (G.denote (sub υ t))) := by
  unfold Frame.denote
  rw [eval_sub,eval_sub,eval_sub]
  exact (view F G _).1 _ _ _ (term t _ _ _ r)

theorem transfer (t : Tm Γ a) (σ : Sub Γ Δ) (τ υ : Sub Γ Θ)
    {s : Tm Δ a} {r : Tm Θ a}
    (p : Conv (sub σ t) s) (q : Conv (sub τ t) r)
    (g : ∀ {b} (j : Var Γ b), Control (frame s) (frame r) b
      ((frame s).denote (σ j)) ((frame r).denote (τ j)) ((frame r).denote (υ j))) :
    Conv (sub υ t) r := by
  have m : (frame s).observe (sub σ t) = some (nf s) := by
    have e : (frame s).denote (sub σ t) = (frame s).denote s := p.semantic _ _
    rw [Frame.observe,e]
    exact ((frame s).accurate_nf s).2 ⟨fun _ z => z,Nat.lt_succ_self _⟩
  have z := guard_sub t σ τ υ g _ _ m
  have e : (frame r).denote (sub τ t) = (frame r).denote r := q.semantic _ _
  rw [e] at z
  apply conv_iff.mpr
  apply Eq.symm
  apply ((frame r).accurate_nf (sub υ t)).1
  rw [Frame.observe,← z]
  exact ((frame r).accurate_nf r).2 ⟨fun _ w => w,Nat.lt_succ_self _⟩

end Matching.Neutral
