import NeutralControl
import Positive

/-! In one run a marker not occurring in the result is invisible.
In two other runs we can change the value assigned there, even in the
presence of new constant functions or other invisible positions. -/
namespace Matching.Neutral

variable {F G : Frame} {a b : Ty} {i : Nat} {Γ Δ Θ : Ctx}

def Mute (F : Frame) : (a : Ty) → F.Value a → Prop
  | .atom _, x => ∀ n c, F.read x n ≠ some c
  | .arr a b, f => ∀ x : F.Value a, Mute F b (f x)

theorem any_values {x : F.Value a} (m : Mute F a x) (y z : G.Value a) :
    Control F G a x y z := by
  induction a with
  | atom _ => exact fun n c e => (m n c e).elim
  | arr _ _ _ ih => exact fun x' y' z' _ => ih (m x') (y y') (z z')

def fixed (Γ : Ctx) : (a : Ty) → Nat → Tm Γ a
  | .atom _, c => .con c
  | .arr a b, c => .lam (fixed (a :: Γ) b c)

theorem fixed_value (a : Ty) (c : Nat) (e : Assignment F.Base Γ) :
    eval F.interp e (fixed Γ a c) = F.denote (fixed Δ a c) := by
  induction a generalizing Γ Δ with
  | atom i => rfl
  | arr a b _ ih =>
    funext x
    exact ih (Δ := a :: Δ) (extend x e) |>.trans
      (ih (Δ := a :: Δ) (extend x (F.env (Γ := Δ)))).symm

theorem constant_aux (F G : Frame) (a : Ty) (v : F.Value a) (c : Nat) :
    Control F G a v (G.denote (fixed Θ a c)) (G.denote (fixed Θ a c)) := by
  induction a generalizing Θ with
  | atom _ => exact fun _ _ _ => rfl
  | arr a b _ ih =>
    intro x y z _
    change Control F G b (v x) (eval G.interp (extend y G.env) (fixed (a :: Θ) b c))
      (eval G.interp (extend z G.env) (fixed (a :: Θ) b c))
    rw [fixed_value (Δ := Θ),fixed_value (Δ := Θ)]
    exact ih (v x)

theorem unused (a : Ty) {c : Nat} (m : Code.con c ∉ F.pool) :
    Mute F a (F.denote (fixed Δ a c)) := by
  induction a generalizing Δ with
  | atom i =>
    intro n z e
    obtain ⟨_,eq,r⟩ := (F.clipped (fun _ => some (.con c)) _ _).mp e
    exact m ((Option.some.inj eq).symm ▸ r)
  | arr a b _ ih =>
    intro x
    change Mute F b (eval F.interp (extend x F.env) (fixed (a :: Δ) b c))
    rw [fixed_value (Δ := Δ)]
    exact ih

/-- The auxiliary result is independent of the latest marker position.
Other positions can be supplied by the same term, reset to a constant
on the auxiliary, or varied arbitrarily at a muted main position. -/
theorem change (t : Tm (b :: Γ) a) (σ : Sub Γ Δ) (τ υ : Sub Γ Θ)
    (x y : Tm Θ b) {s : Tm Δ a} {r : Tm Θ a} {c : Nat}
    (m : Code.con c ∉ (nf s).parts)
    (p : Conv (sub (push (fixed Δ b c) σ) t) s)
    (q : Conv (sub (push x τ) t) r)
    (g : ∀ {d} (j : Var Γ d), Control (frame s) (frame r) d
      ((frame s).denote (σ j)) ((frame r).denote (τ j)) ((frame r).denote (υ j))) :
    Conv (sub (push y υ) t) r := by
  apply transfer _ _ _ _ p q
  intro d j
  cases j with
  | vz => exact any_values (unused b m) _ _
  | vs k => exact g k

theorem leaf_top (c : Nat) (v : F.Value a) (e : F.pool = [.con c]) :
    Positive.Preserves F a Δ v (F.denote (fixed Δ a c)) := by
  induction a generalizing Δ with
  | atom i =>
    intro Θ ρ h z p
    have t : Θ.length < F.limit := by
      by_cases w : Θ.length < F.limit
      · exact w
      · simp [Frame.read,w] at p
    have mem : z ∈ F.pool := by
      simp only [Frame.read,dite_eq_left t] at p
      obtain ⟨u,_,rfl⟩ := Option.map_eq_some_iff.mp p
      exact u.property
    rw [e,List.mem_singleton] at mem
    subst z
    exact (F.clipped (fun _ => some (.con c)) _ _).mpr ⟨t,rfl,by rw [e]; exact List.mem_cons_self⟩
  | arr a b _ ih =>
    intro Θ ρ h x y _
    change Positive.Preserves F b Θ (v (F.denote x))
      (eval F.interp (extend (F.denote y) F.env) (fixed (a :: Δ) b c))
    rw [fixed_value (Δ := Θ)]
    exact ih _

/-- At a test for a single leaf, changing any one supplied argument
to a constant function at that serial preserves success. -/
theorem reset (t : Tm (b :: Γ) (.atom i)) (σ : Sub Γ Δ) (x : Tm Δ b) (c : Nat)
    (p : Conv (sub (push x σ) t) (.con c)) :
    Conv (sub (push (fixed Δ b c) σ) t) (.con c) := by
  let u := (.con c : Tm Δ (.atom i))
  let R := frame u
  have g : ∀ {d} (j : Var (b :: Γ) d), Positive.Preserves R d Δ
      (R.denote (push x σ j)) (R.denote (push (fixed Δ b c) σ j)) := by
    intro d j
    cases j with
    | vz => exact leaf_top c _ rfl
    | vs k => exact Positive.identity R (σ k)
  have z := Positive.term R t _ _ g (fun j => j) weak_id
  have w : R.denote (sub (push x σ) t) = R.denote u := p.semantic _ _
  rw [w] at z
  exact conv_iff.mpr (((R.accurate_nf (sub (push (fixed Δ b c) σ) t)).1 _ (z _ ((R.accurate_nf u).2
    ⟨fun _ k => k,Nat.lt_succ_self _⟩))).symm)

end Matching.Neutral
