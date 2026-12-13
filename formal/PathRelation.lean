import PathWords

/-! Related values agree at every readback that the remaining
    target words can observe. Terms see only related arguments. -/
namespace Matching.PathWords

def Reads (p : Paths) (i : Nat) (s t : Spine) :=
  ∀ d, Fits p i (s d) → s d = t d

def Rel : (a : Ty) → Paths → Obj a → Obj a → Prop
  | .atom i, p, x, y => Reads p i x y
  | .arr a b, p, f, g => ∀ q, Below q p → ∀ x y,
      Rel a (step q b.result) x y → Rel b q (f x) (g y)

variable {Γ : Ctx} {a b : Ty} {p q : Paths} {x y : Obj a}

theorem lower (h : Rel a p x y) (u : Below q p) : Rel a q x y := by
  cases a with
  | atom i => exact fun d f => h d (larger _ u f)
  | arr a b =>
    rw [Rel] at h ⊢
    exact fun r e => h r (e.trans u)

theorem absent (a : Ty) (h : live p a.result = false) (x y : Obj a) : Rel a p x y := by
  induction a with
  | atom i => exact fun d f => False.elim (Bool.false_ne_true (h.symm.trans (need _ f)))
  | arr a b _ ih =>
    rw [Rel]
    intro q le s t _
    exact lower (ih h _ _) le

theorem advance (h : Rel a (step p a.result) x y) : Rel a p x y := by
  induction a generalizing p with
  | atom i => exact fun d k => h d (fits_stay _ k)
  | arr a b _ ih =>
    rw [Rel] at h ⊢
    intro q le s t r
    apply ih
    apply h _ (closer le b.result)
    rwa [twice]

theorem view (a : Ty) :
    (∀ p (x y : Obj a), Rel a p x y →
      Reads p a.result ((bridge a).down x) ((bridge a).down y)) ∧
    (∀ p (s t : Spine), Reads p a.result s t →
      Rel a p ((bridge a).up s) ((bridge a).up t)) := by
  induction a with
  | atom i => exact ⟨fun _ _ _ h => h,fun _ _ _ h => h⟩
  | arr a b ha hb =>
    constructor
    · intro p x y h d k
      rw [Rel] at h
      have w := h p (.id _) _ _ (ha.2 _ (fun _ => .var d) _ (fun _ _ => rfl))
      exact congrArg Code.lam (hb.1 _ _ _ w (d+1) k)
    · intro p s t h
      rw [Rel]
      intro q le x y r
      refine hb.2 q (fun d => .app a (s d) ((bridge a).down x d))
        (fun d => .app a (t d) ((bridge a).down y d)) ?_
      intro d k
      rw [Fits] at k
      dsimp only
      rw [h d (larger _ le k.1),(ha.1 _ _ _ r) d k.2]

def Env (p : Paths) (e f : Assignment Tree Γ) :=
  ∀ {a} (x : Var Γ a), Rel a p (e x) (f x)

theorem term (t : Tm Γ a) (e f : Assignment Tree Γ) (h : Env p e f) :
    Rel a p (eval rigid e t) (eval rigid f t) := by
  induction t generalizing p with
  | var x => exact h x
  | con i => exact (view _).2 p (fun _ => .con i) _ (fun _ _ => rfl)
  | @lam a Γ b t ih =>
    rw [Rel]
    intro q le x y r
    apply advance
    apply ih
    intro c i
    cases i with
    | vz => exact r
    | vs j => exact lower (h j) ((shrink q _).trans le)
  | @app Γ a b f t l r =>
    have u := l e f h
    rw [Rel] at u
    exact u p (.id _) _ _ (lower (r e f h) (shrink _ _))

theorem preserve (P : Problem) (σ τ : Candidate P) (s : Solves P σ)
    (h : ∀ {a} (j : Var P.unknowns a),
      Rel a (budget P) (eval rigid reflectVars (σ j)) (eval rigid reflectVars (τ j))) :
    Solves P τ := by
  have k : Fits (budget P) P.result.result (nf (sub σ P.lhs)) := by
    rw [s.same_nf]
    exact fits_words _ _
  have eq : nf (sub σ P.lhs) = nf (sub τ P.lhs) := by
    unfold nf at k ⊢
    rw [eval_sub] at k
    rw [eval_sub,eval_sub]
    exact (view P.result).1 _ _ _ (term P.lhs _ _ h) 0 k
  exact conv_iff.mpr (eq.symm.trans s.same_nf)

end Matching.PathWords
