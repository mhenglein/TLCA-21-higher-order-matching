import Terminal

/-! Peel the common rigid structure in the long forms. Only the
    terminal subgoals use the implication between binary observations.
    Normalization may move a subterm, so compare spines at the actual
    depth where the head was reached. -/
namespace Matching.Cellular

variable {Γ Δ : Ctx} {a b : Ty} {m : Nat}

/-- At a full term, a bare leaf after leading lambdas always suffices.
    Otherwise follow lambdas and the left application spine. Its head
    must be rigid. Call the full test again in the argument positions. -/
def fits (m : Nat) : Code → Code → Bool → Bool
  | .lam x, c, q => q && (terminal c || match c with
    | .lam y => fits m x y true
    | _ => false)
  | .var j, c, q => (q && terminal c) || decide (m ≤ j)
  | .con _, _, _ => true
  | .app a f x, c, q => (q && terminal c) || match c with
    | .app b g y => decide (a = b) && (fits m f g false && fits m x y true)
    | _ => false

def shells (P : Problem) := fits P.unknowns.length (nf P.lhs) (nf P.rhs) true

def Rigid (m : Nat) (σ τ : Sub Γ Δ) :=
  ∀ {a} (x : Var Γ a), m ≤ x.level → ∃ y, σ x = .var y ∧ τ x = .var y

theorem more {σ τ : Sub Γ Δ} (h : Rigid m σ τ) (b : Ty) :
    Rigid m (slift (b := b) σ) (slift τ) := by
  intro a x le
  cases x with
  | vz => exact ⟨_,rfl,rfl⟩
  | vs x =>
    obtain ⟨y,p,q⟩ := h x le
    exact ⟨.vs y,congrArg (ren shift) p,congrArg (ren shift) q⟩

theorem nf_lam (t : Tm (a :: Γ) b) : nf (.lam t) = .lam (nf t) := by
  have e : @extend Γ a Tree ((bridge a).up (fun _ => .var Γ.length)) reflectVars =
      @reflectVars (a :: Γ) := by funext _ x; cases x <;> rfl
  unfold nf
  change Code.lam ((bridge b).down
    (eval rigid (extend ((bridge a).up (fun _ => .var Γ.length)) reflectVars) t)
    (Γ.length + 1)) = _
  rw [e]; rfl

def Reads (t : Tm Γ a) (s : Spine) := eval rigid reflectVars t = (bridge a).up s

def Prefix (σ τ : Sub Γ Δ) (v : Tm Γ a) (c : Code) :=
  ∃ s t : Spine, Reads (sub σ v) s ∧ Reads (sub τ v) t ∧
    (s Δ.length = c → t Δ.length = c)

theorem reads_app {v : Tm Γ (a ⇒ b)} {s : Spine} (p : Reads v s) (u : Tm Γ a) :
    Reads (.app v u) (fun d => .app a (s d) ((bridge a).down (eval rigid reflectVars u) d)) := by
  unfold Reads at *
  rw [eval,p]
  rfl

def Branch (m : Nat) (σ τ : Sub Γ Δ) (v : Tm Γ a) :=
  ∀ c, fits m (code v) c false = true → Prefix σ τ v c

def Whole (m : Nat) (σ τ : Sub Γ Δ) (v : Tm Γ a) :=
  ∀ c, fits m (code v) c true = true → nf (sub σ v) = c → nf (sub τ v) = c

theorem end_head {σ τ : Sub Γ Δ} {v : Tm Γ (.atom i)} (h : Better σ τ)
    (p : Branch m σ τ v) (l : Head v) : Whole m σ τ v := by
  intro c ok eq
  by_cases a : terminal c = true
  · exact (observed _ _ (better_term h v) (by rwa [eq])).symm.trans eq
  have b : fits m (code v) c false = true := by
    cases l <;> simp_all only [code,fits,Bool.eq_false_iff.mpr a,Bool.and_false,Bool.false_or]
  obtain ⟨s,t,r,y,z⟩ := p c b
  unfold Reads at r y
  change eval rigid reflectVars (sub σ v) Δ.length = c at eq
  change eval rigid reflectVars (sub τ v) Δ.length = c
  rw [r] at eq
  rw [y]
  exact z eq

theorem peel (v : Tm Γ a) {σ τ : Sub Γ Δ} (s : Better σ τ) (r : Rigid m σ τ) :
    (Long v → Whole m σ τ v) ∧ (Head v → Branch m σ τ v) := by
  induction v generalizing Δ with
  | var x =>
    have b : Branch m σ τ (.var x) := by
      intro c h
      simp only [code,fits,Bool.false_and,Bool.false_or,decide_eq_true_eq] at h
      obtain ⟨y,e,p⟩ := r x h
      dsimp only at e p
      simp only [Prefix,sub,e,p]
      exact ⟨fun _ => .var y.level,fun _ => .var y.level,rfl,rfl,fun z => z⟩
    exact ⟨by intro l; cases l with | base h => exact end_head s b h,fun _ => b⟩
  | con j =>
    have b : ∀ {Γ Δ : Ctx} {a : Ty} (σ τ : Sub Γ Δ),
        Branch m σ τ (.con j : Tm Γ a) :=
      fun _ _ _ _ => ⟨fun _ => .con j,fun _ => .con j,rfl,rfl,fun z => z⟩
    exact ⟨by intro l; cases l with | base h => exact end_head s (b _ _) h,fun _ => b _ _⟩
  | @lam a Γ b v ih =>
    refine ⟨?_,by intro h; cases h⟩
    intro l c p e
    cases l with
    | lam y =>
      simp only [code,fits,Bool.true_and,Bool.or_eq_true] at p
      rcases p with p|p
      · exact (observed _ _ (better_term s _) (e.symm ▸ p)).symm.trans e
      rw [sub,nf_lam] at e
      subst c
      rw [sub,nf_lam]
      exact congrArg Code.lam ((ih (better_lift s a) (more r a)).1 y _ p rfl)
  | @app Γ a b f v ihf ihv =>
    have z (l : Head (.app f v)) : Branch m σ τ (.app f v) := by
      cases l with
      | app hf hv =>
        intro c ok
        cases c <;> simp only [code,fits,Bool.false_and,Bool.false_or,Bool.false_eq_true,
          Bool.and_eq_true,decide_eq_true_eq] at ok
        case app b g y =>
          obtain ⟨rfl,u,w⟩ := ok
          obtain ⟨j,k,p,q,link⟩ := (ihf s r).2 hf g u
          refine ⟨_,_,reads_app p (sub σ v),reads_app q (sub τ v),?_⟩
          intro eq
          have e := Code.app.inj eq
          exact congr (congrArg (Code.app a) (link e.2.1)) ((ihv s r).1 hv y w e.2.2)
        all_goals contradiction
    exact ⟨by intro l; cases l with | base h => exact end_head s (z h) h,z⟩

end Matching.Cellular
