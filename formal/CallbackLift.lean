import CallbackFamily

/-! At a lambda one new name represents all the readback levels.
Thus the union over levels costs only one support. -/
namespace Matching.Callback

variable {E : List Nat} {d n i : Nat} {a b : Ty} {x : Family a} {z : Measure} {c : Bool}

theorem attach_family (g : Strong E (O 0) d z)
    (h : ∀ j, Real a d (x j)) (u : Safe E (read x)) (c : Bool) :
    Strong E (O 0) d (fun j => attach c a (z j) (down a (x j))) := by
  refine ⟨?_,g.safe.attach u _ _⟩
  intro j
  refine ⟨?_,(g.real j).cell.1.both (h j).down c a⟩
  intro w p
  have l : Linked w (z j) (z j) := (g.real j).natural _ p
  exact l.attach ((lift_view w a).2 _ _ ((h j).natural w p)) _ _

theorem strong_view (E : List Nat) (a : Ty) :
    (∀ d c (z : Measure), Strong E (O 0) d z → Strong E a d (fun j => up a c (z j))) ∧
    (∀ d x, Strong E a d x → Safe E (read x)) := by
  induction a with
  | atom => exact ⟨fun _ _ _ h => h,fun _ _ h => h.safe⟩
  | arr a b ih iu =>
    constructor
    · intro d c z g
      refine ⟨fun j => (real_view _).1 _ _ _ (g.real j).natural (g.real j).cell,?_⟩
      intro n le x h
      exact iu.1 n c _ (attach_family (g.more le) h.real (ih.2 _ _ h) c)
    · intro d x h
      have u := ih.1 (d+1) false _ (at_ground (real_dot 0 (Nat.lt_succ_self d)))
      exact quote_safe h.real (iu.2 _ _ ((h.more (Nat.le_succ _)).apply u))

theorem Strong.readable (h : Strong E a d x) : Safe E (read x) := (strong_view _ _).2 _ _ h

theorem strong_rigid (E : List Nat) (d : Nat) (a : Ty) (c : Bool) (s : Spine) :
    Strong E a d (fun _ => up a c (plain s)) :=
  (strong_view _ _).1 d c _ (at_ground (real_rigid (O 0) d false s))

abbrev Envs (Γ : Ctx) := Mode → Env Γ
def Supports (E : List Nat) (d : Nat) (e : Envs Γ) :=
  ∀ {b} (i : Var Γ b), Strong E b d (fun j => e j i)

theorem through {e : Envs Γ} (h : Supports E d e) (c : Bool) (t : Tm Γ a) :
    Strong E a d (fun j => value c (e j) t) := by
  induction t generalizing d with
  | var i => exact h i
  | con i => exact strong_rigid _ _ _ c (fun _ => .con i)
  | app _ _ ih iu => exact (ih h).apply (iu h)
  | lam t ih =>
    rw [Strong]
    refine ⟨fun j => real_value (fun i => (h i).real j) c _,?_⟩
    intro n le u g
    have s : Supports E n (fun j => extendBy (u j) (e j)) := by
      intro _ i
      cases i with
      | vz => exact g
      | vs i => exact (h i).more le
    have r := ih s
    simp only [← value_lam] at r
    exact r

theorem pass (E : List Nat) (d : Nat) (c : Bool) (t : Tm Γ a) :
    Strong E a d (fun _ => value c (names c) t) :=
  through (e := fun _ => names c) (fun i => strong_rigid E d _ c (fun _ => .var i.level)) c t

end Matching.Callback
