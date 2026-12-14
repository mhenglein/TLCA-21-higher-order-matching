import Ceiling

/-! Ground observations at the calls needed by a single input.
A query gives all the remaining arguments, and then one readback slot.
We may change every unknown at once. All test arguments come from the
old model and all bound inputs are shared by the two evaluations. -/
namespace Matching.CallDemand

open Rows

variable {F : Frame} {K : Sig} {d : Nat} {h : 2 ≤ d} {a b : Ty} {Γ : Ctx}

def Query (F : Frame) : Ty → Type
  | .atom _ => Nat
  | .arr a b => F.Value a × Query F b

def ask (F : Frame) : (a : Ty) → F.Value a → Query F a → Option Code
  | .atom _, x, n => F.read x n
  | .arr _ b, f, q => ask F b (f q.1) q.2

def Valid (F : Frame) (K : Sig) (h : 2 ≤ d) : (a : Ty) → Query F a → Prop
  | .atom _, n => Nat.lt n F.limit
  | .arr a b, q => Inside F K h a q.1 ∧ Valid F K h b q.2

def Keeps (F : Frame) (a : Ty) (x y : F.Value a) (q : Query F a) :=
  Positive.Extends (ask F a x q) (ask F a y q)

theorem keep {x y : F.Value a} (p : Below F K h a x y)
    {q : Query F a} (g : Valid F K h a q) : Keeps F a x y q := by
  induction a with
  | atom => exact p.2.2 _
  | arr a b _ ih =>
    exact ih (p.2.2 _ _ (reflexive g.1)) g.2

theorem all {x y : F.Value a} (hx : Inside F K h a x) (hy : Inside F K h a y)
    (p : ∀ q, Valid F K h a q → Keeps F a x y q) : Below F K h a x y := by
  induction a with
  | atom i =>
    refine ⟨hx,hy,?_⟩
    intro n
    by_cases v : n < F.limit
    · exact p n v
    · intro c e
      simp [Frame.read,v] at e
  | arr a b _ ih =>
    apply (diagonal hx hy).mpr
    intro u hu
    exact ih (inside_app hx hu) (inside_app hy hu) fun q hq => p (u,q) ⟨hu,hq⟩

def start (F : Frame) : (a : Ty) → Nat → Query F a
  | .atom _, n => n
  | .arr a b, n => ((F.view a).up (fun _ => some (.var n)), start F b (n+1))

theorem initial (K : Sig) (h : 2 ≤ d) {x : F.Value a} {n : Nat} {c : Code}
    (p : (F.view a).down x n = some c) :
    Valid F K h a (start F a n) ∧
      ∀ y, Keeps F a x y (start F a n) → (F.view a).down y n = some c := by
  induction a generalizing n c with
  | atom i =>
    refine ⟨?_,fun _ g => g _ p⟩
    change F.read x n = _ at p
    by_cases q : n < F.limit
    · exact q
    · simp [Frame.read,q] at p
  | arr a b _ ih =>
    let u := (F.view a).up (fun _ => some (.var n))
    change ((F.view b).down (x u) (n+1)).map Code.lam = _ at p
    cases e : (F.view b).down (x u) (n+1) with
    | none => rw [e] at p; contradiction
    | some w =>
      obtain ⟨v,m⟩ := ih e
      refine ⟨⟨probe F K h a n,v⟩,?_⟩
      intro y g
      change ((F.view b).down (y u) (n+1)).map Code.lam = _
      rw [m (y u) g,← e]
      exact p

abbrev Needs (F : Frame) (Γ : Ctx) := ∀ {a}, Var Γ a → Query F a → Prop

def under (D : Needs F Γ) : Needs F (a :: Γ)
  | _, .vz, _ => True
  | _, .vs x, q => D x q

def InModel (F : Frame) (K : Sig) (h : 2 ≤ d) (e : Assignment F.Base Γ) :=
  ∀ {a} (x : Var Γ a), Inside F K h a (e x)

theorem model_eval {e : Assignment F.Base Γ} (he : InModel F K h e)
    {t : Tm Γ a} (u : Uses K t) : Inside F K h a (eval F.interp e t) :=
  (sides (term_below t u e e fun x => reflexive (he x))).1

theorem model_extend {e : Assignment F.Base Γ} (he : InModel F K h e)
    {x : F.Value a} (hx : Inside F K h a x) : InModel F K h (extend x e) := by
  intro _ i
  cases i with
  | vz => exact hx
  | vs j => exact he j


/-- For a possible replacement argument y, one test x below y suffices
if the old function already gives the required success on x. -/
def Covers (F : Frame) (K : Sig) (h : 2 ≤ d)
    (f : F.Value (a ⇒ b)) (s : F.Value a) (q : Query F b)
    (R : Query F a → Prop) (U : F.Value a → Prop) :=
  ∀ y, Inside F K h a y → (∀ r, R r → Valid F K h a r → Keeps F a s y r) →
    ∃ x, U x ∧ Below F K h a x y ∧ Keeps F b (f s) (f x) q

/-- Always available. It asks for the function only at the original argument. -/
theorem original {s : F.Value a} (hs : Inside F K h a s)
    (f : F.Value (a ⇒ b)) (q : Query F b) :
    Covers F K h f s q (Valid F K h a) (fun x => x = s) :=
  fun _ hy v => ⟨s,rfl,all hs hy (fun r hr => v r hr hr),fun _ e => e⟩

inductive Trace (F : Frame) (K : Sig) (h : 2 ≤ d) :
    {Γ : Ctx} → {a : Ty} → Needs F Γ → Assignment F.Base Γ → Tm Γ a → Query F a → Prop
  | skip {Γ : Ctx} {a : Ty} {D : Needs F Γ} {e : Assignment F.Base Γ} {t : Tm Γ a} {q : Query F a}
      (p : ask F a (eval F.interp e t) q = none) : Trace F K h D e t q
  | var {Γ : Ctx} {a : Ty} {D : Needs F Γ} {e : Assignment F.Base Γ} {x : Var Γ a} {q : Query F a}
      (p : D x q) : Trace F K h D e (.var x) q
  | con {Γ : Ctx} {a : Ty} {D : Needs F Γ} {e : Assignment F.Base Γ} {i : Nat} {q : Query F a} :
      Trace F K h D e (.con i) q
  | lam {Γ : Ctx} {a b : Ty} {D : Needs F Γ} {e : Assignment F.Base Γ}
      {t : Tm (a :: Γ) b} {q : Query F (a ⇒ b)}
      (p : Trace F K h (under D) (extend q.1 e) t q.2) : Trace F K h D e (.lam t) q
  | app {Γ : Ctx} {a b : Ty} {D : Needs F Γ} {e : Assignment F.Base Γ}
      {f : Tm Γ (a ⇒ b)} {s : Tm Γ a} {q : Query F b} {R : Query F a → Prop}
      {U : F.Value a → Prop}
      (w : Covers F K h (eval F.interp e f) (eval F.interp e s) q R U)
      (left : ∀ x, U x → Inside F K h a x → Trace F K h D e f (x,q))
      (right : ∀ r, R r → Valid F K h a r → Trace F K h D e s r) :
      Trace F K h D e (.app f s) q

def Meets (F : Frame) (K : Sig) (h : 2 ≤ d) (D : Needs F Γ)
    (e g : Assignment F.Base Γ) :=
  ∀ {a} (x : Var Γ a) (q : Query F a), D x q → Valid F K h a q → Keeps F a (e x) (g x) q

theorem transfer {e g : Assignment F.Base Γ} {D : Needs F Γ} {t : Tm Γ a}
    {q : Query F a} (p : Trace F K h (@D) (@e) t q)
    (hu : Uses K t) (hg : InModel F K h g) (m : Meets F K h D e g)
    (v : Valid F K h a q) :
    Keeps F a (eval F.interp e t) (eval F.interp g t) q := by
  induction p with
  | skip no =>
    intro c e
    rw [no] at e
    contradiction
  | var d => exact m _ _ d v
  | con => exact fun _ e => e
  | lam _ ih =>
    apply ih hu (model_extend hg v.1) _ v.2
    intro c x r d vr
    cases x with
    | vz => exact fun _ e => e
    | vs x => exact m x r d vr
  | @app Γ a b D e f s q R U w _ _ ihf ihs =>
    have hf := model_eval hg (t := f) hu.1
    have hs := model_eval hg (t := s) hu.2
    obtain ⟨x,hx,le,gives⟩ := w _ hs fun r hr vr =>
      ihs r hr vr hu.2 hg m vr
    have eq := ihf x hx (sides le).1 hu.1 hg m ⟨(sides le).1,v⟩
    have last := keep ((reflexive hf).2.2 _ _ le) v
    exact fun _ e => last _ (eq _ (gives _ e))


/-- With a requirement for every valid call there is always a trace.
Use 'skip' to drop a failed branch when tracing a concrete example. -/
theorem available {e : Assignment F.Base Γ} (he : InModel F K h e)
    {D : Needs F Γ} (tot : ∀ {a} (x : Var Γ a) (q : Query F a), Valid F K h a q → D x q)
    (t : Tm Γ a) (u : Uses K t) {q : Query F a} (v : Valid F K h a q) :
    Trace F K h D e t q := by
  induction t with
  | var x => exact .var (tot x q v)
  | con => exact .con
  | lam _ ih =>
    apply Trace.lam
    apply ih (model_extend he v.1) _ u v.2
    intro c x r vr
    cases x with
    | vz => trivial
    | vs j => exact tot j r vr
  | app f s ihf ihs =>
    apply Trace.app (original (model_eval he (t := s) u.2) _ q)
    · intro x _ hx
      exact ihf he tot u.1 ⟨hx,v⟩
    · intro r _ hr
      exact ihs he tot u.2 hr

variable {P : Problem} {e g : Assignment (frame P.rhs).Base P.unknowns}

def Plan (P : Problem) (h : 2 ≤ d) (e : Assignment (frame P.rhs).Base P.unknowns)
    (D : Needs (frame P.rhs) P.unknowns) :=
  Trace (frame P.rhs) P.alphabet h D e P.lhs (start (frame P.rhs) P.result 0)

theorem inside_of_universal (u : LimitTest.Universal P e) (h : 2 ≤ d) :
    InModel (frame P.rhs) P.alphabet h e :=
  fun x => enter ((LimitTest.universal_iff e).mp u d (Nat.le_trans (by decide : 1 ≤ 2) h) x)

theorem full (u : LimitTest.Universal P e) (r : Reads P e) (h : 2 ≤ d) :
    Plan P h e (fun {a} _ q => Valid (frame P.rhs) P.alphabet h a q) :=
  available (inside_of_universal u h) (fun _ _ v => v) P.lhs
    (allowed_term (fun _ p => List.mem_append_left _ p))
    (initial P.alphabet h (F := frame P.rhs) (a := P.result) (x := eval (frame P.rhs).interp e P.lhs) r).1

theorem read {D : Needs (frame P.rhs) P.unknowns}
    (r : Reads P e) (p : Plan P h e D) (hg : InModel (frame P.rhs) P.alphabet h g)
    (m : Meets (frame P.rhs) P.alphabet h D e g) : Reads P g := by
  obtain ⟨v,f⟩ := initial P.alphabet h (F := frame P.rhs) (a := P.result)
    (x := eval (frame P.rhs).interp e P.lhs) r
  exact f _ (transfer p (allowed_term (fun _ z => List.mem_append_left _ z)) hg m v)

theorem solve {D : Needs (frame P.rhs) P.unknowns}
    (r : Reads P e) (p : Plan P h e D) (σ : Candidate P) (ok : ∀ {a} (x : Var P.unknowns a),
      Uses P.alphabet (σ x))
    (m : Meets (frame P.rhs) P.alphabet h D e (values (frame P.rhs) σ)) :
    Solves P σ := by
  have good := read r p (fun x => Ceiling.denoted (ok x)) m
  let F := frame P.rhs
  have q : F.observe (sub σ P.lhs) = some (nf P.rhs) := by
    unfold Frame.observe Frame.denote
    rw [eval_sub]
    exact good
  exact conv_iff.mpr (((F.accurate_nf _).1 _ q).symm)

end Matching.CallDemand
