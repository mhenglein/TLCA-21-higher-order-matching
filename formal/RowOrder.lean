import RowKripke
import Positive

/-!
Positive observations for the unannotated row relaxation. At a fixed
budget k, compare functions only on arguments derivable at that same
budget with reflected variables also available. These include the
arguments needed by readback. No term denoting a relaxed column is assumed.
-/
namespace Matching.Rows

variable {k : Nat} {a c : Ty} {F : Frame} {K : Sig}

/-- Keep the probes separate from the alphabet for the unknowns. -/
def probes (F : Frame) (h : 2 ≤ k) : World F.Base k :=
  ⟨1, Nat.le_trans (by decide : 1 ≤ 2) h,
    fun b x => ∃ n, x = fun _ => (F.view b).up (fun _ => some (.var n))⟩

def Inside (F : Frame) (K : Sig) (h : 2 ≤ k) (a : Ty) (x : F.Value a) :=
  Der K F.interp k (probes F h) a (fun _ => x) true

variable {h : 2 ≤ k}

theorem enter {x : F.Value a} {hk : 1 ≤ k} (d : Pass K F.interp hk a x) :
    Inside F K h a x := by
  unfold Inside
  exact reindex (z := probes F h) d (fun _ => (0 : Fin 1)) (fun {_ _} e => False.elim e)

theorem inside_app {f : F.Value (a ⇒ c)} {x : F.Value a}
    (hf : Inside F K h (a ⇒ c) f) (hx : Inside F K h a x) :
    Inside F K h c (f x) :=
  application hf hx

theorem at_row {w : World F.Base k} {v : Fin w.n → F.Value a} {q : Bool}
    (d : Der K F.interp k w a v q) (i : Fin w.n)
    (e : ∀ {b} {x : Fin w.n → F.Value b}, w.given b x → Inside F K h b (x i)) :
    Inside F K h a (v i) :=
  substitute (z := probes F h) d (fun _ => i) (fun g => e g)

def Below (F : Frame) (K : Sig) (h : 2 ≤ k) :
    (a : Ty) → F.Value a → F.Value a → Prop
  | .atom i, x, y =>
    Inside F K h (.atom i) x ∧ Inside F K h (.atom i) y ∧
      ∀ n, Positive.Extends (F.read x n) (F.read y n)
  | .arr a c, f, g =>
    Inside F K h (a ⇒ c) f ∧ Inside F K h (a ⇒ c) g ∧
      ∀ x y, Below F K h a x y → Below F K h c (f x) (g y)

theorem sides {x y : F.Value a} (r : Below F K h a x y) :
    Inside F K h a x ∧ Inside F K h a y := by
  cases a <;> exact ⟨r.1, r.2.1⟩

theorem probe (F : Frame) (K : Sig) (h : 2 ≤ k) (a : Ty) (n : Nat) :
    Inside F K h a ((F.view a).up (fun _ => some (.var n))) :=
  (reflect_reify K F.interp k a).2 _ _ ((reflect_reify K F.interp k a).1 _ _
    (.var ⟨n,rfl⟩))

theorem observe (F : Frame) (K : Sig) (h : 2 ≤ k) (a : Ty) :
    (∀ x y, Below F K h a x y → ∀ n,
      Positive.Extends ((F.view a).down x n) ((F.view a).down y n)) ∧
    (∀ s t : Frame.PartialCode, Inside F K h a ((F.view a).up s) →
      Inside F K h a ((F.view a).up t) → (∀ n, Positive.Extends (s n) (t n)) →
        Below F K h a ((F.view a).up s) ((F.view a).up t)) := by
  induction a with
  | atom i =>
    constructor
    · intro x y r
      exact r.2.2
    · intro s t hs ht p
      refine ⟨hs,ht,?_⟩
      intro n z e
      obtain ⟨l,q,g⟩ := (F.clipped _ _ _).mp e
      exact (F.clipped _ _ _).mpr ⟨l,p n z q,g⟩
  | arr a c iha ihc =>
    constructor
    · intro f g r n z e
      have hp := probe F K h a n
      have rel := iha.2 _ _ hp hp (fun _ _ q => q)
      have v := ihc.1 _ _ (r.2.2 _ _ rel) (n+1)
      simp only [Frame.view] at e ⊢
      cases q : (F.view c).down (f ((F.view a).up (fun _ => some (.var n)))) (n+1) with
      | none => rw [q] at e; contradiction
      | some x => rw [q] at e; rw [v x q]; exact e
    · intro s t hs ht p
      refine ⟨hs,ht,?_⟩
      intro x y r
      exact ihc.2 (fun n => Frame.combine a (s n) ((F.view a).down x n))
        (fun n => Frame.combine a (t n) ((F.view a).down y n))
        (inside_app hs (sides r).1) (inside_app ht (sides r).2)
        (fun n => Positive.extends_app a (p n) (iha.1 x y r n))

theorem constant_below {i : Nat} (ha : Allowed K a i) :
    Below F K h a (F.interp a i) (F.interp a i) := by
  have p : Inside F K h a (F.interp a i) :=
    (reflect_reify K F.interp k a).2 _ _ ((reflect_reify K F.interp k a).1 _ _ (.con ha))
  exact (observe F K h a).2 (fun _ => some (.con i)) _ p p (fun _ _ e => e)

/-- Two chosen positions suffice. They may be the same position with
different arguments at the next lambda. -/
theorem compare_rows {w : World F.Base k} {v : Fin w.n → F.Value a} {q : Bool}
    (d : Der K F.interp k w a v q) (i j : Fin w.n)
    (p : ∀ {b} {x : Fin w.n → F.Value b}, w.given b x → Below F K h b (x i) (x j)) :
    Below F K h a (v i) (v j) := by
  induction d with
  | var hx => exact p hx
  | con hc => exact constant_below hc
  | app _ _ ihf ihx => exact (ihf i j p).2.2 _ _ (ihx i j p)
  | base _ ih => exact ih i j p
  | @lam w a c f l ih =>
    have hd := Der.lam l
    refine ⟨at_row hd i (fun e => (sides (p e)).1), at_row hd j (fun e => (sides (p e)).2), ?_⟩
    intro x y r
    let s : Fin 2 → Fin w.n := fun n => if n = 0 then i else j
    let u : Fin 2 → F.Value a := fun n => if n = 0 then x else y
    apply ih h s u (0 : Fin 2) (1 : Fin 2)
    intro b v g
    cases g with
    | old e => exact p e
    | fresh => exact r

theorem reflexive {x : F.Value a} (d : Inside F K h a x) : Below F K h a x x := by
  apply compare_rows d (0 : Fin 1) (0 : Fin 1)
  intro b y g
  obtain ⟨n,rfl⟩ := g
  have hp := probe F K h b n
  exact (observe F K h b).2 _ _ hp hp (fun _ _ e => e)

theorem transitive {x y z : F.Value a} (p : Below F K h a x y)
    (r : Below F K h a y z) : Below F K h a x z := by
  induction a with
  | atom i => exact ⟨p.1,r.2.1,fun n w e => r.2.2 n w (p.2.2 n w e)⟩
  | arr a c _ ih =>
    refine ⟨p.1,r.2.1,?_⟩
    intro u v e
    exact ih (p.2.2 u v e) (r.2.2 v v (reflexive (sides e).2))

theorem diagonal {f g : F.Value (a ⇒ c)}
    (hf : Inside F K h (a ⇒ c) f) (hg : Inside F K h (a ⇒ c) g) :
    Below F K h (a ⇒ c) f g ↔ ∀ x, Inside F K h a x → Below F K h c (f x) (g x) := by
  constructor
  · exact fun r x p => r.2.2 x x (reflexive p)
  · intro d
    refine ⟨hf,hg,?_⟩
    intro x y r
    exact transitive (d x (sides r).1) ((reflexive hg).2.2 x y r)

theorem term_below {Γ : Ctx} (t : Tm Γ a) (hu : Uses K t)
    (e g : Assignment F.Base Γ)
    (p : ∀ {b} (x : Var Γ b), Below F K h b (e x) (g x)) :
    Below F K h a (eval F.interp e t) (eval F.interp g t) := by
  let w : World F.Base k := ⟨2,h,fun b x => Below F K h b (x 0) (x 1)⟩
  let u : Fin w.n → Assignment F.Base Γ := fun i {_} x => if i = (0 : Fin 2) then e x else g x
  have d : Der K F.interp k w a (fun i => eval F.interp (u i) t) true := by
    apply evaluate t hu u
    intro b x
    exact (reflect_reify K F.interp k b).2 w _
      ((reflect_reify K F.interp k b).1 w _ (.var (p x)))
  exact compare_rows d (0 : Fin 2) (1 : Fin 2) (fun q => q)

theorem allowed_term {Γ : Ctx} {t : Tm Γ a} (p : symbols t ⊆ K) : Uses K t := by
  induction t with
  | var => trivial
  | con => exact Or.inl (p List.mem_cons_self)
  | app _ _ ihf ihx =>
    exact And.intro (ihf (fun _ he => p (List.mem_append_left _ he)))
      (ihx (fun _ he => p (List.mem_append_right _ he)))
  | lam _ ih => exact ih p

/-- The tuple e need not have any term representatives. A real substitution
above it in this finite preorder is sufficient. -/
theorem realize {P : Problem} {e : Assignment (frame P.rhs).Base P.unknowns}
    (r : Reads P e) (σ : Candidate P)
    (d : ∀ {b} (x : Var P.unknowns b),
      Below (frame P.rhs) P.alphabet h b (e x) ((frame P.rhs).denote (σ x))) :
    Solves P σ := by
  let F := frame P.rhs
  have u : Uses P.alphabet P.lhs := allowed_term (fun _ p => List.mem_append_left _ p)
  have p := term_below P.lhs u e (values F σ) d
  have good := (observe F P.alphabet h _).1 _ _ p 0 _ r
  have q : F.observe (sub σ P.lhs) = some (nf P.rhs) := by
    unfold Frame.observe Frame.denote
    rw [eval_sub]
    exact good
  exact conv_iff.mpr (((F.accurate_nf _).1 _ q).symm)

/-- Constant replication to any compatible world. In particular a one-world
system of the required finite arity can test a repeated singleton. -/
theorem at_system {x : F.Value a} (d : Inside F K h a x)
    (R : System F.Base k) (hc : Respects R K F.interp)
    (hp : ∀ b n t, Lift R b t (fun _ => (F.view b).up (fun _ => some (.var n))))
    (t : R.Obj) : Lift R a t (fun _ => x) := by
  apply preserve hc d t (fun _ => (0 : Fin 1))
  intro b y g
  obtain ⟨n,rfl⟩ := g
  exact hp b n t

/-- The probes are identical at the two singleton worlds. Only the
maximum arity permitted in their derivations changes. -/
theorem inside_decrease {l : Nat} {hl : 2 ≤ l} {x : F.Value a}
    (e : k ≤ l) (d : Inside F K hl a x) : Inside F K h a x := by
  apply characterize.mpr
  intro R hc t r hg
  apply (same e R a t _).mp
  apply characterize.mp d (enlarge R e) _ t (fun _ => (0 : Fin 1))
  · intro b y hy
    apply (same e R b t _).mpr
    obtain ⟨n,rfl⟩ := hy
    exact hg (x := fun _ => (F.view b).up (fun _ => some (.var n))) ⟨n,rfl⟩
  · intro b i hi z
    exact (same e R b z _).mpr (hc hi z)

end Matching.Rows
