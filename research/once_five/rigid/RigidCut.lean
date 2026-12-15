import RigidEta

/-! Charge a rigid layer or an original parameter depth for each
block of function binders. Work with an open body at its actual tuple. -/
namespace Matching.OnceSix.Rigid
open Ground Visibility
open OnceFive (block fee pay extendCtx)
variable {Γ Δ : Ctx} {a b : Ty} {m d k h : Nat} {K : List Nat} {P : Problem}
variable {r : Roles Γ} {q : Bool}

def flexible : Roles Γ := fun _ => false

theorem cut_exists (A : Sub Γ Δ) (t : Tm Γ a) (l : Long t) :
    ∃ k ≤ heads (nf (sub A t)),
      Conv (sub A (prune (some k) flexible false 0 t).1) (sub A t) := by
  let e : Envs Γ := fun _ {_} i => eval rigid reflectVars (A i)
  have u : Aligned flexible e := by
    intro b i
    exact safe_term (A i) (fun _ => reflectVars)
      (fun x => (safe_reads_bare _).2 _ (bare_var _ x.level))
  have v := (safe_reads_bare a).1 _ ((prune_safe t flexible false 0 e u).1 l)
  have iden (p : Mode) :
      (bridge a).down (eval rigid (e p) (prune p flexible false 0 t).1) Δ.length =
        nf (sub A (prune p flexible false 0 t).1) := by rw [nf,eval_sub]
  obtain ⟨bad,c,z⟩ := v Δ.length
  dsimp only at c z
  rw [iden,intact,Nat.add_zero] at c
  obtain ⟨w,le,f⟩ := missing _ c
  have s := z w f
  rw [iden,iden,intact] at s
  exact ⟨w,le,conv_iff.mpr s⟩

def Context (P : Problem) (m : Nat) (r : Roles Γ) :=
  Γ ⊆ P.palette ∧ ∀ {a} (x : Var Γ a), r x = false →
    a.order ≤ 5 ∧ (m ≤ x.level → a.order ≤ 3)

theorem push_ctx (e : Context P m r) (g : a ∈ P.palette) (l : q = false → a.order ≤ 3) :
    Context P m (more (a := a) r q) := by
  refine ⟨extendCtx e.1 g,?_⟩
  intro b i s
  cases i with
  | vz => exact ⟨Nat.le_trans (l s) (by decide),fun _ => l s⟩
  | vs i => exact e.2 i s

def allowance (P : Problem) (K : List Nat) (k d h : Nat) :=
  (k-h) * block P + fee P K d

def NeutralBound (P : Problem) (K : List Nat) (k d h : Nat) (r : Roles Γ) (t : Tm Γ a) :=
  let v := (prune (some k) r false h t).2
  a ∈ P.palette ∧
    (fixed r t = false → a.order ≤ 5 ∧ Hidden K d a) ∧
    Head v ∧ Uses P.alphabet v ∧ expense v ≤ allowance P K k d h

def BodyBound (P : Problem) (K : List Nat) (k d h : Nat) (r : Roles Γ) (q : Bool)
    (t : Tm Γ a) :=
  let v := (prune (some k) r q h t).1
  Long v ∧ Uses P.alphabet v ∧ expense v ≤ allowance P K k d h + slots a

theorem base {i : Nat} {t : Tm Γ (.atom i)} (l : Head t)
    (le : h ≤ k) (q : Bool)
    (step : next h (fixed r t) ≤ k → NeutralBound P K k d h r t) :
    BodyBound P K k d h r q t := by
  unfold BodyBound
  rw [at_base l]
  split
  · exact ⟨.base (.con _),Or.inr ⟨_,rfl,rfl⟩,Nat.zero_le _⟩
  · next ne =>
    have w : next h (fixed r t) ≤ k := by
      unfold next
      split
      · next yes =>
        have t' : k ≠ h := fun e => ne ⟨yes,congrArg some e⟩
        omega
      · exact le
    obtain ⟨_,_,c,p,z⟩ := step w
    exact ⟨.base c,p,Nat.le_trans z (Nat.le_add_right _ _)⟩

theorem child (u : next h q ≤ k) (p : a ∈ P.palette)
    (s : q = false → Hidden K d (a ⇒ b)) :
    allowance P K k (d+1) (next h q) + slots a ≤ allowance P K k d h := by
  unfold allowance
  cases q with
  | false =>
    have w := reserve _ _ _ (s rfl) p
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left w _
  | true =>
    have f := pay P K d
    have l : a.arity ≤ block P := le_peak (List.mem_map.mpr ⟨_,p,rfl⟩)
    change h+1 ≤ k at u
    have e : k - h = k - next h true + 1 := by change k-h = k-(h+1)+1; omega
    rw [e,Nat.succ_mul]
    rw [slots]; split <;> omega

theorem cut_bound (P : Problem) (k : Nat) (t : Tm Γ a) (r : Roles Γ)
    (ctx : Context P m r) (g : Uses P.alphabet t) (s : bill m K d t = 0) (h : Nat) :
    (Long t → a ∈ P.palette → ∀ q : Bool, (q = false → a.order ≤ 4) →
      h ≤ k → BodyBound P K k d h r q t) ∧
    (Head t → Ty.atom a.result ∈ P.palette →
      next h (fixed r t) ≤ k → NeutralBound P K k d h r t) := by
  induction t generalizing d h with
  | @var Γ a x =>
    have step : NeutralBound P K k d h r (.var x) := by
      refine ⟨ctx.1 x.mem,?_,.var _,trivial,Nat.zero_le _⟩
      intro v
      refine ⟨(ctx.2 x v).1,?_⟩
      intro j
      rw [bill,ite_eq_right j,tax] at s
      exact (ctx.2 x v).2 (by split at s <;> omega)
    refine ⟨?_,fun _ _ _ => step⟩
    intro l _ q _ le
    cases l with
    | base w => exact base w le q (fun _ => step)
  | @con Γ a i =>
    have step : Ty.atom a.result ∈ P.palette → NeutralBound P K k d h r (.con i : Tm Γ a) :=
      fun p => ⟨palette_symbol g p,by simp [fixed],.con _,g,Nat.zero_le _⟩
    refine ⟨?_,fun _ p _ => step p⟩
    intro l p q _ le
    cases l with
    | base w => exact base w le q (fun _ => step (result_mem p))
  | @lam a Γ b t ih =>
    refine ⟨?_,by intro l; cases l⟩
    intro l p q o le
    cases l with
    | lam l =>
      obtain ⟨ma,mb⟩ := palette_closed p
      have u (e : q = false) : a.order ≤ 3 := by
        have j := (Nat.max_le.mp (o e)).1
        omega
      obtain ⟨l',g',z⟩ := (ih _ (push_ctx ctx ma u) g s h).1 l mb q
        (fun e => (Nat.max_le.mp (o e)).2) le
      refine ⟨.lam l',g',?_⟩
      change expense (prune (some k) (more r q) q h t).1 + charge a ≤ _
      refine Nat.le_trans (Nat.add_le_add_right z (charge a)) ?_
      rw [Nat.add_assoc]
      exact Nat.add_le_add_left (slots_pay a b) _
  | @app Γ a b f t left right =>
    have step : Head (.app f t) → Ty.atom b.result ∈ P.palette →
        next h (fixed r f) ≤ k → NeutralBound P K k d h r (.app f t) := by
      intro u p le
      cases u with
      | app hf ht =>
        rw [bill] at s
        obtain ⟨mf,o,lf,gf,df⟩ :=
          (left r ctx g.1 (Nat.eq_zero_of_add_eq_zero_right s) h).2 hf p le
        obtain ⟨ma,mb⟩ := palette_closed mf
        have maxa (v : fixed r f = false) : a.order ≤ 4 := by
          have i := (Nat.max_le.mp (o v).1).1
          omega
        obtain ⟨lt,gt,dt⟩ :=
          (right r ctx g.2 (Nat.eq_zero_of_add_eq_zero_left s) _).1 ht ma (fixed r f) maxa le
        refine ⟨mb,?_,.app lf lt,⟨gf,gt⟩,Nat.max_le.mpr
          ⟨df,Nat.le_trans dt (child (b := b) le ma (fun e => (o e).2))⟩⟩
        intro e
        exact ⟨(Nat.max_le.mp (o e).1).2,fun z => (Nat.max_le.mp ((o e).2 z)).2⟩
    refine ⟨?_,step⟩
    intro l p q _ le
    cases l with
    | base u => exact base u le q (step u (result_mem p))

end Matching.OnceSix.Rigid
